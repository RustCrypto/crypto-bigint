//! Karatsuba multiplication:
//!
//! This is a method which reduces the complexity of multiplication from O(n^2) to O(n^1.585).
//! For smaller numbers, it is best to stick to schoolbook multiplication, taking advantage
//! of better cache locality and avoiding recursion.
//!
//! In general, we consider the multiplication of two numbers of an equal size, `n` bits.
//! Setting b = 2^(n/2), then we can decompose the values:
//!   x•y = (x0 + x1•b)(y0 + y1•b)
//!
//! This equation is equivalent to a linear combination of three products of size `n/2`, which
//! may each be reduced by applying the same optimization.
//! Setting z0 = x0y0, z1 = (x0 + x1)(y1 + y0), z2 = x1y1:
//!   x•y = z0 + (z1 - z0 - z2)•b + z2•b^2
//!
//! Considering each sub-product as a tuple of integers `(lo, hi)`, the product is calculated as
//! follows (with appropriate carries):
//!   [z0.0, z0.1 + z1.0 - z0.0 - z2.0, z1.1 - z0.1 + z2.0 - z2.1, z2.1]
//!
//! Squaring uses a similar optimization, breaking the operation down into two half-size
//! squarings and a half-size multiplication:
//!
//!   x^2 = (x0 + x1•b)^2 = x0^2 + 2x0x1•b + (x1•b)^2
//!
//! The wrapping implementations of these methods employ variations on these algorithms. Because
//! the fixed-size implementations for power-of-two `Uint` sizes are optimized well by the
//! compiler, the dynamic implementations break down large multiplications into calls to these
//! optimized methods.

use super::schoolbook;
use crate::{Limb, Uint, UintRef};

pub const MIN_STARTING_LIMBS: usize = 16;

/// Always use schoolbook multiplication on 32-bit bare-metal targets. There, Karatsuba gives little
/// or no speedup, but costs flash and several kilobytes of stack.
const SCHOOLBOOK_ONLY: bool = cfg!(all(target_os = "none", target_pointer_width = "32"));

/// Compute a wide multiplication result for fixed-size arguments. Common power-of-two
/// limb counts are implemented explicitly and used as a basis for general multiplication.
///
/// The limb counts of `lhs` and `rhs` must be `LHS` and `RHS` respectively.
#[allow(clippy::cast_possible_truncation)]
pub const fn widening_mul_fixed<const LHS: usize, const RHS: usize>(
    lhs: &UintRef,
    rhs: &UintRef,
) -> (Uint<LHS>, Uint<RHS>) {
    debug_assert!(lhs.nlimbs() == LHS && rhs.nlimbs() == RHS);

    // Perform the core Karatsuba multiplication for fixed-size arguments, returning
    // a wide result. The size of the arguments is halved on each recursion.
    #[inline]
    const fn reduce<const LHS: usize, const RHS: usize, const HALF: usize>(
        x: &UintRef,
        y: &UintRef,
    ) -> (Uint<LHS>, Uint<RHS>) {
        assert!(LHS <= RHS && LHS == HALF * 2);
        let (x0, x1) = x.split_at(HALF);
        let (y0, y1) = y.split_at(HALF);

        // Calculate z0 = x0•y0
        let z0 = widening_mul_fixed(x0, y0);
        // Calculate z2 = x1•y1
        let z2 = widening_mul_fixed(x1, y1);

        // Calculate z1 = (x0 + x1)(y0 + y1)
        let (mut l0, mut l1) = (Uint::<HALF>::ZERO, Uint::<HALF>::ZERO);
        let (mut l0c, mut l1c) = (Limb::ZERO, Limb::ZERO);
        let mut i = 0;
        while i < HALF {
            (l0.limbs[i], l0c) = x0.limbs[i].carrying_add(x1.limbs[i], l0c);
            (l1.limbs[i], l1c) = y0.limbs[i].carrying_add(y1.limbs[i], l1c);
            i += 1;
        }
        let z1 = widening_mul_fixed(l0.as_uint_ref(), l1.as_uint_ref());

        // Middle terms of the result
        let (mut s0, mut s1) = (z0.1, z2.0);
        let (mut c, mut carry);

        // Add z1•b
        (s0, c) = s0.carrying_add(&z1.0, Limb::ZERO);
        (s1, c) = s1.carrying_add(&z1.1, c);
        carry = c;
        // Correct for overflowing terms in z1 by adding (l0c•l1 + l1c•l0)•b^2
        (s1, c) = s1.carrying_add(
            &Uint::select(&Uint::ZERO, &l0, l1c.is_nonzero()),
            Limb::ZERO,
        );
        carry = carry.wrapping_add(c);
        (s1, c) = s1.carrying_add(
            &Uint::select(&Uint::ZERO, &l1, l0c.is_nonzero()),
            Limb::ZERO,
        );
        carry = carry.wrapping_add(c);
        carry = carry.wrapping_add(l0c.bitand(l1c));

        // Subtract (z0 + z2)•b
        (s0, c) = s0.borrowing_sub(&z0.0, Limb::ZERO);
        (s1, c) = s1.borrowing_sub(&z0.1, c);
        carry = carry.wrapping_add(c);
        (s0, c) = s0.borrowing_sub(&z2.0, Limb::ZERO);
        (s1, c) = s1.borrowing_sub(&z2.1, c);
        carry = carry.wrapping_add(c);

        (
            concat_wide(&z0.0, &s0),
            concat_wide(&s1, &z2.1.wrapping_add_limb(carry)),
        )
    }

    // Handle relatively small integers
    if SCHOOLBOOK_ONLY || LHS < MIN_STARTING_LIMBS || RHS < MIN_STARTING_LIMBS {
        let (mut lo, mut hi) = (Uint::ZERO, Uint::ZERO);
        schoolbook::mul_wide(
            lhs.as_limbs(),
            rhs.as_limbs(),
            lo.as_mut_limbs(),
            hi.as_mut_limbs(),
        );
        (lo, hi)
    }
    // Handle optimized integer sizes. These calls are determined statically, so
    // only the relevant implementation should be inlined.
    else if LHS == RHS {
        match LHS {
            16 => reduce::<LHS, RHS, 8>(lhs, rhs),
            32 => reduce::<LHS, RHS, 16>(lhs, rhs),
            64 => reduce::<LHS, RHS, 32>(lhs, rhs),
            128 => reduce::<LHS, RHS, 64>(lhs, rhs),
            256 => reduce::<LHS, RHS, 128>(lhs, rhs),
            _ => {
                let mut lo_hi = [[Limb::ZERO; LHS]; 2];
                wrapping_mul(lhs, rhs, UintRef::new_flattened_mut(&mut lo_hi), false);
                (Uint::new(lo_hi[0]), Uint::new(lo_hi[1]).resize::<RHS>())
            }
        }
    }
    // If LHS < RHS, then multiply the evenly matched limbs (which may be optimized) and
    // add the product of the remaining RHS limbs with the LHS.
    else if LHS < RHS {
        let (y0, y1) = rhs.split_at(LHS);
        let (lo, mut hi) = resize_wide(widening_mul_fixed::<LHS, LHS>(lhs, y0));
        wrapping_mul(lhs, y1, hi.as_mut_uint_ref(), true);
        (lo, hi)
    }
    // When LHS > RHS, swap the arguments and adjust the result.
    else {
        // LHS > RHS, swap arguments
        let (lo, hi) = widening_mul_fixed::<RHS, LHS>(rhs, lhs);
        // Need to repartition from (RHS, LHS) to (LHS, RHS)
        let mut lo = lo.resize::<LHS>();
        lo.as_mut_uint_ref()
            .trailing_mut(RHS)
            .copy_from(hi.as_uint_ref().leading(LHS - RHS));
        (
            lo,
            hi.unbounded_shr_by_limbs_vartime((LHS - RHS) as u32)
                .resize::<RHS>(),
        )
    }
}

/// Compute a wrapping multiplication result for a fixed LHS and dynamic RHS argument. Common
/// power-of-two limb counts are implemented explicitly and used as a basis for general multiplication.
///
/// The limb count of `lhs` must be `LHS`.
#[inline]
pub const fn wrapping_mul_fixed<const LHS: usize>(
    lhs: &UintRef,
    rhs: &UintRef,
) -> (Uint<LHS>, Limb) {
    debug_assert!(lhs.nlimbs() == LHS);

    // Perform an optimized Karatsuba multiplication returning the lower half of the limbs
    // of the product.
    //   x•y = (x0 + x1•b)(y0 + y1•b)
    //       = x0y0 + x0y1•b + y0x1•b + x1y1•b^2
    // For the wrapped product, computing the upper half of (x0y1•b + 0x1•b) and x1y1•b^2
    // can be skipped, resulting in two more half-size wrapping multiplications.
    #[inline]
    const fn reduce<const LHS: usize, const HALF: usize>(
        x: &UintRef,
        y: &UintRef,
    ) -> (Uint<LHS>, Limb) {
        debug_assert!(LHS == HALF * 2);
        let (x0, x1) = x.split_at(HALF);
        let (y0, y1) = y.leading(LHS).split_at(HALF);

        // Calculate z0 = x0•y0
        let z0 = widening_mul_fixed::<HALF, HALF>(x0, y0);
        // Calculate z1 = x0•y1
        let (z1, z1c) = wrapping_mul_fixed::<HALF>(x0, y1);
        // Calculate z2 = x1•y0
        let (z2, z2c) = wrapping_mul_fixed::<HALF>(x1, y0);

        let (hi, c1) = z0.1.carrying_add(&z1, Limb::ZERO);
        let (hi, c2) = hi.carrying_add(&z2, Limb::ZERO);
        let carry = z1c.wrapping_add(z2c).wrapping_add(c1).wrapping_add(c2);

        (concat_wide(&z0.0, &hi), carry)
    }

    // Handle smaller integer sizes
    if SCHOOLBOOK_ONLY || LHS < MIN_STARTING_LIMBS || rhs.nlimbs() < MIN_STARTING_LIMBS {
        let mut lo = Uint::ZERO;
        let carry = schoolbook::wrapping_mul_add(lhs.as_limbs(), rhs.as_limbs(), lo.as_mut_limbs());
        return (lo, carry);
    }
    // Because only matching limbs are considered, any LHS <= RHS is treated as a fixed-size
    // wrapping multiplication.
    else if LHS <= rhs.nlimbs() {
        match LHS {
            16 => return reduce::<LHS, 8>(lhs, rhs),
            32 => return reduce::<LHS, 16>(lhs, rhs),
            64 => return reduce::<LHS, 32>(lhs, rhs),
            128 => return reduce::<LHS, 64>(lhs, rhs),
            256 => return reduce::<LHS, 128>(lhs, rhs),
            _ => {}
        }
    }

    // For LHS > RHS and less optimized sizes, defer to the dynamic implementation.
    let mut lo = Uint::ZERO;
    let carry = wrapping_mul(lhs, rhs, lo.as_mut_uint_ref(), false);
    (lo, carry)
}

/// Compute a wide squaring result for a fixed-size argument. Common power-of-two limb counts
/// are implemented explicitly and used as a basis for general squaring.
///
/// The limb count of `uint` must be `LIMBS`.
pub const fn widening_square_fixed<const LIMBS: usize>(
    uint: &UintRef,
) -> (Uint<LIMBS>, Uint<LIMBS>) {
    debug_assert!(
        uint.nlimbs() == LIMBS,
        "invalid arguments to widening_square_fixed"
    );

    // Perform an optimized Karatsuba squaring returning the a wide result.
    // The size of the arguments is halved on each recursion.
    #[inline]
    const fn reduce<const LIMBS: usize, const HALF: usize>(
        x: &UintRef,
    ) -> (Uint<LIMBS>, Uint<LIMBS>) {
        debug_assert!(LIMBS == HALF * 2);
        let (x0, x1) = x.split_at(HALF);

        // Calculate z0 = x0^2
        let z0 = widening_square_fixed::<HALF>(x0);
        // Calculate z1 = x0•x1
        let mut z1 = widening_mul_fixed::<HALF, HALF>(x0, x1);
        // Calculate z2 = x1^2
        let z2 = widening_square_fixed::<HALF>(x1);

        let (mut c, mut carry);
        // Double z1
        (z1.0, c) = z1.0.shl1_with_carry(Limb::ZERO);
        (z1.1, carry) = z1.1.shl1_with_carry(c);
        // Add z0.1, z2.0 to z1
        (z1.0, c) = z1.0.carrying_add(&z0.1, Limb::ZERO);
        (z1.1, c) = z1.1.carrying_add(&z2.0, c);
        carry = carry.wrapping_add(c);

        (
            concat_wide(&z0.0, &z1.0),
            concat_wide(&z1.1, &z2.1.wrapping_add_limb(carry)),
        )
    }

    // Handle smaller integer sizes
    if SCHOOLBOOK_ONLY || LIMBS < MIN_STARTING_LIMBS {
        let (mut lo, mut hi) = (Uint::ZERO, Uint::ZERO);
        schoolbook::square_wide(uint.as_limbs(), lo.as_mut_limbs(), hi.as_mut_limbs());
        (lo, hi)
    }
    // Forward to optimized implementations or the dynamic implementation. This choice should
    // be determined statically, resulting in an optimized method for each integer size.
    else {
        match LIMBS {
            16 => reduce::<LIMBS, 8>(uint),
            32 => reduce::<LIMBS, 16>(uint),
            64 => reduce::<LIMBS, 32>(uint),
            128 => reduce::<LIMBS, 64>(uint),
            256 => reduce::<LIMBS, 128>(uint),
            _ => {
                let mut lo_hi = [[Limb::ZERO; LIMBS]; 2];
                wrapping_square(uint, UintRef::new_flattened_mut(&mut lo_hi));
                (Uint::new(lo_hi[0]), Uint::new(lo_hi[1]))
            }
        }
    }
}

/// Compute a wrapping square for a fixed-size argument. This method defers to the dynamic
/// implementation, but inlining results in the selection of an efficient algorithm.
///
/// The limb count of `uint` must be `LIMBS`.
#[inline]
pub const fn wrapping_square_fixed<const LIMBS: usize>(uint: &UintRef) -> (Uint<LIMBS>, Limb) {
    let mut lo = Uint::ZERO;
    let carry = wrapping_square(uint, lo.as_mut_uint_ref());
    (lo, carry)
}

pub(crate) const MAX_BLOCK_LIMBS: usize = 256;

/// Compute the largest power of 2 `p <= value` capped at `max_pow2`.
#[inline]
const fn clamp_pow2(value: usize, max_pow2: usize) -> usize {
    let p = previous_power_of_2(value);
    if p > max_pow2 { max_pow2 } else { p }
}

/// Compute `z = x * y` for `x.nlimbs() == y.nlimbs() == limbs` and add it with
/// `incoming_hi_carry` (at limb offset `limbs`) into `out` (`out.nlimbs() == 2 * limbs`),
/// returning the carry out of `out[2 * limbs - 1]`.
const fn add_wide_block(
    limbs: usize,
    x: &UintRef,
    y: &UintRef,
    out: &mut UintRef,
    incoming_hi_carry: Limb,
) -> Limb {
    // Prevent LLVM from inlining all const-generic scratch frames into the dispatcher.
    #[inline(never)]
    const fn inner<const LIMBS: usize>(
        x: &UintRef,
        y: &UintRef,
        out: &mut UintRef,
        incoming_hi_carry: Limb,
    ) -> Limb {
        let z = widening_mul_fixed::<LIMBS, LIMBS>(x, y);
        let (lo, hi) = out.split_at_mut(LIMBS);
        let c = lo.carrying_add_assign(z.0.as_uint_ref(), Limb::ZERO);
        let c1 = hi.carrying_add_assign(z.1.as_uint_ref(), c);
        let c2 = hi.add_assign_limb(incoming_hi_carry);
        c1.wrapping_add(c2)
    }

    match limbs {
        16 => inner::<16>(x, y, out, incoming_hi_carry),
        32 => inner::<32>(x, y, out, incoming_hi_carry),
        64 => inner::<64>(x, y, out, incoming_hi_carry),
        128 => inner::<128>(x, y, out, incoming_hi_carry),
        256 => inner::<256>(x, y, out, incoming_hi_carry),
        _ => unreachable!(),
    }
}

/// Add `(x * y) mod B^out.nlimbs()` into `out`, where `x.nlimbs() == y.nlimbs() == LIMBS`
/// (`LIMBS` in `{16, 32, 64, 128, 256}`) and `out.nlimbs() >= 1`.
///
/// Returns the carry limb out of `out` (modulo `B`) from the partial products `i + j < out.nlimbs()`.
// Prevent LLVM from inlining all const-generic scratch frames into the dispatcher/caller.
#[inline(never)]
const fn wrapping_mul_pow2_block<const LIMBS: usize>(
    x: &UintRef,
    y: &UintRef,
    out: &mut UintRef,
) -> Limb {
    let out_len = out.nlimbs();
    if out_len >= 2 * LIMBS {
        let (dst, tail) = out.split_at_mut(2 * LIMBS);
        let c = add_wide_block(LIMBS, x, y, dst, Limb::ZERO);
        tail.add_assign_limb(c)
    } else if out_len == LIMBS {
        let (z, c) = wrapping_mul_fixed::<LIMBS>(x, y);
        c.wrapping_add(out.carrying_add_assign(z.as_uint_ref(), Limb::ZERO))
    } else if LIMBS <= MIN_STARTING_LIMBS {
        schoolbook::wrapping_mul_add(x.as_limbs(), y.as_limbs(), out.as_mut_limbs())
    } else {
        let half = LIMBS >> 1;
        let (x0, x1) = x.split_at(half);
        let (y0, y1) = y.split_at(half);
        let mut carry = dispatch_wrapping_mul_pow2_block(half, x0, y0, out);
        if out_len > half {
            let out_hi = out.trailing_mut(half);
            let c1 = dispatch_wrapping_mul_pow2_block(half, x0, y1, out_hi);
            let c2 = dispatch_wrapping_mul_pow2_block(half, x1, y0, out_hi);
            carry = carry.wrapping_add(c1).wrapping_add(c2);
        }
        if out_len > LIMBS {
            let out_top = out.trailing_mut(LIMBS);
            let c3 = dispatch_wrapping_mul_pow2_block(half, x1, y1, out_top);
            carry = carry.wrapping_add(c3);
        }
        carry
    }
}

#[inline]
const fn dispatch_wrapping_mul_pow2_block(
    limbs: usize,
    x: &UintRef,
    y: &UintRef,
    out: &mut UintRef,
) -> Limb {
    match limbs {
        16 => wrapping_mul_pow2_block::<16>(x, y, out),
        32 => wrapping_mul_pow2_block::<32>(x, y, out),
        64 => wrapping_mul_pow2_block::<64>(x, y, out),
        128 => wrapping_mul_pow2_block::<128>(x, y, out),
        256 => wrapping_mul_pow2_block::<256>(x, y, out),
        _ => unreachable!(),
    }
}

/// Multiply two limb slices, placing the potentially-truncated result in `out`.
///
/// `lhs` and `rhs` may have different lengths.
/// `out` must have a limb count less than or equal to the width of the wide product of `lhs` and `rhs`.
/// `add` determines whether the result is simply written to `out`, or added to its current value.
///
/// The return value is the carry out of `out` (modulo `B`) from summing
/// `(if add { out } else { 0 }) + sum_{i + j < out.nlimbs()} lhs[i] * rhs[j] * B^(i + j)`.
#[inline]
pub const fn wrapping_mul(lhs: &UintRef, rhs: &UintRef, out: &mut UintRef, add: bool) -> Limb {
    let out_len = out.nlimbs();
    assert!(
        lhs.nlimbs() + rhs.nlimbs() >= out_len,
        "invalid arguments to wrapping_mul"
    );

    if !add {
        out.fill(Limb::ZERO);
    }

    if out_len == 0 || lhs.is_empty() || rhs.is_empty() {
        return Limb::ZERO;
    }

    let x_limit = if lhs.nlimbs() < out_len {
        lhs.nlimbs()
    } else {
        out_len
    };
    let y_limit = if rhs.nlimbs() < out_len {
        rhs.nlimbs()
    } else {
        out_len
    };

    // Keep the shorter operand in the outer loop to minimize carry-propagation passes.
    let (x, y) = if x_limit <= y_limit {
        (lhs.leading(x_limit), rhs.leading(y_limit))
    } else {
        (rhs.leading(y_limit), lhs.leading(x_limit))
    };

    if SCHOOLBOOK_ONLY || x.nlimbs() < MIN_STARTING_LIMBS {
        return schoolbook::wrapping_mul_add(x.as_limbs(), y.as_limbs(), out.as_mut_limbs());
    }

    let mut total_carry = Limb::ZERO;
    let mut i_off = 0;

    while i_off < x.nlimbs() {
        let rem_x = x.nlimbs() - i_off;
        let y_end = if y.nlimbs() < out_len - i_off {
            y.nlimbs()
        } else {
            out_len - i_off
        };

        if rem_x < MIN_STARTING_LIMBS {
            let c = schoolbook::wrapping_mul_add(
                x.trailing(i_off).as_limbs(),
                y.leading(y_end).as_limbs(),
                out.trailing_mut(i_off).as_mut_limbs(),
            );
            total_carry = total_carry.wrapping_add(c);
            break;
        }

        let dx = clamp_pow2(rem_x, MAX_BLOCK_LIMBS);
        let x_blk = x.split_at(i_off).1.leading(dx);
        let mut j_off = 0;

        while j_off < y_end {
            let rem_y = y_end - j_off;
            let avail = out_len - (i_off + j_off);

            if rem_y >= dx && avail >= 2 * dx {
                let mut row_carry = Limb::ZERO;
                let mut carry_pos = i_off + j_off + dx;
                while y_end - j_off >= dx && out_len - (i_off + j_off) >= 2 * dx {
                    let y_blk = y.split_at(j_off).1.leading(dx);
                    row_carry = add_wide_block(
                        dx,
                        x_blk,
                        y_blk,
                        out.trailing_mut(i_off + j_off).leading_mut(2 * dx),
                        row_carry,
                    );
                    j_off += dx;
                    carry_pos = i_off + j_off + dx;
                }
                let c = out.trailing_mut(carry_pos).add_assign_limb(row_carry);
                total_carry = total_carry.wrapping_add(c);
            } else if rem_y < MIN_STARTING_LIMBS {
                let sub_len = if avail < dx + rem_y {
                    avail
                } else {
                    dx + rem_y
                };
                let (sub_out, tail) = out.trailing_mut(i_off + j_off).split_at_mut(sub_len);
                let c = schoolbook::wrapping_mul_add(
                    x_blk.as_limbs(),
                    y.leading(y_end).trailing(j_off).as_limbs(),
                    sub_out.as_mut_limbs(),
                );
                let c = tail.add_assign_limb(c);
                total_carry = total_carry.wrapping_add(c);
                break;
            } else {
                let dy = clamp_pow2(rem_y, dx);
                let y_blk = y.split_at(j_off).1.leading(dy);
                let mut row_carry = Limb::ZERO;
                let mut carry_pos = 0;
                let mut has_row_carry = false;
                let mut x_sub_off = 0;

                while x_sub_off < dx {
                    let off = i_off + x_sub_off + j_off;
                    if off >= out_len {
                        break;
                    }
                    let sub_avail = out_len - off;
                    let x_sub = x_blk.split_at(x_sub_off).1.leading(dy);
                    if sub_avail >= 2 * dy {
                        row_carry = add_wide_block(
                            dy,
                            x_sub,
                            y_blk,
                            out.trailing_mut(off).leading_mut(2 * dy),
                            row_carry,
                        );
                        carry_pos = off + 2 * dy;
                        has_row_carry = true;
                    } else {
                        if has_row_carry {
                            let c = out.trailing_mut(carry_pos).add_assign_limb(row_carry);
                            total_carry = total_carry.wrapping_add(c);
                            has_row_carry = false;
                        }
                        let c = dispatch_wrapping_mul_pow2_block(
                            dy,
                            x_sub,
                            y_blk,
                            out.trailing_mut(off),
                        );
                        total_carry = total_carry.wrapping_add(c);
                    }
                    x_sub_off += dy;
                }

                if has_row_carry {
                    let c = out.trailing_mut(carry_pos).add_assign_limb(row_carry);
                    total_carry = total_carry.wrapping_add(c);
                }

                j_off += dy;
            }
        }

        i_off += dx;
    }

    total_carry
}

/// Select the Karatsuba squaring block split size (`16..=256`) for a step with
/// effective input length `x_len > MIN_STARTING_LIMBS` and remaining output length `out_len`.
#[inline]
const fn select_square_split(x_len: usize, out_len: usize) -> usize {
    let mut split = previous_power_of_2(out_len);
    if split > x_len || 2 * split >= out_len + MIN_STARTING_LIMBS {
        split >>= 1;
    }
    if split > MAX_BLOCK_LIMBS {
        MAX_BLOCK_LIMBS
    } else {
        split
    }
}

/// Write `x0^2` into `dst` (`dst.nlimbs() == 2 * limbs`).
const fn square_diag_block(limbs: usize, x0: &UintRef, dst: &mut UintRef) {
    // Prevent LLVM from inlining all const-generic scratch frames into the dispatcher.
    #[inline(never)]
    const fn inner<const LIMBS: usize>(x0: &UintRef, dst: &mut UintRef) {
        let z0 = widening_square_fixed::<LIMBS>(x0);
        let (lo, hi) = dst.split_at_mut(LIMBS);
        lo.copy_from(z0.0.as_uint_ref());
        hi.copy_from(z0.1.as_uint_ref());
    }

    match limbs {
        16 => inner::<16>(x0, dst),
        32 => inner::<32>(x0, dst),
        64 => inner::<64>(x0, dst),
        128 => inner::<128>(x0, dst),
        256 => inner::<256>(x0, dst),
        _ => unreachable!(),
    }
}

/// Compute the final squaring block when `out.nlimbs() <= 2 * limbs`.
///
/// Note: when `out.nlimbs() < 2 * limbs`, the returned limb follows the legacy `reduce`
/// tail-limb convention (preserving overflow signaling for `check_square_overflow`) rather than
/// truncated schoolbook multiplication carry semantics.
const fn square_tail_block(limbs: usize, x: &UintRef, out: &mut UintRef) -> Limb {
    // Prevent LLVM from inlining all const-generic scratch frames into the dispatcher.
    #[inline(never)]
    const fn inner<const LIMBS: usize>(x: &UintRef, out: &mut UintRef) -> Limb {
        let (x0, x1) = x.split_at(LIMBS);
        let (lo, hi) = out.split_at_mut(LIMBS);

        // Add z0 = x0^2
        let z0 = widening_square_fixed::<LIMBS>(x0);
        lo.copy_from(z0.0.as_uint_ref());

        // Add z1 = 2x0•x1•b
        let (z1, _carry) = wrapping_mul_fixed::<LIMBS>(x0, x1);
        let z1 = z1.shl1();
        let z2 = z0.1.wrapping_add(&z1);
        let (z2, tail) = z2.as_uint_ref().split_at(hi.nlimbs());
        hi.copy_from(z2);
        if tail.is_empty() {
            Limb::ZERO
        } else {
            tail.limbs[0]
        }
    }

    match limbs {
        16 => inner::<16>(x, out),
        32 => inner::<32>(x, out),
        64 => inner::<64>(x, out),
        128 => inner::<128>(x, out),
        256 => inner::<256>(x, out),
        _ => unreachable!(),
    }
}

/// Add `2 * x0 * x1` into `hi` (`out[off_out + limbs ..]`), returning the carry out of `hi`.
const fn add_double_cross_term(limbs: usize, x0: &UintRef, x1: &UintRef, hi: &mut UintRef) -> Limb {
    // Prevent LLVM from inlining all const-generic scratch frames into the dispatcher.
    #[inline(never)]
    const fn inner<const LIMBS: usize>(x0: &UintRef, x1: &UintRef, hi: &mut UintRef) -> Limb {
        let mut dx0 = Uint::<LIMBS>::ZERO;
        dx0.as_mut_uint_ref().copy_from(x0);
        let (dx0, dx0_hi) = dx0.shl1_with_carry(Limb::ZERO);
        let z2_len = if hi.nlimbs() - LIMBS < x1.nlimbs() {
            hi.nlimbs() - LIMBS
        } else {
            x1.nlimbs()
        };
        let mut carry = hi
            .trailing_mut(LIMBS)
            .leading_mut(z2_len)
            .conditional_add_assign(x1.leading(z2_len), Limb::ZERO, dx0_hi.is_nonzero());
        let (z1, z1_tail) = hi.split_at_mut(LIMBS + z2_len);
        let c = wrapping_mul(dx0.as_uint_ref(), x1, z1, true);
        carry = carry.wrapping_add(c);
        z1_tail.add_assign_limb(carry)
    }

    match limbs {
        16 => inner::<16>(x0, x1, hi),
        32 => inner::<32>(x0, x1, hi),
        64 => inner::<64>(x0, x1, hi),
        128 => inner::<128>(x0, x1, hi),
        256 => inner::<256>(x0, x1, hi),
        _ => unreachable!(),
    }
}

/// Square a limb slice, placing the potentially-truncated result in `out`.
///
/// `out` must have a limb count less than or equal to the width of the wide squaring of `uint`.
///
/// Returns `Limb::ZERO` when `out.nlimbs() == uint.nlimbs() * 2` (full-width square). When
/// `out.nlimbs() < uint.nlimbs() * 2`, preserves the existing overflow-signaling carry contract
/// expected by `check_square_overflow` (which differs from truncated `wrapping_mul` carry).
#[inline]
pub(crate) const fn wrapping_square(uint: &UintRef, out: &mut UintRef) -> Limb {
    let out_len = out.nlimbs();
    let uint_len = uint.nlimbs();
    assert!(
        out_len <= uint_len * 2,
        "invalid arguments to wrapping_square"
    );

    if out_len == 0 || uint_len == 0 {
        return Limb::ZERO;
    }

    // Pass 1: write the disjoint diagonal `x_k^2` blocks and the final tail/schoolbook block.
    let mut total_carry;
    let mut off_x = 0;
    let mut off_out = 0;

    loop {
        let out_rem = out_len - off_out;
        let x_rem_len = if uint_len - off_x >= out_rem {
            out_rem
        } else {
            uint_len - off_x
        };
        let x_rem = uint.split_at(off_x).1.leading(x_rem_len);
        let out_rem_buf = out.trailing_mut(off_out);

        if SCHOOLBOOK_ONLY || x_rem_len <= MIN_STARTING_LIMBS {
            out_rem_buf.fill(Limb::ZERO);
            total_carry = schoolbook::wrapping_square(x_rem.as_limbs(), out_rem_buf.as_mut_limbs());
            break;
        }

        let split = select_square_split(x_rem_len, out_rem);
        if out_rem <= 2 * split {
            total_carry = square_tail_block(split, x_rem, out_rem_buf);
            break;
        }

        square_diag_block(
            split,
            x_rem.leading(split),
            out_rem_buf.leading_mut(2 * split),
        );
        off_x += split;
        off_out += 2 * split;
    }

    // Pass 2: add the `2 * x_k * x_tail` cross terms for every diagonal block emitted in Pass 1.
    off_x = 0;
    off_out = 0;
    loop {
        let out_rem = out_len - off_out;
        let x_rem_len = if uint_len - off_x >= out_rem {
            out_rem
        } else {
            uint_len - off_x
        };
        if SCHOOLBOOK_ONLY || x_rem_len <= MIN_STARTING_LIMBS {
            break;
        }

        let split = select_square_split(x_rem_len, out_rem);
        if out_rem <= 2 * split {
            break;
        }

        let (x0, x1) = uint.split_at(off_x).1.leading(x_rem_len).split_at(split);
        let hi = out.trailing_mut(off_out + split);
        let c = add_double_cross_term(split, x0, x1, hi);
        total_carry = total_carry.wrapping_add(c);

        off_x += split;
        off_out += 2 * split;
    }

    total_carry
}

/// Join two `Uints` into an output `Uint`, potentially larger than both in size.
#[inline]
const fn concat_wide<const LIMBS: usize, const HALF: usize>(
    lo: &Uint<HALF>,
    hi: &Uint<HALF>,
) -> Uint<LIMBS> {
    assert!(LIMBS >= HALF * 2);
    let mut res = Uint::<LIMBS>::ZERO;
    let (lo_mut, hi_mut) = res
        .as_mut_uint_ref()
        .leading_mut(HALF * 2)
        .split_at_mut(HALF);
    lo_mut.copy_from_slice(lo.as_limbs());
    hi_mut.copy_from_slice(hi.as_limbs());
    res
}

/// Resize a pair of `Uint`s.
#[inline(always)]
const fn resize_wide<const LIMBS: usize, const LHS: usize, const RHS: usize>(
    (lo, hi): (Uint<LIMBS>, Uint<LIMBS>),
) -> (Uint<LHS>, Uint<RHS>) {
    assert!(LHS == LIMBS && RHS >= LIMBS);
    (lo.resize(), hi.resize())
}

/// Compute the power of 2 `p` such that `p <= value < p*2`.
#[inline]
const fn previous_power_of_2(value: usize) -> usize {
    if value == 0 {
        0
    } else {
        1usize << value.ilog2()
    }
}

#[cfg(test)]
#[allow(clippy::integer_division_remainder_used, reason = "test")]
mod tests {
    use super::*;
    #[cfg(feature = "rand_core")]
    use crate::Random;
    use crate::{Limb, Uint, UintRef, Word};
    #[cfg(feature = "rand_core")]
    use rand_core::{Rng, SeedableRng};

    #[allow(clippy::cast_possible_truncation, trivial_numeric_casts)]
    const fn test_limb(seed: u64, idx: usize) -> Limb {
        let mut x = seed
            .wrapping_add((idx as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15))
            .wrapping_add(1);
        x ^= x >> 30;
        x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9);
        x ^= x >> 27;
        x = x.wrapping_mul(0x94d0_49bb_1331_11eb);
        x ^= x >> 31;
        Limb(x as Word)
    }

    fn assert_sparse_truncated_wide_split16_matches_schoolbook(add: bool) {
        let mut lhs = [Limb::ZERO; 16];
        let mut rhs = [Limb::ZERO; 17];
        lhs[15] = Limb::MAX;
        rhs[1] = Limb::MAX;
        let mut karatsuba_out = [Limb::from(0x5au8); 17];
        let mut schoolbook_out = karatsuba_out;

        if !add {
            schoolbook_out.fill(Limb::ZERO);
        }

        let karatsuba_carry = wrapping_mul(
            UintRef::new(&lhs),
            UintRef::new(&rhs),
            UintRef::new_mut(&mut karatsuba_out),
            add,
        );
        let schoolbook_carry = schoolbook::wrapping_mul_add(&lhs, &rhs, &mut schoolbook_out);

        assert_eq!(karatsuba_out, schoolbook_out);
        assert_eq!(karatsuba_carry, schoolbook_carry);
    }

    #[test]
    fn truncated_wide_split16_carry_matches_schoolbook_when_overwriting() {
        assert_sparse_truncated_wide_split16_matches_schoolbook(false);
    }

    #[test]
    fn truncated_wide_split16_carry_matches_schoolbook_when_adding() {
        assert_sparse_truncated_wide_split16_matches_schoolbook(true);
    }

    #[test]
    fn wide_row_accepts_combined_carry_of_two() {
        let lhs = [Limb::MAX; 16];
        let mut rhs = [Limb::ZERO; 32];
        rhs[..16].fill(Limb::MAX);
        rhs[17] = Limb::ONE;

        let mut out = [Limb::MAX; 48];
        let carry = wrapping_mul(
            UintRef::new(&lhs),
            UintRef::new(&rhs),
            UintRef::new_mut(&mut out),
            true,
        );

        let mut expected = [Limb::ZERO; 48];
        expected[16..32].fill(Limb::MAX);
        expected[16] = Limb(Word::MAX - 1);
        expected[17] = Limb(Word::MAX - 1);
        expected[33] = Limb::ONE;

        assert_eq!(out, expected);
        assert_eq!(carry, Limb::ONE);
    }

    #[test]
    fn wrapping_mul_all_max_16_accumulates_modular_carry() {
        let lhs = [Limb::MAX; 16];
        let rhs = [Limb::MAX; 16];
        let mut out = [Limb::from(0x5au8); 16];

        let carry = wrapping_mul(
            UintRef::new(&lhs),
            UintRef::new(&rhs),
            UintRef::new_mut(&mut out),
            false,
        );

        let mut expected = [Limb::ZERO; 16];
        expected[0] = Limb::ONE;
        assert_eq!(out, expected);
        assert_eq!(carry, Limb(Word::MAX - 16));
    }

    #[test]
    fn wrapping_mul_empty_operands_respect_add_mode() {
        let nonempty = [Limb::MAX; 17];
        for (lhs, rhs) in [(&[][..], &nonempty[..]), (&nonempty[..], &[][..])] {
            let mut out_overwrite = [Limb::from(0x5au8); 17];
            let c_overwrite = wrapping_mul(
                UintRef::new(lhs),
                UintRef::new(rhs),
                UintRef::new_mut(&mut out_overwrite),
                false,
            );
            assert_eq!(out_overwrite, [Limb::ZERO; 17]);
            assert_eq!(c_overwrite, Limb::ZERO);

            let mut out_add = [Limb::from(0x5au8); 17];
            let c_add = wrapping_mul(
                UintRef::new(lhs),
                UintRef::new(rhs),
                UintRef::new_mut(&mut out_add),
                true,
            );
            assert_eq!(out_add, [Limb::from(0x5au8); 17]);
            assert_eq!(c_add, Limb::ZERO);
        }
    }

    #[test]
    fn square_tail_preserves_legacy_truncated_carry() {
        let mut x = [Limb::MAX; 17];
        x[16] = Limb::ONE;
        let mut out = [Limb::from(0x5au8); 32];

        let carry = wrapping_square(UintRef::new(&x), UintRef::new_mut(&mut out));

        let mut expected = [Limb::ZERO; 32];
        expected[0] = Limb::ONE;
        expected[16..32].fill(Limb::MAX);
        expected[16] = Limb(Word::MAX - 3);
        assert_eq!(out, expected);
        assert_eq!(carry, Limb::ZERO);
    }

    #[test]
    fn square_cross_term_combined_carry_of_two() {
        let mut x = [Limb::MAX; 33];
        x[32] = Limb(Word::MAX - 1);
        let mut out = [Limb::from(0x5au8); 66];

        let carry = wrapping_square(UintRef::new(&x), UintRef::new_mut(&mut out));

        let mut expected = [Limb::ZERO; 66];
        expected[0] = Limb::ONE;
        expected[32] = Limb(2);
        expected[33] = Limb(Word::MAX - 1);
        expected[34..64].fill(Limb::MAX);
        expected[64] = Limb::ZERO;
        expected[65] = Limb(Word::MAX - 1);
        assert_eq!(out, expected);
        assert_eq!(carry, Limb::ZERO);
    }

    #[test]
    fn wrapping_mul_boundary_sizes() {
        const MAX_LEN: usize = if cfg!(miri) { 33 } else { 513 };
        const SIZES: &[usize] = if cfg!(miri) {
            &[0, 1, 15, 16, 17, 32, 33]
        } else {
            &[
                0, 1, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, 255, 256, 257, 511, 512,
                513,
            ]
        };

        let mut lhs_buf = [Limb::ZERO; MAX_LEN];
        let mut rhs_buf = [Limb::ZERO; MAX_LEN];
        for i in 0..MAX_LEN {
            lhs_buf[i] = test_limb(0x1111_2222_3333_4444, i);
            rhs_buf[i] = test_limb(0x5555_6666_7777_8888, i);
        }

        for &lhs_len in SIZES {
            for &rhs_len in SIZES {
                let wide_len = lhs_len + rhs_len;
                let mut out_candidates = [
                    0, 1, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, lhs_len, rhs_len, 255,
                    256, 257, 511, 512, 513, wide_len,
                ];
                out_candidates.sort_unstable();

                let mut prev = usize::MAX;
                for &out_len in &out_candidates {
                    if out_len == prev || out_len > wide_len {
                        continue;
                    }
                    prev = out_len;

                    for add in [false, true] {
                        let mut karatsuba_out = [Limb::from(0x5au8); MAX_LEN * 2];
                        let mut schoolbook_out = [Limb::from(0x5au8); MAX_LEN * 2];
                        if !add {
                            schoolbook_out[..out_len].fill(Limb::ZERO);
                        }

                        let k_carry = wrapping_mul(
                            UintRef::new(&lhs_buf[..lhs_len]),
                            UintRef::new(&rhs_buf[..rhs_len]),
                            UintRef::new_mut(&mut karatsuba_out[..out_len]),
                            add,
                        );
                        let s_carry = schoolbook::wrapping_mul_add(
                            &lhs_buf[..lhs_len],
                            &rhs_buf[..rhs_len],
                            &mut schoolbook_out[..out_len],
                        );

                        assert_eq!(
                            karatsuba_out[..out_len],
                            schoolbook_out[..out_len],
                            "output mismatch for lhs_len={lhs_len}, rhs_len={rhs_len}, out_len={out_len}, add={add}"
                        );
                        assert_eq!(
                            k_carry, s_carry,
                            "carry mismatch for lhs_len={lhs_len}, rhs_len={rhs_len}, out_len={out_len}, add={add}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn wrapping_square_boundary_sizes() {
        const MAX_LEN: usize = if cfg!(miri) { 33 } else { 513 };
        const SIZES: &[usize] = if cfg!(miri) {
            &[0, 1, 15, 16, 17, 32, 33]
        } else {
            &[
                0, 1, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, 255, 256, 257, 511, 512,
                513,
            ]
        };

        let mut buf = [Limb::ZERO; MAX_LEN];
        for i in 0..MAX_LEN {
            buf[i] = test_limb(0x9999_aaaa_bbbb_cccc, i);
        }

        for &len in SIZES {
            let wide_len = len * 2;
            let mut out_candidates = [
                0, 1, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, len, 255, 256, 257, 511,
                512, 513, wide_len,
            ];
            out_candidates.sort_unstable();

            let mut prev = usize::MAX;
            for &out_len in &out_candidates {
                if out_len == prev || out_len > wide_len {
                    continue;
                }
                prev = out_len;

                let mut karatsuba_out = [Limb::from(0x5au8); MAX_LEN * 2];
                let mut schoolbook_out = [Limb::ZERO; MAX_LEN * 2];

                let k_carry = wrapping_square(
                    UintRef::new(&buf[..len]),
                    UintRef::new_mut(&mut karatsuba_out[..out_len]),
                );
                let _s_carry =
                    schoolbook::wrapping_square(&buf[..len], &mut schoolbook_out[..out_len]);

                assert_eq!(
                    karatsuba_out[..out_len],
                    schoolbook_out[..out_len],
                    "square mismatch for len={len}, out_len={out_len}"
                );
                if out_len == wide_len {
                    assert_eq!(
                        k_carry,
                        Limb::ZERO,
                        "wide square carry must be zero for len={len}"
                    );
                }
            }
        }
    }

    #[test]
    fn fixed_size_large_uint_mul_and_square() {
        const N: usize = if cfg!(miri) { 17 } else { 257 };
        const M: usize = if cfg!(miri) { 19 } else { 512 };

        let mut a = Uint::<N>::ZERO;
        let mut b = Uint::<M>::ZERO;
        for i in 0..N {
            a.limbs[i] = test_limb(0x1234_5678_9abc_def0, i);
        }
        for i in 0..M {
            b.limbs[i] = test_limb(0x0fed_cba9_8765_4321, i);
        }

        let (wide_lo, wide_hi) = a.widening_mul(&b);
        let (wide_lo_rev, wide_hi_rev) = b.widening_mul(&a);
        let mut expected_wide = [Limb::ZERO; N + M];
        let (exp_lo, exp_hi) = expected_wide.split_at_mut(N);
        schoolbook::mul_wide(a.as_limbs(), b.as_limbs(), exp_lo, exp_hi);
        assert_eq!(wide_lo.as_limbs(), &expected_wide[..N]);
        assert_eq!(wide_hi.as_limbs(), &expected_wide[N..]);
        assert_eq!(wide_lo_rev.as_limbs(), &expected_wide[..M]);
        assert_eq!(wide_hi_rev.as_limbs(), &expected_wide[M..]);

        assert_eq!(a.wrapping_mul(&b).as_limbs(), &expected_wide[..N]);
        assert_eq!(b.wrapping_mul(&a).as_limbs(), &expected_wide[..M]);

        let (sq_lo, sq_hi) = a.widening_square();
        let mut expected_sq = [Limb::ZERO; N * 2];
        let (exp_sq_lo, exp_sq_hi) = expected_sq.split_at_mut(N);
        schoolbook::square_wide(a.as_limbs(), exp_sq_lo, exp_sq_hi);
        assert_eq!(sq_lo.as_limbs(), &expected_sq[..N]);
        assert_eq!(sq_hi.as_limbs(), &expected_sq[N..]);
        assert_eq!(a.wrapping_square().as_limbs(), &expected_sq[..N]);
    }

    #[test]
    fn const_eval_large_wrapping_mul_and_square() {
        const fn compute() -> ([Limb; 257], Limb, [Limb; 514], Limb) {
            let mut a = [Limb::ZERO; 257];
            let mut b = [Limb::ZERO; 257];
            a[0] = Limb(3);
            a[256] = Limb(5);
            b[0] = Limb(7);
            b[256] = Limb(11);

            let mut mul_out = [Limb::ZERO; 257];
            let mul_carry = wrapping_mul(
                UintRef::new(&a),
                UintRef::new(&b),
                UintRef::new_mut(&mut mul_out),
                false,
            );

            let mut sq_out = [Limb::ZERO; 514];
            let sq_carry = wrapping_square(UintRef::new(&a), UintRef::new_mut(&mut sq_out));

            (mul_out, mul_carry, sq_out, sq_carry)
        }

        const RES: ([Limb; 257], Limb, [Limb; 514], Limb) = compute();
        assert_eq!(RES.0[0], Limb(21));
        assert_eq!(RES.0[256], Limb(68));
        assert_eq!(RES.1, Limb::ZERO);
        assert_eq!(RES.2[0], Limb(9));
        assert_eq!(RES.2[256], Limb(30));
        assert_eq!(RES.2[512], Limb(25));
        assert_eq!(RES.3, Limb::ZERO);
    }

    #[cfg(feature = "rand_core")]
    #[test]
    fn wrapping_mul_sizes() {
        const SIZE: usize = if cfg!(miri) { 10 } else { 40 };
        let mut rng = chacha20::ChaCha8Rng::seed_from_u64(1);
        for n in 0..100 {
            let a = Uint::<SIZE>::random_from_rng(&mut rng);
            let b = Uint::<SIZE>::random_from_rng(&mut rng);
            let size_a = rng.next_u32() as usize % SIZE;
            let size_b = rng.next_u32() as usize % SIZE;
            let a = a.as_uint_ref().leading(size_a);
            let b = b.as_uint_ref().leading(size_b);
            let mut wide = [Limb::ZERO; SIZE * 2];
            wrapping_mul(a, b, UintRef::new_mut(&mut wide[..size_a + size_b]), false);
            for size in 0..size_a + size_b {
                let mut check = [Limb::ZERO; SIZE * 2];
                let wrapped = UintRef::new_mut(&mut check[..size]);
                wrapping_mul(b, a, wrapped, false);
                assert_eq!(
                    wrapped,
                    UintRef::new(&wide[..size]),
                    "comparison failed n={n}, a={a}, b={b}, size={size}"
                );
            }
        }
    }

    #[cfg(feature = "rand_core")]
    #[test]
    fn wrapping_square_sizes() {
        const SIZE: usize = if cfg!(miri) { 10 } else { 40 };
        let mut rng = chacha20::ChaCha8Rng::seed_from_u64(1);
        for n in 0..100 {
            let a = Uint::<SIZE>::random_from_rng(&mut rng);
            let size_a = rng.next_u32() as usize % SIZE;
            let a = a.as_uint_ref().leading(size_a);
            let mut wide = [Limb::ZERO; SIZE * 2];
            wrapping_mul(a, a, UintRef::new_mut(&mut wide[..size_a * 2]), false);

            for size in 0..=size_a * 2 {
                let mut check = [Limb::ZERO; SIZE * 2];
                let wrapped = UintRef::new_mut(&mut check[..size]);
                wrapping_square(a, wrapped);
                assert_eq!(
                    wrapped,
                    UintRef::new(&wide[..size]),
                    "comparison failed n={n}, a={a}, size={size}"
                );
            }
        }
    }
}
