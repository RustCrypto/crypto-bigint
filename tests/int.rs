//! Equivalence tests between `crypto_bigint::Int` and `num_bigint::BigInt`.

#![cfg(any(unix, windows))]
#![allow(clippy::integer_division_remainder_used, reason = "test")]

mod common;

use common::{to_bigint, to_biguint};
use crypto_bigint::{
    CheckedSub, Choice, Encoding, Gcd, I256, I512, I1024, NonZero, Odd, U256, U512, U1024, Uint,
    ctutils::{CtEq, CtGt, CtLt, CtSelect},
};
use num_bigint::{BigInt, BigUint, Sign, ToBigInt};
use num_integer::Integer as _;
use num_modular::ModularSymbols;
use num_traits::identities::{One, Zero};
use proptest::prelude::*;

fn to_int(big_int: BigInt) -> I256 {
    let mut input = [0u8; U256::BYTES];
    let (sign, encoded) = big_int.to_bytes_le();
    let l = encoded.len().min(U256::BYTES);
    input[..l].copy_from_slice(&encoded[..l]);
    let abs = *U256::from_le_slice(&input).as_int();
    if let Sign::Minus = sign {
        abs.wrapping_neg()
    } else {
        abs
    }
}

fn to_int_wide(big_int: BigInt) -> I512 {
    let mut input = [0u8; U512::BYTES];
    let (sign, encoded) = big_int.to_bytes_le();
    let l = encoded.len().min(U512::BYTES);
    input[..l].copy_from_slice(&encoded[..l]);
    let abs = *U512::from_le_slice(&input).as_int();
    if let Sign::Minus = sign {
        abs.wrapping_neg()
    } else {
        abs
    }
}

fn to_uint(big_uint: BigUint) -> U256 {
    let mut input = [0u8; U256::BYTES];
    let encoded = big_uint.to_bytes_le();
    let l = encoded.len().min(U256::BYTES);
    input[..l].copy_from_slice(&encoded[..l]);

    U256::from_le_slice(&input)
}

fn to_uint_wide(big_uint: BigUint) -> U512 {
    let mut input = [0u8; U512::BYTES];
    let encoded = big_uint.to_bytes_le();
    let l = encoded.len().min(U512::BYTES);
    input[..l].copy_from_slice(&encoded[..l]);

    U512::from_le_slice(&input)
}

fn i256_min_bigint() -> BigInt {
    to_bigint(&I256::MIN)
}

fn i256_max_bigint() -> BigInt {
    to_bigint(&I256::MAX)
}

fn in_i256_range(x: &BigInt) -> bool {
    x >= &i256_min_bigint() && x <= &i256_max_bigint()
}

prop_compose! {
    fn int()(bytes in any::<[u8; 32]>()) -> I256 {
        *U256::from_le_slice(&bytes).as_int()
    }
}

fn int_with_edges() -> impl Strategy<Value = I256> {
    prop_oneof![
        1 => Just(I256::MIN),
        1 => Just(I256::MINUS_ONE),
        1 => Just(I256::ZERO),
        1 => Just(I256::ONE),
        1 => Just(I256::MAX),
        15 => int(),
    ]
}

prop_compose! {
    fn int_wide()(bytes in any::<[u8; 64]>()) -> I512 {
        *U512::from_le_slice(&bytes).as_int()
    }
}

prop_compose! {
    fn int_1024()(bytes in any::<[u8; 128]>()) -> I1024 {
        *U1024::from_le_slice(&bytes).as_int()
    }
}

prop_compose! {
    fn uint()(bytes in any::<[u8; 32]>()) -> U256 {
        U256::from_le_slice(&bytes)
    }
}

prop_compose! {
    fn odd_uint()(mut bytes in any::<[u8; 32]>()) -> Odd<U256> {
        bytes[0] |= 1;
        U256::from_le_slice(&bytes).to_odd().unwrap()
    }
}

prop_compose! {
    fn nonzero_uint_1024_small()(bytes in any::<[u8; 64]>()) -> NonZero<U1024> {
        let mut val = U1024::from(&U512::from_le_slice(&bytes));
        if val.is_zero().to_bool() {
            val = U1024::ONE;
        }
        val.to_nz().unwrap()
    }
}

proptest! {
    #[test]
    fn roundtrip(a in int_with_edges()) {
        prop_assert_eq!(a, to_int(to_bigint(&a)));
    }

    #[test]
    fn sign_and_abs(a in int_with_edges()) {
        let a_bi = to_bigint(&a);
        let is_neg = a_bi.sign() == Sign::Minus;
        let is_pos = a_bi.sign() == Sign::Plus;
        let is_zero = a_bi.is_zero();

        prop_assert_eq!(a.is_negative().to_bool(), is_neg);
        prop_assert_eq!(a.is_positive().to_bool(), is_pos);
        prop_assert_eq!(a.is_zero().to_bool(), is_zero);
        prop_assert_eq!(a.is_min().to_bool(), a == I256::MIN);
        prop_assert_eq!(a.is_max().to_bool(), a == I256::MAX);

        let expected_abs = to_uint(a_bi.magnitude().clone());
        let (actual_abs, actual_sign) = a.abs_sign();
        prop_assert_eq!(actual_abs, expected_abs);
        prop_assert_eq!(a.abs(), expected_abs);
        prop_assert_eq!(actual_sign.to_bool(), is_neg);

        let rebuilt = I256::new_from_abs_sign(actual_abs, actual_sign);
        prop_assert!(rebuilt.is_some().to_bool());
        prop_assert_eq!(rebuilt.unwrap(), a);

        let into_uint = a.try_into_uint().into_option();
        if is_neg {
            prop_assert!(into_uint.is_none());
        } else {
            prop_assert_eq!(into_uint, Some(expected_abs));
        }
    }

    #[test]
    fn new_from_abs_sign(abs in uint(), is_neg in any::<bool>()) {
        let sign = if is_neg { Choice::TRUE } else { Choice::FALSE };
        let actual = I256::new_from_abs_sign(abs, sign).into_option();
        let abs_bi = to_biguint(&abs).to_bigint().unwrap();
        let expected_bi = if is_neg { -abs_bi } else { abs_bi };

        if in_i256_range(&expected_bi) {
            prop_assert_eq!(actual, Some(to_int(expected_bi)));
        } else {
            prop_assert!(actual.is_none());
        }
    }

    #[test]
    fn cmp_and_ct(a in int_with_edges(), b in int_with_edges()) {
        let a_bi = to_bigint(&a);
        let b_bi = to_bigint(&b);
        let expected_ord = a_bi.cmp(&b_bi);

        prop_assert_eq!(a.cmp(&b), expected_ord);
        prop_assert_eq!(a.cmp_vartime(&b), expected_ord);
        prop_assert_eq!(a.ct_eq(&b).to_bool(), a_bi == b_bi);
        prop_assert_eq!(a.ct_lt(&b).to_bool(), a_bi < b_bi);
        prop_assert_eq!(a.ct_gt(&b).to_bool(), a_bi > b_bi);
        prop_assert_eq!(I256::ct_select(&a, &b, Choice::FALSE), a);
        prop_assert_eq!(I256::ct_select(&a, &b, Choice::TRUE), b);
    }

    #[test]
    fn neg(a in int_with_edges()) {
        let neg_bi = -to_bigint(&a);
        let expected_wrap = to_int(neg_bi.clone());
        let expected_overflow = !in_i256_range(&neg_bi);

        prop_assert_eq!(a.wrapping_neg(), expected_wrap);
        prop_assert_eq!(a.wrapping_neg_if(Choice::FALSE), a);
        prop_assert_eq!(a.wrapping_neg_if(Choice::TRUE), expected_wrap);

        let (actual_val, actual_overflow) = a.overflowing_neg();
        prop_assert_eq!(actual_val, expected_wrap);
        prop_assert_eq!(actual_overflow.to_bool(), expected_overflow);

        let checked = a.checked_neg().into_option();
        if expected_overflow {
            prop_assert!(checked.is_none());
        } else {
            prop_assert_eq!(checked, Some(expected_wrap));
        }
    }

    #[test]
    fn add(a in int_with_edges(), b in int_with_edges()) {
        let sum_bi = to_bigint(&a) + to_bigint(&b);
        let expected_wrap = to_int(sum_bi.clone());
        let expected_overflow = !in_i256_range(&sum_bi);

        prop_assert_eq!(a.wrapping_add(&b), expected_wrap);

        let (actual_val, actual_overflow) = a.overflowing_add(&b);
        prop_assert_eq!(actual_val, expected_wrap);
        prop_assert_eq!(actual_overflow.to_bool(), expected_overflow);

        let checked = a.checked_add(&b).into_option();
        if expected_overflow {
            prop_assert!(checked.is_none());
        } else {
            prop_assert_eq!(checked, Some(expected_wrap));
        }
    }

    #[test]
    fn sub(a in int_with_edges(), b in int_with_edges()) {
        let diff_bi = to_bigint(&a) - to_bigint(&b);
        let expected_wrap = to_int(diff_bi.clone());
        let expected_underflow = !in_i256_range(&diff_bi);

        prop_assert_eq!(a.wrapping_sub(&b), expected_wrap);

        let (actual_val, actual_underflow) = a.underflowing_sub(&b);
        prop_assert_eq!(actual_val, expected_wrap);
        prop_assert_eq!(actual_underflow.to_bool(), expected_underflow);

        let checked = a.checked_sub(&b).into_option();
        if expected_underflow {
            prop_assert!(checked.is_none());
        } else {
            prop_assert_eq!(checked, Some(expected_wrap));
        }
    }

    #[test]
    fn mul(a in int_with_edges(), b in int_with_edges()) {
        let prod_bi = to_bigint(&a) * to_bigint(&b);
        let expected_wrap = to_int(prod_bi.clone());
        let expected_wide = to_int_wide(prod_bi.clone());
        let expected_sat = to_int(prod_bi.clone().clamp(i256_min_bigint(), i256_max_bigint()));

        prop_assert_eq!(a.wrapping_mul(&b), expected_wrap);
        prop_assert_eq!(a.concatenating_mul(&b), expected_wide);
        prop_assert_eq!(a.saturating_mul(&b), expected_sat);

        let checked = a.checked_mul(&b).into_option();
        if in_i256_range(&prod_bi) {
            prop_assert_eq!(checked, Some(expected_wrap));
        } else {
            prop_assert!(checked.is_none());
        }
    }

    #[test]
    fn square(a in int_with_edges()) {
        let a_bi = to_bigint(&a);
        let sq_bi = (&a_bi * &a_bi).to_biguint().unwrap();
        let u256_max = to_biguint(&U256::MAX);

        let expected_wrap = to_uint(sq_bi.clone());
        let expected_wide = to_uint_wide(sq_bi.clone());
        let expected_sat = to_uint(sq_bi.clone().min(u256_max.clone()));

        prop_assert_eq!(a.wrapping_square(), expected_wrap);
        prop_assert_eq!(a.concatenating_square(), expected_wide);
        prop_assert_eq!(a.saturating_square(), expected_sat);

        let checked = a.checked_square().into_option();
        if sq_bi <= u256_max {
            prop_assert_eq!(checked, Some(expected_wrap));
        } else {
            prop_assert!(checked.is_none());
        }
    }

    #[test]
    fn mul_unsigned(a in int_with_edges(), b in uint()) {
        let prod_bi = to_bigint(&a) * to_biguint(&b).to_bigint().unwrap();
        let expected_wide = to_int_wide(prod_bi.clone());

        prop_assert_eq!(a.concatenating_mul_unsigned(&b), expected_wide);

        let expected_checked = in_i256_range(&prod_bi).then(|| to_int(prod_bi));
        prop_assert_eq!(a.checked_mul_unsigned(&b).into_option(), expected_checked);
    }

    #[test]
    fn div_rem(a in int_with_edges(), b in int_with_edges()) {
        let a_bi = to_bigint(&a);
        let b_bi = to_bigint(&b);

        if b_bi.is_zero() {
            prop_assert!(a.checked_div(&b).is_none().to_bool());
            prop_assert!(a.checked_div_vartime(&b).is_none().to_bool());
            return Ok(());
        }

        let b_nz = NonZero::new(b).unwrap();
        let (q_bi, r_bi) = a_bi.div_rem(&b_bi);
        let expected_q = in_i256_range(&q_bi).then(|| to_int(q_bi));
        let expected_r = to_int(r_bi);

        let (actual_q, actual_r) = a.checked_div_rem(&b_nz);
        let (actual_q_vt, actual_r_vt) = a.checked_div_rem_vartime(&b_nz);

        prop_assert_eq!(actual_q.into_option(), expected_q);
        prop_assert_eq!(actual_r, expected_r);
        prop_assert_eq!(actual_q_vt.into_option(), expected_q);
        prop_assert_eq!(actual_r_vt, expected_r);

        prop_assert_eq!(a.checked_div(&b).into_option(), expected_q);
        prop_assert_eq!(a.checked_div_vartime(&b).into_option(), expected_q);
        prop_assert_eq!(a.rem(&b_nz), expected_r);
        prop_assert_eq!(a.rem_vartime(&b_nz), expected_r);
    }

    #[test]
    fn div_rem_floor(a in int_with_edges(), b in int_with_edges()) {
        let a_bi = to_bigint(&a);
        let b_bi = to_bigint(&b);

        if b_bi.is_zero() {
            prop_assert!(a.checked_div_floor(&b).is_none().to_bool());
            prop_assert!(a.checked_div_floor_vartime(&b).is_none().to_bool());
            return Ok(());
        }

        let b_nz = NonZero::new(b).unwrap();
        let (q_bi, r_bi) = a_bi.div_mod_floor(&b_bi);
        let expected_q = in_i256_range(&q_bi).then(|| to_int(q_bi));
        let expected_r = to_int(r_bi);

        let (actual_q, actual_r) = a.checked_div_rem_floor(&b_nz);
        let (actual_q_vt, actual_r_vt) = a.checked_div_rem_floor_vartime(&b_nz);

        prop_assert_eq!(actual_q.into_option(), expected_q);
        prop_assert_eq!(actual_r, expected_r);
        prop_assert_eq!(actual_q_vt.into_option(), expected_q);
        prop_assert_eq!(actual_r_vt, expected_r);

        prop_assert_eq!(a.checked_div_floor(&b).into_option(), expected_q);
        prop_assert_eq!(a.checked_div_floor_vartime(&b).into_option(), expected_q);
    }

    #[test]
    fn div_rem_unsigned(a in int_with_edges(), mut b in uint()) {
        if b.is_zero().to_bool() {
            b = U256::ONE;
        }

        let a_bi = to_bigint(&a);
        let b_bi = to_biguint(&b).to_bigint().unwrap();
        let b_nz = b.to_nz().unwrap();

        let (q_bi, r_bi) = a_bi.div_rem(&b_bi);
        let expected_q = to_int(q_bi);
        let expected_r = to_int(r_bi);

        prop_assert_eq!(a.div_rem_unsigned(&b_nz), (expected_q, expected_r));
        prop_assert_eq!(a.div_rem_unsigned_vartime(&b_nz), (expected_q, expected_r));
        prop_assert_eq!(a.div_unsigned(&b_nz), expected_q);
        prop_assert_eq!(a.div_unsigned_vartime(&b_nz), expected_q);
        prop_assert_eq!(a.rem_unsigned(&b_nz), expected_r);
        prop_assert_eq!(a.rem_unsigned_vartime(&b_nz), expected_r);
    }

    #[test]
    fn div_rem_floor_unsigned(a in int_with_edges(), mut b in uint()) {
        if b.is_zero().to_bool() {
            b = U256::ONE;
        }

        let a_bi = to_bigint(&a);
        let b_bi = to_biguint(&b).to_bigint().unwrap();
        let b_nz = b.to_nz().unwrap();

        let (q_bi, r_bi) = a_bi.div_mod_floor(&b_bi);
        let expected_q = to_int(q_bi);
        let expected_r = to_uint(r_bi.to_biguint().unwrap());

        prop_assert_eq!(a.div_rem_floor_unsigned(&b_nz), (expected_q, expected_r));
        prop_assert_eq!(a.div_rem_floor_unsigned_vartime(&b_nz), (expected_q, expected_r));
        prop_assert_eq!(a.div_floor_unsigned(&b_nz), expected_q);
        prop_assert_eq!(a.div_floor_unsigned_vartime(&b_nz), expected_q);
        prop_assert_eq!(a.normalized_rem(&b_nz), expected_r);
        prop_assert_eq!(a.normalized_rem_vartime(&b_nz), expected_r);
    }

    #[test]
    fn div_unsigned_1024_ct_vs_vartime(num in int_1024(), denom in nonzero_uint_1024_small()) {
        prop_assert_eq!(num.div_rem_unsigned(&denom), num.div_rem_unsigned_vartime(&denom));
        prop_assert_eq!(
            num.div_rem_floor_unsigned(&denom),
            num.div_rem_floor_unsigned_vartime(&denom),
        );
    }

    #[test]
    fn shl(a in int_with_edges(), shift in any::<u16>()) {
        let a_bi = to_bigint(&a);
        // Add a 50% probability of overflow.
        let shift = u32::from(shift) % (I256::BITS * 2);

        let actual_ct = a.overflowing_shl(shift);
        let actual_vartime = a.overflowing_shl_vartime(shift);
        prop_assert_eq!(actual_ct.into_option(), actual_vartime);

        if shift >= I256::BITS {
            prop_assert!(actual_ct.is_none().to_bool());
        } else {
            let expected = to_int(&a_bi << shift);
            prop_assert_eq!(actual_ct.unwrap(), expected);
        }

        let expected_wrap = to_int(&a_bi << (shift % I256::BITS));
        prop_assert_eq!(a.wrapping_shl(shift), expected_wrap);
        prop_assert_eq!(a.wrapping_shl_vartime(shift), expected_wrap);
    }

    #[test]
    fn unbounded_shl(a in int_with_edges(), shift in 0u32..=512) {
        let expected = if shift < I256::BITS {
            to_int(to_bigint(&a) << shift)
        } else {
            I256::ZERO
        };

        prop_assert_eq!(a.unbounded_shl(shift), expected);
        prop_assert_eq!(a.unbounded_shl_vartime(shift), expected);
    }

    #[test]
    fn shr(a in int_with_edges(), shift in any::<u16>()) {
        let a_bi = to_bigint(&a);
        // Add a 50% probability of overflow.
        let shift = u32::from(shift) % (I256::BITS * 2);

        let actual_ct = a.overflowing_shr(shift);
        let actual_vartime = a.overflowing_shr_vartime(shift);
        prop_assert_eq!(actual_ct.into_option(), actual_vartime);

        if shift >= I256::BITS {
            prop_assert!(actual_ct.is_none().to_bool());
        } else {
            let expected = to_int(&a_bi >> shift);
            prop_assert_eq!(actual_ct.unwrap(), expected);
        }

        let expected_wrap = to_int(&a_bi >> (shift % I256::BITS));
        prop_assert_eq!(a.wrapping_shr(shift), expected_wrap);
        prop_assert_eq!(a.wrapping_shr_vartime(shift), expected_wrap);
    }

    #[test]
    fn unbounded_shr(val in int_with_edges(), shift in 0u32..=512) {
        let expected = to_int(to_bigint(&val) >> shift);
        let actual_ct = val.unbounded_shr(shift);
        let actual_vartime = val.unbounded_shr_vartime(shift);

        prop_assert_eq!(actual_ct, expected);
        prop_assert_eq!(actual_vartime, expected);
    }

    #[test]
    fn bitwise(a in int_with_edges(), b in int_with_edges()) {
        let a_bi = to_bigint(&a);
        let b_bi = to_bigint(&b);

        let expected_and = to_int(&a_bi & &b_bi);
        prop_assert_eq!(a.bitand(&b), expected_and);
        prop_assert_eq!(a.wrapping_and(&b), expected_and);
        prop_assert_eq!(a.checked_and(&b).unwrap(), expected_and);

        let expected_or = to_int(&a_bi | &b_bi);
        prop_assert_eq!(a.bitor(&b), expected_or);
        prop_assert_eq!(a.wrapping_or(&b), expected_or);
        prop_assert_eq!(a.checked_or(&b).unwrap(), expected_or);

        let expected_xor = to_int(&a_bi ^ &b_bi);
        prop_assert_eq!(a.bitxor(&b), expected_xor);
        prop_assert_eq!(a.wrapping_xor(&b), expected_xor);
        prop_assert_eq!(a.checked_xor(&b).unwrap(), expected_xor);

        let expected_not = to_int(!&a_bi);
        prop_assert_eq!(a.not(), expected_not);
        prop_assert_eq!(!a, expected_not);
    }

    #[test]
    fn gcd_unsigned(a in int_with_edges(), b in uint()) {
        let a_abs_bi = to_bigint(&a).magnitude().clone();
        let b_bi = to_biguint(&b);
        let expected = to_uint(a_abs_bi.gcd(&b_bi));

        prop_assert_eq!(a.gcd_unsigned(&b), expected);
        prop_assert_eq!(a.gcd_unsigned_vartime(&b), expected);
        prop_assert_eq!(a.gcd(&b), expected);
        prop_assert_eq!(a.gcd_vartime(&b), expected);
    }

    #[test]
    fn xgcd(a in int_with_edges(), b in int_with_edges()) {
        let a_bi = to_bigint(&a);
        let b_bi = to_bigint(&b);

        let out = a.xgcd(&b);
        let g = out.gcd();
        let g_bi = to_biguint(&g).to_bigint().unwrap();
        let (x, y) = out.bezout_coefficients();
        let (lhs_on_gcd, rhs_on_gcd) = out.quotients();

        prop_assert_eq!(g_bi.clone(), a_bi.gcd(&b_bi));
        prop_assert_eq!(&a_bi * to_bigint(&x) + &b_bi * to_bigint(&y), g_bi.clone());

        if !g_bi.is_zero() {
            prop_assert_eq!(to_bigint(&lhs_on_gcd) * &g_bi, a_bi);
            prop_assert_eq!(to_bigint(&rhs_on_gcd) * &g_bi, b_bi);
        }
    }

    #[test]
    fn jacobi_symbol(f in odd_uint(), g in int_with_edges()) {
        let f_bi = to_biguint(&f).to_bigint().unwrap();
        let g_bi = to_bigint(&g);

        let expected = g_bi.jacobi(&f_bi);
        let actual = g.jacobi_symbol(&f) as i8;
        let actual_vartime = g.jacobi_symbol_vartime(&f) as i8;
        prop_assert_eq!(expected, actual);
        prop_assert_eq!(expected, actual_vartime);
    }

    #[test]
    fn invert_mod(a in int_with_edges(), mut m in uint()) {
        if m.is_zero().to_bool() {
            m = Uint::ONE;
        }
        let a_bi = to_bigint(&a);
        let m_bi = to_biguint(&m).to_bigint().unwrap();

        let expected_is_some = a_bi.gcd(&m_bi) == BigInt::one();
        let m_nz = m.to_nz().unwrap();
        let actual = a.invert_mod(&m_nz);
        let actual_is_some = actual.is_some().to_bool();

        prop_assert_eq!(expected_is_some, actual_is_some);

        if actual_is_some {
            let inv = actual.unwrap();
            prop_assert!(inv < m);
            let inv_bi = to_biguint(&inv).to_bigint().unwrap();
            let expected_rem = if m == U256::ONE {
                BigInt::zero()
            } else {
                BigInt::one()
            };
            prop_assert_eq!((&inv_bi * &a_bi).mod_floor(&m_bi), expected_rem);
        }
    }

    #[test]
    fn invert_odd_mod(a in int_with_edges(), m in odd_uint()) {
        let expected = a.invert_mod(m.as_nz_ref()).into_option();
        let actual = a.invert_odd_mod(&m).into_option();
        prop_assert_eq!(actual, expected);
    }

    #[test]
    fn checked_sqrt(a in int_with_edges()) {
        let a_bi = to_bigint(&a);
        let actual_ct = a.checked_sqrt().into_option();
        let actual_vartime = a.checked_sqrt_vartime();
        prop_assert_eq!(actual_ct, actual_vartime);

        if a_bi.sign() == Sign::Minus {
            prop_assert!(actual_ct.is_none());
        } else {
            let root = a_bi.sqrt();
            let expected = (&root * &root == a_bi).then(|| to_int(root));
            prop_assert_eq!(actual_ct, expected);
        }
    }

    #[test]
    fn checked_sqrt_perfect_squares(a in int_with_edges()) {
        // Shift right by 128 so `root <= 2^127` and `root^2 <= 2^254 < I256::MAX`.
        let root = *a.abs().unbounded_shr_vartime(128).as_int();
        let sq = root.wrapping_mul(&root);

        prop_assert_eq!(sq.checked_sqrt().into_option(), Some(root));
        prop_assert_eq!(sq.checked_sqrt_vartime(), Some(root));

        if root > I256::ZERO {
            let non_sq = sq.wrapping_add(&I256::ONE);
            prop_assert!(non_sq.checked_sqrt().is_none().to_bool());
            prop_assert!(non_sq.checked_sqrt_vartime().is_none());
        }
    }

    #[test]
    fn resize(a in int_with_edges(), wide in int_wide()) {
        let widened: I512 = a.resize();
        prop_assert_eq!(to_bigint(&widened), to_bigint(&a));
        prop_assert_eq!(I512::from(&a), widened);

        let narrowed: I256 = wide.resize();
        prop_assert_eq!(narrowed, to_int(to_bigint(&wide)));
    }

    #[test]
    fn encoding(a in int_with_edges()) {
        prop_assert_eq!(a, I256::from_be_bytes(a.to_be_bytes()));
        prop_assert_eq!(a, I256::from_le_bytes(a.to_le_bytes()));
        prop_assert_eq!(a, I256::from_be_hex(&format!("{:X}", a.as_uint())));

        let mut bytes = a.to_be_bytes();
        bytes.as_mut().reverse();
        prop_assert_eq!(a, I256::from_le_bytes(bytes));

        let mut bytes = a.to_le_bytes();
        bytes.as_mut().reverse();
        prop_assert_eq!(a, I256::from_be_bytes(bytes));
    }
}

#[test]
fn boundary_pairs() {
    let edges = [
        I256::MIN,
        I256::MIN.wrapping_add(&I256::ONE),
        I256::from(-2i8),
        I256::MINUS_ONE,
        I256::ZERO,
        I256::ONE,
        I256::from(2i8),
        I256::MAX.wrapping_sub(&I256::ONE),
        I256::MAX,
    ];

    for a in edges {
        let a_bi = to_bigint(&a);
        let neg_bi = -&a_bi;
        assert_eq!(
            a.checked_neg().into_option(),
            in_i256_range(&neg_bi).then(|| to_int(neg_bi)),
        );

        for b in edges {
            let b_bi = to_bigint(&b);

            let sum_bi = &a_bi + &b_bi;
            assert_eq!(
                a.checked_add(&b).into_option(),
                in_i256_range(&sum_bi).then(|| to_int(sum_bi)),
            );

            let diff_bi = &a_bi - &b_bi;
            assert_eq!(
                a.checked_sub(&b).into_option(),
                in_i256_range(&diff_bi).then(|| to_int(diff_bi)),
            );

            let prod_bi = &a_bi * &b_bi;
            assert_eq!(
                a.checked_mul(&b).into_option(),
                in_i256_range(&prod_bi).then(|| to_int(prod_bi)),
            );

            if let Some(b_nz) = NonZero::new(b).into_option() {
                let (q_bi, r_bi) = a_bi.div_rem(&b_bi);
                let (q_ct, r_ct) = a.checked_div_rem(&b_nz);
                assert_eq!(
                    q_ct.into_option(),
                    in_i256_range(&q_bi).then(|| to_int(q_bi))
                );
                assert_eq!(r_ct, to_int(r_bi));

                let (qf_bi, rf_bi) = a_bi.div_mod_floor(&b_bi);
                let (qf_ct, rf_ct) = a.checked_div_rem_floor(&b_nz);
                assert_eq!(
                    qf_ct.into_option(),
                    in_i256_range(&qf_bi).then(|| to_int(qf_bi)),
                );
                assert_eq!(rf_ct, to_int(rf_bi));
            } else {
                assert!(a.checked_div(&b).is_none().to_bool());
                assert!(a.checked_div_floor(&b).is_none().to_bool());
            }

            let out = a.xgcd(&b);
            let g_bi = to_biguint(&out.gcd()).to_bigint().unwrap();
            let (x, y) = out.bezout_coefficients();
            assert_eq!(g_bi, a_bi.gcd(&b_bi));
            assert_eq!(&a_bi * to_bigint(&x) + &b_bi * to_bigint(&y), g_bi);
        }
    }
}
