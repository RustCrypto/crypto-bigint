ctverify::check! {
    /// Exercise the branchless replacement for secret bit-length rounding.
    pub fn bits_to_limbs(secret x: u32) -> usize {
        let bits = 127 + (x & 1);
        crypto_bigint::nlimbs(bits)
    }
}
