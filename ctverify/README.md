# Constant-time checks

Follow the [`ctverify` installation instructions](https://github.com/RustCrypto/ctverify#usage)
and [Wasmcop setup](https://github.com/RustCrypto/ctverify#wasmcop-experimental),
then run the CI checks from the repository root.

```sh
cargo ctverify run -t 120 --checks control-flow,memory-access,dividend,divisor
cargo ctverify wasmcop --build nlimbs
```

Both builds disable the library's default features and overflow checks.
The `release` build runs the optimized driver. The `nlimbs` build keeps
the library optimized and exercises `nlimbs` from an unoptimized caller.
Use `--build release` or `--build nlimbs` to run just one.

CI runs both builds with BINSEC and only `nlimbs` with Wasmcop.
To try the optimized Wasm driver locally, run `cargo ctverify wasmcop --build release`.
