# Constant-time checks

Follow the [`ctverify` installation instructions](https://github.com/RustCrypto/ctverify#usage)
and run the CI checks from the repository root.

```sh
cargo ctverify run -t 120 --checks control-flow,memory-access,dividend,divisor
```

Both builds disable the library's default features and overflow checks.
The `release` build runs the optimized driver. The `nlimbs` build keeps
the library optimized and exercises `nlimbs` from an unoptimized caller.
Use `--build release` or `--build nlimbs` to run just one.
