# Rust Verifiers & Solvers (`squares/rust`)

Self-contained, zero-trust Rust crates for independently verifying (and generating) square-packing lower-bound certificates using exact integer and rational arithmetic (`overflow-checks = true` in release mode, zero floating-point decisions in any bound).

## Crates

| Crate | Purpose | Quick Start |
|---|---|---|
| [`selector-verify/`](selector-verify/) | Independent exact `BigRational` + `i128` (`2^-40`) 3D adaptive 8-corner concave B&B verifier for 14-ray directional-selector lower bounds (`n = 55`: `48.9s` / `457,150` boxes; `n = 57`: `57.1s` / `581,197` boxes on 4 threads). | `cd selector-verify && cargo test --release && cargo run --release -- verify ../../lower/n57/witness.json` |
| [`mark-cover/`](mark-cover/) | Exact-arithmetic mark-cover branch-and-bound prover, independent raw-ray verifier, and Lean 4 exporter (`n = 42`, `s(42) >= 69/10 = 6.90`). | `cd mark-cover && cargo test --release && cargo run --release -- verify ../../lower/n42/cert_n42_6.90.json` |
