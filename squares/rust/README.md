# Rust Verifiers & Solvers (`squares/rust`)

Self-contained, zero-trust Rust crates for independently verifying (and generating) square-packing lower-bound certificates using exact integer and rational arithmetic (zero floating-point decisions in any bound).

## Crates

| Crate | Purpose | Quick Start |
|---|---|---|
| [`selector-verify/`](selector-verify/) | Independent exact `BigRational` + `i128` (`2^-40`) 3D adaptive 8-corner concave B&B verifier for 14-ray directional-selector lower bounds (`n = 57`). | `cd selector-verify && cargo test --release && cargo run --release -- verify ../../lower/n57/witness.json` |
