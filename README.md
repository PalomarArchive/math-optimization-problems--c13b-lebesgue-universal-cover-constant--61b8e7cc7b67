# Lebesgue's Convex Universal Covering Constant (`C_13b`)

Lean 4.36.0 (+ Mathlib v4.36.0) formalizations of bounds on Lebesgue's convex universal covering constant $C_{13b}$ ([`teorth/optimizationproblems` constant `13b`](https://teorth.github.io/optimizationproblems/constants/13b.html)).

## Contents

| Directory | Bound | Main Theorem | Palomar Config |
| :--- | :--- | :--- | :--- |
| [`upper-bound-lean/`](upper-bound-lean/) | $C_{13b} < 211023203 / 250000000 = 0.8440928120$ | `C13b.c13b_lebesgue_universal_cover_ub` | `upper-bound-lean/comparator.json` |

See [`upper-bound-lean/README.md`](upper-bound-lean/README.md) for mathematical background, proof architecture, scope, and build instructions.

## Building

```bash
cd upper-bound-lean
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

This work is licensed under [Apache-2.0](LICENSE) (Apache License, Version 2.0). See [NOTICE](NOTICE) for third-party attributions (including code adapted from Ethan Keller's Apache-2.0 `moser-worm-improved-bounds`).
