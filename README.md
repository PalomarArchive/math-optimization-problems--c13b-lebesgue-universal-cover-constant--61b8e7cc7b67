# Upper Bound on Lebesgue's Convex Universal Covering Constant (`C_13b < 16881627 / 20000000`)

Machine-checked Lean 4.36.0 proof that Lebesgue's convex universal covering constant satisfies

`C_13b < 16881627 / 20000000 = 0.84408135`

together with an explicit convex universal cover `K : Set ℂ` of Lebesgue measure strictly below
`16881627 / 20000000`.

## Parameters and Method

1. **Constant-width completion and angle selection (`ConstantWidth.lean`, `AngleSelect.lean`)**:
   Every planar set `S ⊆ ℂ` of diameter at most `1` embeds in a constant-width orbiform `M`.
   Using the polygonal odd-count angle-selection lemma for the `π/3`-antiperiodic hex-deviation
   `hexDev M`, `M` is placed in the unit-inradius regular hexagon `regHex` with
   `hexDev M (-δ) * hexDev M δ ≤ 0`, where `δ = 2 * arctan(13 / 250)`.
2. **Zero-`Γ` single-chord outer polygon (`ZeroGammaData.lean`, `ZeroGammaGeom.lean`)**:
   With `a = 251 / 2000`, `b_V = -37033 / 1000000`, `t = 13 / 250`, the cover `K` is an explicit
   373-half-plane convex outer tangent polygon (`ZG_PLANES`, `FBITS = 44`) certified strictly below
   `16881627 / 20000000` by `exactPoly_volume_lt` and kernel reduction (`decide +kernel`).
3. **Hexagon-side single-point dual (`ZeroGammaProof.lean`)**:
   Replacing the exit-dependent dual vector with the fixed hexagon normal `A_0 = -w` together with
   `H_0 = L(a) - M(D(a))` yields an `x`-independent affine lower bound
   `hexDev M δ ≥ m_0 + gz · (y - V)` valid for all `y ∈ S M`. This rules out simultaneous top exits
   of `M` and its `60°` reflection `S M` across the single outer exit triangle `Δ(I_0, V, W_A)`,
   eliminating the intermediate algebraic curve `Γ` while leaving `m_0 > 1.0e-6`. Lower-left exits
   across `Δ(U_e, T_e, C_LL)` are resolved by the three standard hexagon symmetries.

## Structure (`upper-bound-lean/`)

- `Challenge.lean` — standalone Palomar specification (`C13b.c13b_lebesgue_universal_cover_ub`).
- `Solution.lean` — entry point importing `LebesgueCover.ZeroGammaProof`.
- `LebesgueCover/Defs.lean`, `ConstantWidth.lean` — Euclidean plane, orbiform completion, `regHex`.
- `LebesgueCover/IntervalCore.lean`, `IntervalSound.lean` — `FBITS = 44` interval arithmetic.
- `LebesgueCover/CertCore.lean`, `PolygonSound.lean` — exact polygon area certificate (`< 16881627 / 20000000`).
- `LebesgueCover/AngleSelect.lean` — angle-selection lemma.
- `LebesgueCover/ZeroGammaData.lean` — 373 tagged `FBITS = 44` planes and `zg_area_ok`.
- `LebesgueCover/ZeroGammaGeom.lean` — exact geometry, enclosures, scalar and tag certificates.
- `LebesgueCover/ZeroGammaProof.lean` — universality proof and final theorem.

## License and Attribution

Apache License 2.0; see `LICENSE` and `NOTICE` for full attributions (including MIT-licensed angle
selection and cover structure from Alex Gu / FireflySentinel, 2026, and Apache-2.0 planar geometry
primitives from Ethan Keller, 2026).
