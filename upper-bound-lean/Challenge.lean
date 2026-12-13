module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.MetricSpace.Isometry

/-!
# Palomar Challenge: Lebesgue's Convex Universal Covering Constant (`C_13b < 211023203 / 250000000`)

Challenge specification for `teorth/optimizationproblems` constant `13b` (Lebesgue's convex
universal covering constant):
- `Plane := ℂ` with its standard Euclidean metric and 2D Lebesgue measure `MeasureTheory.volume`.
- `HasUnitDiameter S` asserts `∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1`.
- `Covers K S` asserts `∃ g : Plane ≃ᵢ Plane, g '' S ⊆ K` (congruent copy via Euclidean isometry,
  including translations, rotations, and reflections).
- `IsConvexUniversalCover K` asserts `Convex ℝ K ∧ ∀ S, HasUnitDiameter S → Covers K S`.
- `lebesgueUniversalCoverConst` is the infimal Lebesgue area over all convex universal covers.

Target statement (`c13b_lebesgue_universal_cover_ub`):
`lebesgueUniversalCoverConst < ENNReal.ofReal (211023203 / 250000000)` and existence of an explicit
convex universal cover `K : Set Plane` with `volume K < ENNReal.ofReal (211023203 / 250000000)`.
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace C13b

/-- The Euclidean plane `ℝ²` identified with `ℂ`, with its standard norm and Lebesgue measure. -/
abbrev Plane := ℂ

/-- A planar subset `S ⊆ ℂ` has diameter at most `1` if every pair of points in `S` is at
Euclidean distance at most `1`. -/
def HasUnitDiameter (S : Set Plane) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1

/-- A set `K ⊆ ℂ` covers `S ⊆ ℂ` if some Euclidean isometry (translation, rotation, or reflection)
maps `S` into `K`. -/
def Covers (K S : Set Plane) : Prop :=
  ∃ g : Plane ≃ᵢ Plane, g '' S ⊆ K

/-- A planar set `K ⊆ ℂ` is a universal cover if it covers every set of diameter at most `1`. -/
def IsUniversalCover (K : Set Plane) : Prop :=
  ∀ S : Set Plane, HasUnitDiameter S → Covers K S

/-- A convex universal cover for Lebesgue's universal covering problem. -/
def IsConvexUniversalCover (K : Set Plane) : Prop :=
  Convex ℝ K ∧ IsUniversalCover K

/-- The set of Lebesgue areas of all convex universal covers in the plane. -/
def coverAreas : Set ℝ≥0∞ :=
  {a | ∃ K : Set Plane, IsConvexUniversalCover K ∧ volume K = a}

/-- Lebesgue's convex universal covering constant `C_{13b}`: the infimal 2D Lebesgue measure over
all convex universal covers of planar sets of diameter at most `1`. -/
noncomputable def lebesgueUniversalCoverConst : ℝ≥0∞ :=
  sInf coverAreas

/-- Unconditional upper bound for Lebesgue's convex universal covering constant `C_{13b}`:
`C_{13b} < 211023203 / 250000000 = 0.8440928120`. -/
theorem c13b_lebesgue_universal_cover_ub :
    lebesgueUniversalCoverConst < ENNReal.ofReal (211023203 / 250000000 : ℝ) ∧
    ∃ K : Set Plane, IsConvexUniversalCover K ∧
      volume K < ENNReal.ofReal (211023203 / 250000000 : ℝ) := by
  sorry

end C13b
