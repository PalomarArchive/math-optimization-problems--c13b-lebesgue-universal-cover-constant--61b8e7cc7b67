module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Core Definitions, Planar Geometry, and Convex-Polygon Area Upper Bound (`C_13b`)

Defines Lebesgue's convex universal covering constant identically to `Challenge.lean`
(so `Solution` does not import `Challenge`), provides planar inner/cross product and
Euclidean isometry primitives (`rotIso`, `reflIso`, `transIso`), and proves the
exact triangle-area formula and star-triangulation upper bound `volume_convexPolygon_le`
for any convex polygon containing the origin.

Planar definitions and triangle-volume foundation adapted from Apache-2.0 `MoserWorm` (`MoserWorm/Common/Area.lean` and `MoserWorm/Common/Defs.lean` in
`ethan-keller/moser-worm-improved-bounds`, commit `9a3394130fe4f7b1df6ffdeffda16601795d9ce4`,
Copyright (c) 2026 Ethan Keller, licensed under the Apache License, Version 2.0;
modified for `C_13b` definitions and star-triangulation bounds; see `LICENSE` and `NOTICE`).
-/

@[expose] public section

open Set MeasureTheory Complex
open scoped ENNReal

namespace C13b


abbrev Plane := ℂ

def HasUnitDiameter (S : Set Plane) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1

def Covers (K S : Set Plane) : Prop :=
  ∃ g : Plane ≃ᵢ Plane, g '' S ⊆ K

def IsUniversalCover (K : Set Plane) : Prop :=
  ∀ S : Set Plane, HasUnitDiameter S → Covers K S

def IsConvexUniversalCover (K : Set Plane) : Prop :=
  Convex ℝ K ∧ IsUniversalCover K

def coverAreas : Set ℝ≥0∞ :=
  {a | ∃ K : Set Plane, IsConvexUniversalCover K ∧ volume K = a}

noncomputable def lebesgueUniversalCoverConst : ℝ≥0∞ :=
  sInf coverAreas

lemma lebesgueUniversalCoverConst_le_of_cover {K : Set Plane} (hK : IsConvexUniversalCover K) :
    lebesgueUniversalCoverConst ≤ volume K :=
  csInf_le (OrderBot.bddBelow _) ⟨K, hK, rfl⟩


noncomputable def dot2 (u v : Plane) : ℝ := u.re * v.re + u.im * v.im

noncomputable def cross2 (u v : Plane) : ℝ := u.re * v.im - u.im * v.re

noncomputable def unitVec (θ : ℝ) : Plane := ⟨Real.cos θ, Real.sin θ⟩

@[simp] lemma dot2_apply (u v : Plane) : dot2 u v = u.re * v.re + u.im * v.im := rfl
@[simp] lemma cross2_apply (u v : Plane) : cross2 u v = u.re * v.im - u.im * v.re := rfl
@[simp] lemma unitVec_re (θ : ℝ) : (unitVec θ).re = Real.cos θ := rfl
@[simp] lemma unitVec_im (θ : ℝ) : (unitVec θ).im = Real.sin θ := rfl

lemma norm_unitVec (θ : ℝ) : ‖unitVec θ‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  have h : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
    have := Real.cos_sq_add_sin_sq θ; nlinarith
  simp [h]

lemma unitVec_add_pi (θ : ℝ) : unitVec (θ + Real.pi) = -unitVec θ := by
  apply Complex.ext <;> simp [Real.cos_add_pi, Real.sin_add_pi]

lemma dot2_comm (u v : Plane) : dot2 u v = dot2 v u := by simp [dot2]; ring
lemma dot2_add_right (u v w : Plane) : dot2 u (v + w) = dot2 u v + dot2 u w := by simp [dot2]; ring
lemma dot2_add_left (u v w : Plane) : dot2 (u + v) w = dot2 u w + dot2 v w := by simp [dot2]; ring
lemma dot2_sub_right (u v w : Plane) : dot2 u (v - w) = dot2 u v - dot2 u w := by simp [dot2]; ring
lemma dot2_sub_left (u v w : Plane) : dot2 (u - v) w = dot2 u w - dot2 v w := by simp [dot2]; ring
lemma dot2_neg_left (u v : Plane) : dot2 (-u) v = -dot2 u v := by simp [dot2]; ring
lemma dot2_neg_right (u v : Plane) : dot2 u (-v) = -dot2 u v := by simp [dot2]; ring
lemma dot2_smul_left (t : ℝ) (u v : Plane) : dot2 (t • u) v = t * dot2 u v := by
  simp [dot2]; ring
lemma dot2_smul_right (t : ℝ) (u v : Plane) : dot2 u (t • v) = t * dot2 u v := by
  simp [dot2]; ring

lemma dot2_self (u : Plane) : dot2 u u = ‖u‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, dot2]

lemma norm_sub_sq_dot2 (u v : Plane) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * dot2 u v + ‖v‖ ^ 2 := by
  rw [← dot2_self, ← dot2_self, ← dot2_self]
  simp only [dot2_apply, Complex.sub_re, Complex.sub_im]
  ring

lemma norm_add_sq_dot2 (u v : Plane) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * dot2 u v + ‖v‖ ^ 2 := by
  rw [← dot2_self, ← dot2_self, ← dot2_self]
  simp only [dot2_apply, Complex.add_re, Complex.add_im]
  ring

lemma dot2_le_norm_mul_norm (u v : Plane) : dot2 u v ≤ ‖u‖ * ‖v‖ := by
  have hsq : (dot2 u v) ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply, dot2_apply]
    nlinarith [sq_nonneg (u.re * v.im - u.im * v.re)]
  have hnn : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg u) (norm_nonneg v)
  nlinarith

lemma abs_dot2_le_norm_mul_norm (u v : Plane) : |dot2 u v| ≤ ‖u‖ * ‖v‖ := by
  rw [abs_le]
  refine ⟨?_, dot2_le_norm_mul_norm u v⟩
  have h := dot2_le_norm_mul_norm (-u) v
  rw [dot2_neg_left, norm_neg] at h
  linarith

lemma dot2_le_norm_of_unit {u : Plane} (hu : ‖u‖ = 1) (v : Plane) : dot2 u v ≤ ‖v‖ := by
  have := dot2_le_norm_mul_norm u v; rw [hu, one_mul] at this; exact this

lemma cross2_self (u : Plane) : cross2 u u = 0 := by simp [cross2]; ring
lemma cross2_swap (u v : Plane) : cross2 u v = -cross2 v u := by simp [cross2]; ring
lemma cross2_smul_right (u : Plane) (t : ℝ) (v : Plane) : cross2 u (t • v) = t * cross2 u v := by
  simp [cross2]; ring

noncomputable def rotIso (θ : ℝ) : Plane ≃ᵢ Plane where
  toFun z := unitVec θ * z
  invFun z := unitVec (-θ) * z
  left_inv z := by
    dsimp only
    rw [← mul_assoc]
    have h1 : unitVec (-θ) * unitVec θ = 1 := by
      apply Complex.ext
      · simp [unitVec, Real.cos_neg, Real.sin_neg]; nlinarith [Real.cos_sq_add_sin_sq θ]
      · simp [unitVec, Real.cos_neg, Real.sin_neg]; ring
    rw [h1, one_mul]
  right_inv z := by
    dsimp only
    rw [← mul_assoc]
    have h1 : unitVec θ * unitVec (-θ) = 1 := by
      apply Complex.ext
      · simp [unitVec, Real.cos_neg, Real.sin_neg]; nlinarith [Real.cos_sq_add_sin_sq θ]
      · simp [unitVec, Real.cos_neg, Real.sin_neg]; ring
    rw [h1, one_mul]
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    simp only [Complex.dist_eq, ← mul_sub, norm_mul, norm_unitVec, one_mul]

noncomputable def reflIso (θ : ℝ) : Plane ≃ᵢ Plane where
  toFun z := unitVec (2 * θ) * starRingEnd ℂ z
  invFun z := unitVec (2 * θ) * starRingEnd ℂ z
  left_inv z := by
    dsimp only
    rw [map_mul, Complex.conj_conj, ← mul_assoc]
    have h1 : unitVec (2 * θ) * starRingEnd ℂ (unitVec (2 * θ)) = 1 := by
      apply Complex.ext
      · simp [unitVec]; nlinarith [Real.cos_sq_add_sin_sq (2 * θ)]
      · simp [unitVec]; ring
    rw [h1, one_mul]
  right_inv z := by
    dsimp only
    rw [map_mul, Complex.conj_conj, ← mul_assoc]
    have h1 : unitVec (2 * θ) * starRingEnd ℂ (unitVec (2 * θ)) = 1 := by
      apply Complex.ext
      · simp [unitVec]; nlinarith [Real.cos_sq_add_sin_sq (2 * θ)]
      · simp [unitVec]; ring
    rw [h1, one_mul]
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    simp only [Complex.dist_eq, ← mul_sub, norm_mul, norm_unitVec, one_mul, ← map_sub,
      Complex.norm_conj]

noncomputable def transIso (t : Plane) : Plane ≃ᵢ Plane where
  toFun z := z + t
  invFun z := z - t
  left_inv z := by dsimp only; ring
  right_inv z := by dsimp only; ring
  isometry_toFun := Isometry.of_dist_eq fun x y => by simp [Complex.dist_eq]

@[simp] lemma rotIso_apply (θ : ℝ) (z : Plane) : rotIso θ z = unitVec θ * z := rfl
@[simp] lemma reflIso_apply (θ : ℝ) (z : Plane) : reflIso θ z = unitVec (2 * θ) * starRingEnd ℂ z := rfl
@[simp] lemma transIso_apply (t z : Plane) : transIso t z = z + t := rfl

lemma dot2_unitVec_rotIso (α θ : ℝ) (z : Plane) :
    dot2 (unitVec α) (rotIso θ z) = dot2 (unitVec (α - θ)) z := by
  simp only [dot2_apply, rotIso_apply, unitVec_re, unitVec_im, Complex.mul_re, Complex.mul_im,
    Real.cos_sub, Real.sin_sub]
  ring

lemma dot2_unitVec_reflIso (α θ : ℝ) (z : Plane) :
    dot2 (unitVec α) (reflIso θ z) = dot2 (unitVec (2 * θ - α)) z := by
  simp only [dot2_apply, reflIso_apply, unitVec_re, unitVec_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Real.cos_sub, Real.sin_sub]
  ring


private lemma cross2_isLinearMap_right (u : Plane) : IsLinearMap ℝ (cross2 u) := by
  constructor
  · intro x y; simp only [cross2_apply, Complex.add_re, Complex.add_im]; ring
  · intro t x; simp only [cross2_apply, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring

private noncomputable def cross2L (u : Plane) : Plane →ₗ[ℝ] ℝ :=
  IsLinearMap.mk' (cross2 u) (cross2_isLinearMap_right u)

private lemma volume_setOf_cross2_eq (u : Plane) (hu : u ≠ 0) (c : ℝ) :
    volume {z : Plane | cross2 u z = c} = 0 := by
  have hN : 0 < u.re * u.re + u.im * u.im := by
    simpa [Complex.normSq_apply] using Complex.normSq_pos.mpr hu
  have hIu : cross2 u (Complex.I * u) = u.re * u.re + u.im * u.im := by
    simp only [cross2_apply, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
  have hker : volume {z : Plane | cross2 u z = 0} = 0 := by
    have hset : {z : Plane | cross2 u z = 0} = (LinearMap.ker (cross2L u) : Set Plane) := by
      ext z; rfl
    rw [hset]
    refine Measure.addHaar_submodule volume _ fun htop => ?_
    have hmem : Complex.I * u ∈ LinearMap.ker (cross2L u) := by rw [htop]; trivial
    change cross2 u (Complex.I * u) = 0 at hmem
    rw [hIu] at hmem
    linarith
  have hcp : cross2 u ((c / (u.re * u.re + u.im * u.im)) • (Complex.I * u)) = c := by
    rw [cross2_smul_right, hIu]; exact div_mul_cancel₀ c hN.ne'
  set p : Plane := (c / (u.re * u.re + u.im * u.im)) • (Complex.I * u)
  have hshift : {z : Plane | cross2 u z = c} = (fun w => p + w) '' {z : Plane | cross2 u z = 0} := by
    ext z; simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · intro hz; refine ⟨z - p, ?_, by ring⟩
      have e : cross2 u (z - p) = cross2 u z - cross2 u p := by
        simp only [cross2_apply, Complex.sub_re, Complex.sub_im]; ring
      rw [e, hz, hcp, sub_self]
    · rintro ⟨y, hy, rfl⟩
      have e : cross2 u (p + y) = cross2 u p + cross2 u y := by
        simp only [cross2_apply, Complex.add_re, Complex.add_im]; ring
      rw [e, hy, hcp, add_zero]
  have himg : (fun w : Plane => p + w) '' {z : Plane | cross2 u z = 0} =
      (fun w : Plane => -p + w) ⁻¹' {z : Plane | cross2 u z = 0} := by
    ext z; simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro hz; exact ⟨-p + z, hz, by ring⟩
  rw [hshift, himg, measure_preimage_add]
  exact hker

private def stdTriangle : Set Plane := {z : Plane | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 1}
private def stdTriangleR : Set Plane := {z : Plane | z.re ≤ 1 ∧ z.im ≤ 1 ∧ 1 ≤ z.re + z.im}
private def unitSquare : Set Plane := {z : Plane | z.re ∈ Icc (0 : ℝ) 1 ∧ z.im ∈ Icc (0 : ℝ) 1}

private lemma convex_stdTriangle : Convex ℝ stdTriangle := by
  intro x hx y hy s t hs ht hst
  obtain ⟨hx1, hx2, hx3⟩ := hx; obtain ⟨hy1, hy2, hy3⟩ := hy
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  · exact add_nonneg (mul_nonneg hs hx1) (mul_nonneg ht hy1)
  · exact add_nonneg (mul_nonneg hs hx2) (mul_nonneg ht hy2)
  · nlinarith [mul_le_mul_of_nonneg_left hx3 hs, mul_le_mul_of_nonneg_left hy3 ht]

private lemma measurableSet_stdTriangleR : MeasurableSet stdTriangleR := by
  have h1 : MeasurableSet {z : Plane | z.re ≤ 1} := measurableSet_le Complex.measurable_re measurable_const
  have h2 : MeasurableSet {z : Plane | z.im ≤ 1} := measurableSet_le Complex.measurable_im measurable_const
  have h3 : MeasurableSet {z : Plane | 1 ≤ z.re + z.im} :=
    measurableSet_le measurable_const (Complex.measurable_re.add Complex.measurable_im)
  have h : stdTriangleR = {z : Plane | z.re ≤ 1} ∩ ({z : Plane | z.im ≤ 1} ∩ {z : Plane | 1 ≤ z.re + z.im}) := by
    ext z; simp only [stdTriangleR, Set.mem_ofPred_eq, Set.mem_inter_iff]
  rw [h]; exact h1.inter (h2.inter h3)

private lemma stdTriangle_eq_hull : convexHull ℝ ({0, 1, I} : Set Plane) = stdTriangle := by
  apply Subset.antisymm
  · apply convexHull_min _ convex_stdTriangle
    rintro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl <;> simp [stdTriangle]
  · intro z ⟨h1, h2, h3⟩
    have h0 : (0 : Plane) ∈ convexHull ℝ ({0, 1, I} : Set Plane) := subset_convexHull ℝ _ (by simp)
    have hone : (1 : Plane) ∈ convexHull ℝ ({0, 1, I} : Set Plane) := subset_convexHull ℝ _ (by simp)
    have hI : I ∈ convexHull ℝ ({0, 1, I} : Set Plane) := subset_convexHull ℝ _ (by simp)
    rcases eq_or_lt_of_le (add_nonneg h1 h2) with heq | hpos
    · have hz0 : z = 0 := Complex.ext (by simp; linarith) (by simp; linarith)
      rw [hz0]; exact h0
    · have hw : ((z.re / (z.re + z.im)) • (1 : Plane) + (z.im / (z.re + z.im)) • I) ∈
          convexHull ℝ ({0, 1, I} : Set Plane) :=
        (convex_convexHull ℝ _) hone hI (div_nonneg h1 hpos.le) (div_nonneg h2 hpos.le)
          (by field_simp [hpos.ne'])
      have hcomb := (convex_convexHull ℝ ({0, 1, I} : Set Plane)) hw h0 hpos.le
        (by linarith : (0 : ℝ) ≤ 1 - (z.re + z.im)) (by ring)
      have hzeq : (z.re + z.im) • ((z.re / (z.re + z.im)) • (1 : Plane) +
          (z.im / (z.re + z.im)) • I) + (1 - (z.re + z.im)) • (0 : Plane) = z := by
        apply Complex.ext
        · simp only [Complex.add_re, Complex.smul_re, Complex.one_re, Complex.I_re, Complex.zero_re,
            smul_eq_mul]; field_simp [hpos.ne']; ring
        · simp only [Complex.add_im, Complex.smul_im, Complex.one_im, Complex.I_im, Complex.zero_im,
            smul_eq_mul]; field_simp [hpos.ne']; ring
      rw [← hzeq]; exact hcomb

private lemma volume_unitSquare : volume unitSquare = 1 := by
  have h : unitSquare = Complex.measurableEquivRealProd ⁻¹' (Icc 0 1 ×ˢ Icc 0 1) := by
    ext z
    simp only [unitSquare, Set.mem_preimage, Complex.measurableEquivRealProd_apply, Set.mem_prod,
      Set.mem_ofPred_eq]
  rw [h, Complex.volume_preserving_equiv_real_prod.measure_preimage
    ((measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet)]
  rw [show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl]
  rw [Measure.prod_prod, Real.volume_Icc]; norm_num

private lemma volume_stdTriangle : volume stdTriangle = ENNReal.ofReal (1 / 2) := by
  have hunion : stdTriangle ∪ stdTriangleR = unitSquare := by
    ext z; simp only [stdTriangle, stdTriangleR, unitSquare, Set.mem_union, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩
      · exact ⟨⟨by linarith, h1⟩, ⟨by linarith, h2⟩⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      rcases le_total (z.re + z.im) 1 with h | h
      · exact Or.inl ⟨h1, h3, h⟩
      · exact Or.inr ⟨h2, h4, h⟩
  have hvolR : volume stdTriangleR = volume stdTriangle := by
    have h : stdTriangleR =
        (fun z : Plane => -z) ⁻¹' ((fun z : Plane => (1 + I) + z) ⁻¹' stdTriangle) := by
      ext z; simp only [stdTriangle, stdTriangleR, Set.mem_preimage, Set.mem_ofPred_eq,
        Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩
    rw [h, show (fun z : Plane => -z) = Neg.neg from rfl, Measure.measure_preimage_neg]
    exact measure_preimage_add volume _ _
  have hinter : volume (stdTriangle ∩ stdTriangleR) = 0 := by
    apply measure_mono_null _ (volume_setOf_cross2_eq (1 - I) (by norm_num [Complex.ext_iff]) 1)
    rintro z ⟨⟨_, _, h3⟩, ⟨_, _, h6⟩⟩
    change cross2 (1 - I) z = 1
    simp only [cross2_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im]; linarith
  have hkey := measure_union_add_inter (μ := volume) stdTriangle measurableSet_stdTriangleR
  rw [hunion, hinter, volume_unitSquare, add_zero, hvolR] at hkey
  have hfin : volume stdTriangle ≠ ⊤ := by
    intro htop; rw [htop] at hkey; simp at hkey
  have h2 := congrArg ENNReal.toReal hkey
  rw [ENNReal.toReal_add hfin hfin, ENNReal.toReal_one] at h2
  rw [← ENNReal.ofReal_toReal hfin, show (volume stdTriangle).toReal = 1 / 2 by linarith]

private noncomputable def spanMap (u v : Plane) : Plane →ₗ[ℝ] Plane where
  toFun z := z.re • u + z.im • v
  map_add' z w := by simp only [Complex.add_re, Complex.add_im, add_smul]; abel
  map_smul' t z := by simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]

private lemma det_spanMap (u v : Plane) : LinearMap.det (spanMap u v) = cross2 u v := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    spanMap, LinearMap.coe_mk, AddHom.coe_mk, cross2_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    one_smul, zero_smul, add_zero, zero_add]
  ring

theorem volume_triangle_zero (u v : Plane) :
    volume (convexHull ℝ ({0, u, v} : Set Plane)) = ENNReal.ofReal (|cross2 u v| / 2) := by
  have h2 : convexHull ℝ ({0, u, v} : Set Plane) = ⇑(spanMap u v) '' stdTriangle := by
    rw [← stdTriangle_eq_hull, LinearMap.image_convexHull]
    congr 1
    rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, map_zero]
    simp [spanMap]
  rw [h2, Measure.addHaar_image_linearMap, det_spanMap, volume_stdTriangle,
    ← ENNReal.ofReal_mul (abs_nonneg _), mul_one_div]

lemma exists_cyclic_nonneg_nonpos {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ)
    (hpos : ∃ i, 0 ≤ f i) (hneg : ∃ j, f j ≤ 0) :
    ∃ k : Fin n, 0 ≤ f k ∧ f ⟨(k.1 + 1) % n, Nat.mod_lt _ hn⟩ ≤ 0 := by
  obtain ⟨i, hi⟩ := hpos
  obtain ⟨j, hj⟩ := hneg
  by_contra hall
  push Not at hall
  have hstep : ∀ m : ℕ, 0 ≤ f ⟨(i.1 + m) % n, Nat.mod_lt _ hn⟩ := by
    intro m
    induction m with
    | zero =>
      have hidx : (⟨(i.1 + 0) % n, Nat.mod_lt _ hn⟩ : Fin n) = i :=
        Fin.ext (by dsimp only; rw [add_zero]; exact Nat.mod_eq_of_lt i.2)
      rw [hidx]; exact hi
    | succ m ih =>
      have hgt := hall ⟨(i.1 + m) % n, Nat.mod_lt _ hn⟩ ih
      have hidx : (⟨((i.1 + m) % n + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) =
          ⟨(i.1 + (m + 1)) % n, Nat.mod_lt _ hn⟩ :=
        Fin.ext (by dsimp only; rw [← Nat.add_assoc, Nat.mod_add_mod])
      rw [hidx] at hgt
      exact hgt.le
  have hall_ge : ∀ k : Fin n, 0 ≤ f k := by
    intro k
    have hidx : (⟨(i.1 + (n - i.1 + k.1)) % n, Nat.mod_lt _ hn⟩ : Fin n) = k :=
      Fin.ext (by
        dsimp only
        have : i.1 + (n - i.1 + k.1) = n + k.1 := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt k.2])
    rw [← hidx]; exact hstep (n - i.1 + k.1)
  let pred : Fin n := ⟨(j.1 + n - 1) % n, Nat.mod_lt _ hn⟩
  have hidx : (⟨(pred.1 + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = j :=
    Fin.ext (by
      dsimp only [pred]
      have h1 : ((j.1 + n - 1) % n + 1) % n = (j.1 + n - 1 + 1) % n := Nat.mod_add_mod _ _ _
      have h2 : j.1 + n - 1 + 1 = j.1 + n := by omega
      rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt j.2])
  have hgt := hall pred (hall_ge pred)
  rw [hidx] at hgt
  linarith

theorem volume_convexPolygon_le {n : ℕ} (hn : 0 < n)
    (v u : Fin n → Plane) (c : Fin n → ℝ) (K : Set Plane)
    (hK : ∀ p ∈ K, ∀ k : Fin n, dot2 (u k) p ≤ c k)
    (hc : ∀ k : Fin n, 0 < c k)
    (hccw : ∀ k : Fin n, 0 < cross2 (v k) (v ⟨(k.1 + 1) % n, Nat.mod_lt _ hn⟩))
    (hedgeL : ∀ k : Fin n, dot2 (u k) (v k) = c k)
    (hedgeR : ∀ k : Fin n, dot2 (u k) (v ⟨(k.1 + 1) % n, Nat.mod_lt _ hn⟩) = c k)
    (hspan : ∀ p : Plane, (∃ i : Fin n, 0 ≤ cross2 (v i) p) ∧ (∃ j : Fin n, cross2 (v j) p ≤ 0)) :
    volume K ≤ ENNReal.ofReal (∑ k : Fin n, cross2 (v k) (v ⟨(k.1 + 1) % n, Nat.mod_lt _ hn⟩) / 2) := by
  let next : Fin n → Fin n := fun k => ⟨(k.1 + 1) % n, Nat.mod_lt _ hn⟩
  have hsub : K ⊆ ⋃ k : Fin n, convexHull ℝ ({0, v k, v (next k)} : Set Plane) := by
    intro p hp
    obtain ⟨hpos, hneg⟩ := hspan p
    obtain ⟨k, hk1, hk2⟩ := exists_cyclic_nonneg_nonpos hn (fun i => cross2 (v i) p) hpos hneg
    rw [Set.mem_iUnion]
    refine ⟨k, ?_⟩
    set D : ℝ := cross2 (v k) (v (next k))
    have hD : 0 < D := hccw k
    set α : ℝ := cross2 p (v (next k)) / D
    set β : ℝ := cross2 (v k) p / D
    have hα : 0 ≤ α := div_nonneg (by rw [cross2_swap]; linarith) hD.le
    have hβ : 0 ≤ β := div_nonneg hk1 hD.le
    have hp_eq : p = α • v k + β • v (next k) := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, α, β]
        field_simp [hD.ne']; dsimp only [D, cross2_apply]; ring
      · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, α, β]
        field_simp [hD.ne']; dsimp only [D, cross2_apply]; ring
    have hsum_le : α + β ≤ 1 := by
      have hdot : dot2 (u k) p ≤ c k := hK p hp k
      rw [hp_eq, dot2_add_right, dot2_smul_right, dot2_smul_right, hedgeL k, hedgeR k] at hdot
      have hck : 0 < c k := hc k
      nlinarith
    have h0m : (0 : Plane) ∈ convexHull ℝ ({0, v k, v (next k)} : Set Plane) :=
      subset_convexHull ℝ _ (by simp)
    have h1m : v k ∈ convexHull ℝ ({0, v k, v (next k)} : Set Plane) :=
      subset_convexHull ℝ _ (by simp)
    have h2m : v (next k) ∈ convexHull ℝ ({0, v k, v (next k)} : Set Plane) :=
      subset_convexHull ℝ _ (by simp)
    rcases eq_or_lt_of_le (add_nonneg hα hβ) with h0 | hspos
    · have hα0 : α = 0 := by linarith
      have hβ0 : β = 0 := by linarith
      rw [hp_eq, hα0, hβ0, zero_smul, zero_smul, add_zero]
      exact h0m
    · have hmid : (α / (α + β)) • v k + (β / (α + β)) • v (next k) ∈
          convexHull ℝ ({0, v k, v (next k)} : Set Plane) :=
        (convex_convexHull ℝ _) h1m h2m (div_nonneg hα hspos.le) (div_nonneg hβ hspos.le)
          (by field_simp [hspos.ne'])
      have hcomb := (convex_convexHull ℝ ({0, v k, v (next k)} : Set Plane)) hmid h0m hspos.le
        (by linarith : 0 ≤ 1 - (α + β)) (by ring)
      have heq : (α + β) • ((α / (α + β)) • v k + (β / (α + β)) • v (next k)) +
          (1 - (α + β)) • (0 : Plane) = p := by
        rw [hp_eq, smul_add, smul_smul, smul_smul, smul_zero, add_zero,
          mul_div_cancel₀ _ hspos.ne', mul_div_cancel₀ _ hspos.ne']
      rw [← heq]; exact hcomb
  calc
    volume K ≤ volume (⋃ k : Fin n, convexHull ℝ ({0, v k, v (next k)} : Set Plane)) := measure_mono hsub
    _ ≤ ∑ k : Fin n, volume (convexHull ℝ ({0, v k, v (next k)} : Set Plane)) := measure_iUnion_fintype_le _ _
    _ = ∑ k : Fin n, ENNReal.ofReal (cross2 (v k) (v (next k)) / 2) := by
      congr 1; ext k
      rw [volume_triangle_zero, abs_of_pos (hccw k)]
    _ = ENNReal.ofReal (∑ k : Fin n, cross2 (v k) (v (next k)) / 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ => div_nonneg (hccw k).le (by norm_num)]

end C13b
