module

public import LebesgueCover.CertCore
public import LebesgueCover.IntervalSound
public import LebesgueCover.ConstantWidth


@[expose] public section

open Real Complex MeasureTheory
open scoped ENNReal

namespace C13b


lemma getLastD_cons_eq {α : Type} (a : α) (l : List α) :
    (a :: l).getLastD a = (a :: l)[(a :: l).length - 1]'(by simp) := by
  induction l generalizing a with
  | nil => simp
  | cons b tl ih =>
    have h1 : (a :: b :: tl).getLastD a = (b :: tl).getLastD b := by
      simp [List.getLastD]
    rw [h1, ih b]
    simp


noncomputable def planeVec (p : ExactPlane) : Plane :=
  ⟨(p.1 : ℝ) / (ONE : ℝ), (p.2.1 : ℝ) / (ONE : ℝ)⟩

noncomputable def planeOff (p : ExactPlane) : ℝ :=
  (p.2.2 : ℝ) / (ONE : ℝ)

def exactPlaneSet (p : ExactPlane) : Set Plane :=
  { z : Plane | dot2 (planeVec p) z ≤ planeOff p }

def exactPolySet (planes : List ExactPlane) : Set Plane :=
  { z : Plane | ∀ p ∈ planes, z ∈ exactPlaneSet p }

lemma planeVec_inVec2 (p : ExactPlane) :
    inVec2 (planeVec p) ((p.1, p.1), (p.2.1, p.2.1)) :=
  ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩

lemma convex_exactPlaneSet (p : ExactPlane) : Convex ℝ (exactPlaneSet p) := by
  intro x hx y hy a b ha hb hab
  change dot2 (planeVec p) (a • x + b • y) ≤ planeOff p
  rw [dot2_add_right, dot2_smul_right, dot2_smul_right]
  have h1 : a * dot2 (planeVec p) x ≤ a * planeOff p := mul_le_mul_of_nonneg_left hx ha
  have h2 : b * dot2 (planeVec p) y ≤ b * planeOff p := mul_le_mul_of_nonneg_left hy hb
  have h3 : (a + b) * planeOff p = planeOff p := by rw [hab, one_mul]
  linarith only [h1, h2, h3]

lemma convex_exactPolySet (planes : List ExactPlane) : Convex ℝ (exactPolySet planes) := by
  intro x hx y hy a b ha hb hab p hp
  exact convex_exactPlaneSet p (hx p hp) (hy p hp) ha hb hab

lemma checkExactArcPlane_sound {p : ExactPlane} {ctr : Vec2Iv} {c z : Plane}
    (hc : inVec2 c ctr) (hchk : checkExactArcPlane p ctr = true) (hz : ‖z - c‖ ≤ 1) :
    z ∈ exactPlaneSet p := by
  have hO := one_pos_R
  have hO2 : 0 < (ONE : ℝ) * (ONE : ℝ) := mul_pos hO hO
  set nx := p.1; set ny := p.2.1; set d := p.2.2
  have hsq_le : ‖planeVec p‖ ^ 2 ≤ ((divCeil (nx * nx + ny * ny) : Int) : ℝ) / (ONE : ℝ) := by
    have hnorm : ‖planeVec p‖ ^ 2 = ((nx * nx + ny * ny : Int) : ℝ) / ((ONE : ℝ) * (ONE : ℝ)) := by
      rw [Complex.sq_norm, Complex.normSq_apply]; unfold planeVec; dsimp only; push_cast; ring
    rw [hnorm, div_le_div_iff₀ hO2 hO]
    nlinarith only [le_divCeil (nx * nx + ny * ny), hO]
  have hnorm_in : inIv (‖planeVec p‖ ^ 2) (0, divCeil (nx * nx + ny * ny)) :=
    ⟨by simp, hsq_le⟩
  have hrt := inIv_sqrt hnorm_in (by decide : (0 : Int) ≥ 0)
  rw [Real.sqrt_sq (norm_nonneg _)] at hrt
  have hdot_c := inIv_v2Dot (planeVec_inVec2 p) hc
  have hle_int : (v2Dot ((nx, nx), (ny, ny)) ctr).2 +
      (ivSqrt (0, divCeil (nx * nx + ny * ny))).2 ≤ d := by
    unfold checkExactArcPlane at hchk
    simpa [nx, ny, d] using hchk
  have hle_R : (((v2Dot ((nx, nx), (ny, ny)) ctr).2 : ℝ) +
      ((ivSqrt (0, divCeil (nx * nx + ny * ny))).2 : ℝ)) / (ONE : ℝ) ≤ (d : ℝ) / (ONE : ℝ) := by
    rw [div_le_div_iff_of_pos_right hO]
    exact_mod_cast hle_int
  have hcs : dot2 (planeVec p) (z - c) ≤ ‖planeVec p‖ := by
    calc dot2 (planeVec p) (z - c) ≤ ‖planeVec p‖ * ‖z - c‖ := dot2_le_norm_mul_norm _ _
      _ ≤ ‖planeVec p‖ * 1 := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
      _ = ‖planeVec p‖ := mul_one _
  have hsplit : dot2 (planeVec p) z = dot2 (planeVec p) c + dot2 (planeVec p) (z - c) := by
    rw [← dot2_add_right, add_sub_cancel]
  change dot2 (planeVec p) z ≤ (d : ℝ) / (ONE : ℝ)
  rw [add_div] at hle_R
  linarith only [hsplit, hcs, hdot_c.2, hrt.2, hle_R]

lemma checkExactHalfPlane_sound {p : ExactPlane} {nIv : Vec2Iv} {dIv : Iv}
    {n z : Plane} {d : ℝ}
    (hn : inVec2 n nIv) (hd : inIv d dIv) (hchk : checkExactHalfPlane p nIv dIv = true)
    (hzx : |z.re| ≤ 1 / 2) (hzy : |z.im| ≤ 3 / 5) (hdot : dot2 n z ≤ d) :
    z ∈ exactPlaneSet p := by
  have hO := one_pos_R
  unfold checkExactHalfPlane at hchk
  dsimp only at hchk
  set ex := if p.1 - nIv.1.1 ≥ nIv.1.2 - p.1 then p.1 - nIv.1.1 else nIv.1.2 - p.1
  set ey := if p.2.1 - nIv.2.1 ≥ nIv.2.2 - p.2.1 then p.2.1 - nIv.2.1 else nIv.2.2 - p.2.1
  have hparts : (ex ≥ 0 ∧ ey ≥ 0) ∧ dIv.2 + ((ex * 5 + ey * 6) / 10 + 2) ≤ p.2.2 := by
    simpa [ex, ey] using hchk
  have hdx : |(p.1 : ℝ) / (ONE : ℝ) - n.re| ≤ (ex : ℝ) / (ONE : ℝ) := by
    have h1 : (p.1 - nIv.1.1 : Int) ≤ ex := by dsimp only [ex]; split_ifs <;> omega
    have h2 : (nIv.1.2 - p.1 : Int) ≤ ex := by dsimp only [ex]; split_ifs <;> omega
    have h1R : ((p.1 : ℝ) - (nIv.1.1 : ℝ)) / (ONE : ℝ) ≤ (ex : ℝ) / (ONE : ℝ) := by
      rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast h1
    have h2R : ((nIv.1.2 : ℝ) - (p.1 : ℝ)) / (ONE : ℝ) ≤ (ex : ℝ) / (ONE : ℝ) := by
      rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast h2
    rw [sub_div] at h1R h2R
    rw [abs_le]; constructor <;> linarith only [hn.1.1, hn.1.2, h1R, h2R]
  have hdy : |(p.2.1 : ℝ) / (ONE : ℝ) - n.im| ≤ (ey : ℝ) / (ONE : ℝ) := by
    have h1 : (p.2.1 - nIv.2.1 : Int) ≤ ey := by dsimp only [ey]; split_ifs <;> omega
    have h2 : (nIv.2.2 - p.2.1 : Int) ≤ ey := by dsimp only [ey]; split_ifs <;> omega
    have h1R : ((p.2.1 : ℝ) - (nIv.2.1 : ℝ)) / (ONE : ℝ) ≤ (ey : ℝ) / (ONE : ℝ) := by
      rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast h1
    have h2R : ((nIv.2.2 : ℝ) - (p.2.1 : ℝ)) / (ONE : ℝ) ≤ (ey : ℝ) / (ONE : ℝ) := by
      rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast h2
    rw [sub_div] at h1R h2R
    rw [abs_le]; constructor <;> linarith only [hn.2.1, hn.2.2, h1R, h2R]
  have hdiff : dot2 (planeVec p) z - dot2 n z ≤
      ((ex : ℝ) / (ONE : ℝ)) * (1 / 2) + ((ey : ℝ) / (ONE : ℝ)) * (3 / 5) := by
    have hsub : dot2 (planeVec p) z - dot2 n z =
        ((p.1 : ℝ) / (ONE : ℝ) - n.re) * z.re + ((p.2.1 : ℝ) / (ONE : ℝ) - n.im) * z.im := by
      unfold dot2 planeVec; dsimp only; ring
    have hx_le : ((p.1 : ℝ) / (ONE : ℝ) - n.re) * z.re ≤ ((ex : ℝ) / (ONE : ℝ)) * (1 / 2) := by
      calc ((p.1 : ℝ) / (ONE : ℝ) - n.re) * z.re
          ≤ |((p.1 : ℝ) / (ONE : ℝ) - n.re) * z.re| := le_abs_self _
        _ = |(p.1 : ℝ) / (ONE : ℝ) - n.re| * |z.re| := abs_mul _ _
        _ ≤ ((ex : ℝ) / (ONE : ℝ)) * (1 / 2) :=
            mul_le_mul hdx hzx (abs_nonneg _) (div_nonneg (by exact_mod_cast hparts.1.1) hO.le)
    have hy_le : ((p.2.1 : ℝ) / (ONE : ℝ) - n.im) * z.im ≤ ((ey : ℝ) / (ONE : ℝ)) * (3 / 5) := by
      calc ((p.2.1 : ℝ) / (ONE : ℝ) - n.im) * z.im
          ≤ |((p.2.1 : ℝ) / (ONE : ℝ) - n.im) * z.im| := le_abs_self _
        _ = |(p.2.1 : ℝ) / (ONE : ℝ) - n.im| * |z.im| := abs_mul _ _
        _ ≤ ((ey : ℝ) / (ONE : ℝ)) * (3 / 5) :=
            mul_le_mul hdy hzy (abs_nonneg _) (div_nonneg (by exact_mod_cast hparts.1.2) hO.le)
    linarith only [hsub, hx_le, hy_le]
  have hpad_int : ex * 5 + ey * 6 ≤ 10 * ((ex * 5 + ey * 6) / 10 + 2) := by omega
  have hpad_R : ((ex : ℝ) / (ONE : ℝ)) * (1 / 2) + ((ey : ℝ) / (ONE : ℝ)) * (3 / 5) ≤
      (((ex * 5 + ey * 6) / 10 + 2 : Int) : ℝ) / (ONE : ℝ) := by
    have h1 : ((ex : ℝ) * 5 + (ey : ℝ) * 6) ≤ 10 * (((ex * 5 + ey * 6) / 10 + 2 : Int) : ℝ) := by
      exact_mod_cast hpad_int
    have h2 : ((ex : ℝ) / (ONE : ℝ)) * (1 / 2) + ((ey : ℝ) / (ONE : ℝ)) * (3 / 5) =
        ((ex : ℝ) * 5 + (ey : ℝ) * 6) / (10 * (ONE : ℝ)) := by ring
    rw [h2, div_le_div_iff₀ (by positivity) hO]
    nlinarith only [h1, hO]
  have hfin : (dIv.2 : ℝ) / (ONE : ℝ) + (((ex * 5 + ey * 6) / 10 + 2 : Int) : ℝ) / (ONE : ℝ) ≤
      (p.2.2 : ℝ) / (ONE : ℝ) := by
    rw [← add_div, div_le_div_iff_of_pos_right hO]
    exact_mod_cast hparts.2
  change dot2 (planeVec p) z ≤ (p.2.2 : ℝ) / (ONE : ℝ)
  linarith only [hdiff, hpad_R, hfin, hdot, hd.2]


noncomputable def exactVertReal (p1 p2 : ExactPlane) : Plane :=
  let v := exactVertNum p1 p2
  ⟨(v.1 : ℝ) / (v.2.2 : ℝ), (v.2.1 : ℝ) / (v.2.2 : ℝ)⟩

lemma exactVertReal_dot_left {p1 p2 : ExactPlane} (hdet : (exactVertNum p1 p2).2.2 ≠ 0) :
    dot2 (planeVec p1) (exactVertReal p1 p2) = planeOff p1 := by
  have hdetR : ((p1.1 : ℝ) * (p2.2.1 : ℝ) - (p1.2.1 : ℝ) * (p2.1 : ℝ)) ≠ 0 := by
    have h : ((exactVertNum p1 p2).2.2 : ℝ) ≠ 0 := by exact_mod_cast hdet
    unfold exactVertNum at h; dsimp only at h; push_cast at h; exact h
  have hO : (ONE : ℝ) ≠ 0 := one_pos_R.ne'
  unfold dot2 planeVec planeOff exactVertReal exactVertNum
  dsimp only; push_cast
  have hmul : ((p1.1 : ℝ) / (ONE : ℝ)) * (((p1.2.2 : ℝ) * (p2.2.1 : ℝ) - (p2.2.2 : ℝ) * (p1.2.1 : ℝ)) /
        ((p1.1 : ℝ) * (p2.2.1 : ℝ) - (p1.2.1 : ℝ) * (p2.1 : ℝ))) +
      ((p1.2.1 : ℝ) / (ONE : ℝ)) * (((p1.1 : ℝ) * (p2.2.2 : ℝ) - (p2.1 : ℝ) * (p1.2.2 : ℝ)) /
        ((p1.1 : ℝ) * (p2.2.1 : ℝ) - (p1.2.1 : ℝ) * (p2.1 : ℝ))) =
      (((p1.1 : ℝ) * (p2.2.1 : ℝ) - (p1.2.1 : ℝ) * (p2.1 : ℝ)) * (p1.2.2 : ℝ)) /
        ((ONE : ℝ) * ((p1.1 : ℝ) * (p2.2.1 : ℝ) - (p1.2.1 : ℝ) * (p2.1 : ℝ))) := by
    field_simp [hdetR, hO]; ring
  rw [hmul]; field_simp [hdetR, hO]

lemma exactVertReal_dot_right {p1 p2 : ExactPlane} (hdet : (exactVertNum p1 p2).2.2 ≠ 0) :
    dot2 (planeVec p2) (exactVertReal p1 p2) = planeOff p2 := by
  have hdetR : ((p1.1 : ℝ) * (p2.2.1 : ℝ) - (p1.2.1 : ℝ) * (p2.1 : ℝ)) ≠ 0 := by
    have h : ((exactVertNum p1 p2).2.2 : ℝ) ≠ 0 := by exact_mod_cast hdet
    unfold exactVertNum at h; dsimp only at h; push_cast at h; exact h
  have hO : (ONE : ℝ) ≠ 0 := one_pos_R.ne'
  unfold dot2 planeVec planeOff exactVertReal exactVertNum
  dsimp only; push_cast
  have hmul : ((p2.1 : ℝ) / (ONE : ℝ)) * (((p1.2.2 : ℝ) * (p2.2.1 : ℝ) - (p2.2.2 : ℝ) * (p1.2.1 : ℝ)) /
        ((p1.1 : ℝ) * (p2.2.1 : ℝ) - (p1.2.1 : ℝ) * (p2.1 : ℝ))) +
      ((p2.2.1 : ℝ) / (ONE : ℝ)) * (((p1.1 : ℝ) * (p2.2.2 : ℝ) - (p2.1 : ℝ) * (p1.2.2 : ℝ)) /
        ((p1.1 : ℝ) * (p2.2.1 : ℝ) - (p1.2.1 : ℝ) * (p2.1 : ℝ))) =
      (((p1.1 : ℝ) * (p2.2.1 : ℝ) - (p1.2.1 : ℝ) * (p2.1 : ℝ)) * (p2.2.2 : ℝ)) /
        ((ONE : ℝ) * ((p1.1 : ℝ) * (p2.2.1 : ℝ) - (p1.2.1 : ℝ) * (p2.1 : ℝ))) := by
    field_simp [hdetR, hO]; ring
  rw [hmul]; field_simp [hdetR, hO]

lemma dot2_le_exactVertReal_of_cone {p1 p2 : ExactPlane} {u z : Plane}
    (hdet : 0 < (exactVertNum p1 p2).2.2)
    (hc1 : 0 ≤ cross2 (planeVec p1) u) (hc2 : 0 ≤ cross2 u (planeVec p2))
    (hz1 : z ∈ exactPlaneSet p1) (hz2 : z ∈ exactPlaneSet p2) :
    dot2 u z ≤ dot2 u (exactVertReal p1 p2) := by
  have hO := one_pos_R
  have hD_eq : cross2 (planeVec p1) (planeVec p2) =
      ((exactVertNum p1 p2).2.2 : ℝ) / ((ONE : ℝ) * (ONE : ℝ)) := by
    unfold cross2 planeVec exactVertNum; dsimp only; push_cast; ring
  have hD_pos : 0 < cross2 (planeVec p1) (planeVec p2) := by
    rw [hD_eq]; exact div_pos (by exact_mod_cast hdet) (mul_pos hO hO)
  set α := cross2 u (planeVec p2) / cross2 (planeVec p1) (planeVec p2)
  set β := cross2 (planeVec p1) u / cross2 (planeVec p1) (planeVec p2)
  have hα : 0 ≤ α := div_nonneg hc2 hD_pos.le
  have hβ : 0 ≤ β := div_nonneg hc1 hD_pos.le
  have hdecomp : ∀ w : Plane, dot2 u w = α * dot2 (planeVec p1) w + β * dot2 (planeVec p2) w := by
    intro w
    dsimp only [α, β]
    have hD_ne : cross2 (planeVec p1) (planeVec p2) ≠ 0 := hD_pos.ne'
    field_simp [hD_ne]
    unfold dot2 cross2; ring
  rw [hdecomp z, hdecomp (exactVertReal p1 p2),
    exactVertReal_dot_left (ne_of_gt hdet), exactVertReal_dot_right (ne_of_gt hdet)]
  have ha1 : α * dot2 (planeVec p1) z ≤ α * planeOff p1 := mul_le_mul_of_nonneg_left hz1 hα
  have hb2 : β * dot2 (planeVec p2) z ≤ β * planeOff p2 := mul_le_mul_of_nonneg_left hz2 hβ
  linarith only [ha1, hb2]

private lemma checkExactPolyVerts_go_length (prev : ExactPlane) (l : List ExactPlane) (acc : List Vec2Iv)
    (hok : (checkExactPolyVerts.go prev l acc).2 = true) :
    (checkExactPolyVerts.go prev l acc).1.length = acc.length + l.length := by
  induction l generalizing prev acc with
  | nil => simp [checkExactPolyVerts.go]
  | cons hd tl ih =>
    unfold checkExactPolyVerts.go at hok ⊢
    dsimp only at hok ⊢
    by_cases hdet : (exactVertNum prev hd).2.2 ≤ 0
    · simp [hdet] at hok
    · simp only [hdet, ↓reduceIte] at hok ⊢
      have hrec := ih hd _ hok
      simp at hrec ⊢; omega

lemma checkExactPolyVerts_length {planes : List ExactPlane}
    (hok : (checkExactPolyVerts planes).2 = true) :
    (checkExactPolyVerts planes).1.length = planes.length := by
  cases planes with
  | nil => simp [checkExactPolyVerts] at hok
  | cons p0 rest =>
    unfold checkExactPolyVerts at hok ⊢
    simpa using checkExactPolyVerts_go_length _ (p0 :: rest) [] hok

lemma checkExactPolyVerts_sound {planes : List ExactPlane}
    (hok : (checkExactPolyVerts planes).2 = true) :
    ∀ k : Nat, (hk : k < planes.length) →
      let pPrev := planes[if k = 0 then planes.length - 1 else k - 1]'(by split_ifs <;> omega)
      let pCurr := planes[k]'hk
      0 < (exactVertNum pPrev pCurr).2.2 ∧
      inVec2 (exactVertReal pPrev pCurr)
        ((checkExactPolyVerts planes).1[k]'(by rw [checkExactPolyVerts_length hok]; exact hk)) := by
  cases planes with
  | nil => simp [checkExactPolyVerts] at hok
  | cons p0 rest =>
    set lastP := (p0 :: rest).getLastD p0
    have hgo : ∀ (prev : ExactPlane) (l : List ExactPlane) (acc : List Vec2Iv)
        (hr : (checkExactPolyVerts.go prev l acc).2 = true),
          (∀ i : Nat, (hi : i < acc.length) →
            (checkExactPolyVerts.go prev l acc).1[i]'(by rw [checkExactPolyVerts_go_length _ _ _ hr]; omega) =
              acc.reverse[i]'(by simp [hi])) ∧
          (∀ j : Nat, (hj : j < l.length) →
            let pPrev := if h0 : j = 0 then prev else l[j - 1]'(by omega)
            0 < (exactVertNum pPrev (l[j]'hj)).2.2 ∧
            inVec2 (exactVertReal pPrev (l[j]'hj))
              ((checkExactPolyVerts.go prev l acc).1[acc.length + j]'(by rw [checkExactPolyVerts_go_length _ _ _ hr]; omega))) := by
      intro prev l
      induction l generalizing prev with
      | nil =>
        intro acc hr
        exact ⟨fun i hi => by simp [checkExactPolyVerts.go], fun j hj => by simp at hj⟩
      | cons hd tl ih =>
        intro acc hr
        unfold checkExactPolyVerts.go at hr
        dsimp only at hr
        by_cases hdet : (exactVertNum prev hd).2.2 ≤ 0
        · simp [hdet] at hr
        · simp only [hdet, ↓reduceIte] at hr
          have hdet_pos : 0 < (exactVertNum prev hd).2.2 := by omega
          set v := exactVertNum prev hd
          set vx : Iv := (divFloorNat (v.1 * ONE) v.2.2.natAbs, divCeilNat (v.1 * ONE) v.2.2.natAbs)
          set vy : Iv := (divFloorNat (v.2.1 * ONE) v.2.2.natAbs, divCeilNat (v.2.1 * ONE) v.2.2.natAbs)
          have hstep : checkExactPolyVerts.go prev (hd :: tl) acc = checkExactPolyVerts.go hd tl ((vx, vy) :: acc) := by
            conv_lhs => unfold checkExactPolyVerts.go
            change (if v.2.2 ≤ 0 then ([], false) else checkExactPolyVerts.go hd tl ((vx, vy) :: acc)) = _
            simp only [hdet, ↓reduceIte]
          have hrec := ih hd ((vx, vy) :: acc) hr
          have hO := one_pos_R
          have hdn_pos : 0 < v.2.2.natAbs := Int.natAbs_pos.mpr (ne_of_gt hdet_pos)
          have hdn_eq : (v.2.2.natAbs : ℝ) = (v.2.2 : ℝ) := by
            have : (v.2.2.natAbs : Int) = v.2.2 := Int.natAbs_of_nonneg (Int.le_of_lt hdet_pos)
            rw [← Int.cast_natCast, this]
          have hdpR : (0 : ℝ) < (v.2.2 : ℝ) := by exact_mod_cast hdet_pos
          have hv_in : inVec2 (exactVertReal prev hd) (vx, vy) := by
            constructor
            · unfold inIv exactVertReal; dsimp only [vx, v]
              have hfl := divFloorNat_le (v.1 * ONE) hdn_pos
              have hcl := le_divCeilNat (v.1 * ONE) hdn_pos
              rw [hdn_eq] at hfl hcl; push_cast at hfl hcl
              exact ⟨by rw [div_le_div_iff₀ hO hdpR]; linarith only [hfl],
                     by rw [div_le_div_iff₀ hdpR hO]; linarith only [hcl]⟩
            · unfold inIv exactVertReal; dsimp only [vy, v]
              have hfl := divFloorNat_le (v.2.1 * ONE) hdn_pos
              have hcl := le_divCeilNat (v.2.1 * ONE) hdn_pos
              rw [hdn_eq] at hfl hcl; push_cast at hfl hcl
              exact ⟨by rw [div_le_div_iff₀ hO hdpR]; linarith only [hfl],
                     by rw [div_le_div_iff₀ hdpR hO]; linarith only [hcl]⟩
          constructor
          · intro i hi
            have h1 := hrec.1 i (by simp; omega)
            simp only [hstep, h1, List.reverse_cons, List.getElem_append_left, List.length_reverse, hi]
          · intro j hj
            cases j with
            | zero =>
              have h1 := hrec.1 acc.length (by simp)
              refine ⟨hdet_pos, ?_⟩
              have hidx : (checkExactPolyVerts.go prev (hd :: tl) acc).1[acc.length + 0]'(by rw [hstep, checkExactPolyVerts_go_length _ _ _ hr]; simp; omega) = (vx, vy) := by
                simp only [hstep, Nat.add_zero, h1, List.reverse_cons, List.getElem_append_right, List.length_reverse, le_refl, Nat.sub_self, List.getElem_singleton]
              have hidx0 : (checkExactPolyVerts.go prev (hd :: tl) acc).1[acc.length]'(by rw [hstep, checkExactPolyVerts_go_length _ _ _ hr]; simp; omega) = (vx, vy) := hidx
              simp only [Nat.add_zero]
              rw [hidx0]; exact hv_in
            | succ j' =>
              have h2 := hrec.2 j' (by simp at hj; omega)
              have heq_idx : ((vx, vy) :: acc).length + j' = acc.length + (j' + 1) := by simp; omega
              have hstep_get : (checkExactPolyVerts.go prev (hd :: tl) acc).1[acc.length + (j' + 1)]'(by rw [hstep, checkExactPolyVerts_go_length _ _ _ hr]; simp at hj ⊢; omega) =
                  (checkExactPolyVerts.go hd tl ((vx, vy) :: acc)).1[((vx, vy) :: acc).length + j']'(by rw [checkExactPolyVerts_go_length _ _ _ hr]; simp at hj ⊢; omega) := by
                simp only [hstep, heq_idx]
              cases j' with
              | zero =>
                simp only [Nat.add_sub_cancel, ↓reduceDIte, List.getElem_cons_zero, List.getElem_cons_succ, hstep_get] at h2 ⊢
                exact h2
              | succ j'' =>
                simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceDIte, List.getElem_cons_succ, hstep_get] at h2 ⊢
                exact h2
    have hok_go : (checkExactPolyVerts.go lastP (p0 :: rest) []).2 = true := hok
    have hvr := (hgo lastP (p0 :: rest) [] hok_go).2
    have hlast_eq : lastP = (p0 :: rest)[(p0 :: rest).length - 1]'(by simp) := getLastD_cons_eq p0 rest
    intro k hk
    have hk' := hvr k hk
    simp only [List.length_nil, Nat.zero_add] at hk'
    by_cases h0 : k = 0
    · subst h0
      simp only [↓reduceDIte, ↓reduceIte] at hk' ⊢
      rw [← hlast_eq]
      exact hk'
    · simp only [h0, ↓reduceDIte, ↓reduceIte] at hk' ⊢
      exact hk'

lemma checkAngEntry_sound {sPlanes : List ExactPlane} {sVerts : List Vec2Iv} {e : AngEntry}
    (hsok : (checkExactPolyVerts sPlanes).2 = true)
    (hsveq : (checkExactPolyVerts sPlanes).1 = sVerts)
    (hok : checkAngEntry sPlanes sVerts e = true) :
    0 < e.1.2 ∧
    let θ : ℝ := ((e.1.1 : ℝ) / (e.1.2 : ℝ)) * (Real.pi / 180)
    inVec2 (unitVec θ) e.2.1 ∧
    (∀ z ∈ exactPolySet sPlanes,
      dot2 (unitVec θ) z ≤ (e.2.2.1.1 : ℝ) / (ONE : ℝ) ∧
      dot2 (-unitVec θ) z ≤ (e.2.2.1.2 : ℝ) / (ONE : ℝ)) := by
  have hO := one_pos_R
  have hdeg_ne : e.1.2 ≠ 0 := by
    intro h0; unfold checkAngEntry at hok; simp [h0] at hok
  have hdeg_pos : 0 < e.1.2 := Nat.pos_of_ne_zero hdeg_ne
  unfold checkAngEntry at hok
  have hbeq : (e.1.2 == 0) = false := beq_false_of_ne hdeg_ne
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hok
  rw [Bool.and_eq_true] at hok
  obtain ⟨h123, hconeN⟩ := hok
  rw [Bool.and_eq_true] at h123
  obtain ⟨h12, hconeP⟩ := h123
  rw [Bool.and_eq_true] at h12
  obtain ⟨hcs_ok, hu_encl⟩ := h12
  have hcs := inIv_cosSinDeg e.1.1 hdeg_pos hcs_ok
  set θ : ℝ := ((e.1.1 : ℝ) / (e.1.2 : ℝ)) * (Real.pi / 180)
  have hu_in : inVec2 (unitVec θ) e.2.1 := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hu_encl
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hu_encl
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact le_trans (by rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast h1) hcs.1.1
    · exact le_trans hcs.1.2 (by rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast h2)
    · exact le_trans (by rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast h3) hcs.2.1
    · exact le_trans hcs.2.2 (by rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast h4)
  have hverts_len : sVerts.length = sPlanes.length := by rw [← hsveq]; exact checkExactPolyVerts_length hsok
  have hverts := checkExactPolyVerts_sound hsok
  have hcone_sound : ∀ (uVec : Vec2Iv) (uReal : Plane) (hBound : Int) (k : Nat),
      inVec2 uReal uVec →
      (let M := sPlanes.length
       let kPrev := if k == 0 then M - 1 else k - 1
       let kNext := if k + 1 == M then 0 else k + 1
       match sPlanes[kPrev]?, sPlanes[k]?, sPlanes[kNext]?, sVerts[k]?, sVerts[kNext]? with
       | some p1, some p2, some p3, some vk, some vk1 =>
         let n1 : Vec2Iv := ((p1.1, p1.1), (p1.2.1, p1.2.1))
         let n2 : Vec2Iv := ((p2.1, p2.1), (p2.2.1, p2.2.1))
         let n3 : Vec2Iv := ((p3.1, p3.1), (p3.2.1, p3.2.1))
         if (v2Cross n1 uVec).1 ≥ 0 && (v2Cross uVec n2).1 ≥ 0 then
           decide ((v2Dot uVec vk).2 ≤ hBound)
         else
           decide ((v2Cross n1 uVec).1 ≥ 0 && (v2Cross uVec n3).1 ≥ 0 &&
                   (v2Dot uVec vk).2 ≤ hBound && (v2Dot uVec vk1).2 ≤ hBound)
       | _, _, _, _, _ => false) = true →
      ∀ z ∈ exactPolySet sPlanes, dot2 uReal z ≤ (hBound : ℝ) / (ONE : ℝ) := by
    intro uVec uReal hBound k huR hc z hz
    dsimp only at hc
    set M := sPlanes.length
    set kPrev := if k == 0 then M - 1 else k - 1
    set kNext := if k + 1 == M then 0 else k + 1
    change (match sPlanes[kPrev]?, sPlanes[k]?, sPlanes[kNext]?, sVerts[k]?, sVerts[kNext]? with
      | some p1, some p2, some p3, some vk, some vk1 =>
        let n1 : Vec2Iv := ((p1.1, p1.1), (p1.2.1, p1.2.1))
        let n2 : Vec2Iv := ((p2.1, p2.1), (p2.2.1, p2.2.1))
        let n3 : Vec2Iv := ((p3.1, p3.1), (p3.2.1, p3.2.1))
        if (v2Cross n1 uVec).1 ≥ 0 && (v2Cross uVec n2).1 ≥ 0 then
          decide ((v2Dot uVec vk).2 ≤ hBound)
        else
          decide ((v2Cross n1 uVec).1 ≥ 0 && (v2Cross uVec n3).1 ≥ 0 &&
                  (v2Dot uVec vk).2 ≤ hBound && (v2Dot uVec vk1).2 ≤ hBound)
      | _, _, _, _, _ => false) = true at hc
    cases h1 : sPlanes[kPrev]? with
    | none => simp [h1] at hc
    | some p1 =>
      cases h2 : sPlanes[k]? with
      | none => simp [h1, h2] at hc
      | some p2 =>
        cases h3 : sPlanes[kNext]? with
        | none => simp [h1, h2, h3] at hc
        | some p3 =>
          cases h4 : sVerts[k]? with
          | none => simp [h1, h2, h3, h4] at hc
          | some vk =>
            cases h5 : sVerts[kNext]? with
            | none => simp [h1, h2, h3, h4, h5] at hc
            | some vk1 =>
              simp only [h1, h2, h3, h4, h5] at hc
              have hk_lt : k < M := by
                by_contra hge; rw [List.getElem?_eq_none (by omega)] at h2; cases h2
              have hkn_lt : kNext < M := by
                by_contra hge; rw [List.getElem?_eq_none (by omega)] at h3; cases h3
              have hkp_lt : kPrev < M := by
                by_contra hge; rw [List.getElem?_eq_none (by omega)] at h1; cases h1
              have hp1_eq : p1 = sPlanes[kPrev]'hkp_lt := by
                rw [List.getElem?_eq_getElem hkp_lt] at h1; exact Option.some.inj h1.symm
              have hp2_eq : p2 = sPlanes[k]'hk_lt := by
                rw [List.getElem?_eq_getElem hk_lt] at h2; exact Option.some.inj h2.symm
              have hp3_eq : p3 = sPlanes[kNext]'hkn_lt := by
                rw [List.getElem?_eq_getElem hkn_lt] at h3; exact Option.some.inj h3.symm
              have hvk_eq : vk = sVerts[k]'(by omega) := by
                rw [List.getElem?_eq_getElem (by omega)] at h4; exact Option.some.inj h4.symm
              have hvk1_eq : vk1 = sVerts[kNext]'(by omega) := by
                rw [List.getElem?_eq_getElem (by omega)] at h5; exact Option.some.inj h5.symm
              have hkp_idx : kPrev = (if k = 0 then sPlanes.length - 1 else k - 1) := by
                dsimp only [kPrev, M]; by_cases h0 : k = 0 <;> simp [h0]
              have hv_k := hverts k hk_lt
              have hv_k1 := hverts kNext hkn_lt
              have hp1_prev : sPlanes[if k = 0 then sPlanes.length - 1 else k - 1]'(by split_ifs <;> omega) = p1 := by
                simpa [hkp_idx] using hp1_eq.symm
              have hkn_prev : (if kNext = 0 then sPlanes.length - 1 else kNext - 1) = k := by
                dsimp only [kNext, M]
                by_cases hl : k + 1 = sPlanes.length
                · simp [hl]; omega
                · simp [hl]
              have hp2_prev_kn : sPlanes[if kNext = 0 then sPlanes.length - 1 else kNext - 1]'(by split_ifs <;> omega) = p2 := by
                simpa [hkn_prev] using hp2_eq.symm
              have hdet12 : 0 < (exactVertNum p1 p2).2.2 := by
                have h := hv_k.1; rw [hp1_prev, ← hp2_eq] at h; exact h
              have hvk_in : inVec2 (exactVertReal p1 p2) vk := by
                have h := hv_k.2; rw [hp1_prev, ← hp2_eq] at h
                simpa [hsveq, ← hvk_eq] using h
              have hdet23 : 0 < (exactVertNum p2 p3).2.2 := by
                have h := hv_k1.1; rw [hp2_prev_kn, ← hp3_eq] at h; exact h
              have hvk1_in : inVec2 (exactVertReal p2 p3) vk1 := by
                have h := hv_k1.2; rw [hp2_prev_kn, ← hp3_eq] at h
                simpa [hsveq, ← hvk1_eq] using h
              have hz1 : z ∈ exactPlaneSet p1 := hz p1 (hp1_eq ▸ List.getElem_mem hkp_lt)
              have hz2 : z ∈ exactPlaneSet p2 := hz p2 (hp2_eq ▸ List.getElem_mem hk_lt)
              have hz3 : z ∈ exactPlaneSet p3 := hz p3 (hp3_eq ▸ List.getElem_mem hkn_lt)
              have hc12_in := inIv_v2Cross (planeVec_inVec2 p1) huR
              have hcu2_in := inIv_v2Cross huR (planeVec_inVec2 p2)
              have hcu3_in := inIv_v2Cross huR (planeVec_inVec2 p3)
              split_ifs at hc with h1cone
              · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1cone hc
                have hc1 : 0 ≤ cross2 (planeVec p1) uReal :=
                  le_trans (div_nonneg (by exact_mod_cast h1cone.1) hO.le) hc12_in.1
                have hc2 : 0 ≤ cross2 uReal (planeVec p2) :=
                  le_trans (div_nonneg (by exact_mod_cast h1cone.2) hO.le) hcu2_in.1
                have hdot_le := dot2_le_exactVertReal_of_cone hdet12 hc1 hc2 hz1 hz2
                have hvdot := (inIv_v2Dot huR hvk_in).2
                have hbR : ((v2Dot uVec vk).2 : ℝ) / (ONE : ℝ) ≤ (hBound : ℝ) / (ONE : ℝ) := by
                  rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast hc
                linarith only [hdot_le, hvdot, hbR]
              · simp only [decide_eq_true_eq, Bool.and_eq_true] at hc
                obtain ⟨⟨⟨hc1_i, hc3_i⟩, hbk⟩, hbk1⟩ := hc
                have hc1 : 0 ≤ cross2 (planeVec p1) uReal :=
                  le_trans (div_nonneg (by exact_mod_cast hc1_i) hO.le) hc12_in.1
                have hc3 : 0 ≤ cross2 uReal (planeVec p3) :=
                  le_trans (div_nonneg (by exact_mod_cast hc3_i) hO.le) hcu3_in.1
                rcases le_total 0 (cross2 uReal (planeVec p2)) with hle | hge
                · have hdot_le := dot2_le_exactVertReal_of_cone hdet12 hc1 hle hz1 hz2
                  have hvdot := (inIv_v2Dot huR hvk_in).2
                  have hbR : ((v2Dot uVec vk).2 : ℝ) / (ONE : ℝ) ≤ (hBound : ℝ) / (ONE : ℝ) := by
                    rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast hbk
                  linarith only [hdot_le, hvdot, hbR]
                · have hc2u : 0 ≤ cross2 (planeVec p2) uReal := by rw [cross2_swap]; linarith only [hge]
                  have hdot_le := dot2_le_exactVertReal_of_cone hdet23 hc2u hc3 hz2 hz3
                  have hvdot := (inIv_v2Dot huR hvk1_in).2
                  have hbR : ((v2Dot uVec vk1).2 : ℝ) / (ONE : ℝ) ≤ (hBound : ℝ) / (ONE : ℝ) := by
                    rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast hbk1
                  linarith only [hdot_le, hvdot, hbR]
  have hu_neg : inVec2 (-unitVec θ) (v2Neg e.2.1) :=
    ⟨inIv_neg hu_in.1, inIv_neg hu_in.2⟩
  exact ⟨hdeg_pos, hu_in, fun z hz =>
    ⟨hcone_sound e.2.1 (unitVec θ) e.2.2.1.1 e.2.2.2.1 hu_in hconeP z hz,
     hcone_sound (v2Neg e.2.1) (-unitVec θ) e.2.2.1.2 e.2.2.2.2 hu_neg hconeN z hz⟩⟩


lemma cross2_exactVertReal {p0 p1 p2 : ExactPlane}
    (hd1 : 0 < (exactVertNum p0 p1).2.2) (hd2 : 0 < (exactVertNum p1 p2).2.2) :
    let v1 := exactVertNum p0 p1
    let v2 := exactVertNum p1 p2
    cross2 (exactVertReal p0 p1) (exactVertReal p1 p2) =
      ((v1.1 * v2.2.1 - v1.2.1 * v2.1 : Int) : ℝ) / ((v1.2.2 * v2.2.2 : Int) : ℝ) := by
  have h1 : ((exactVertNum p0 p1).2.2 : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hd1)
  have h2 : ((exactVertNum p1 p2).2.2 : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hd2)
  unfold cross2 exactVertReal; dsimp only; push_cast; field_simp [h1, h2]

lemma span_of_three_pos_cross {a b c : Plane}
    (hab : 0 < cross2 a b) (hbc : 0 < cross2 b c) (hca : 0 < cross2 c a) (p : Plane) :
    (0 ≤ cross2 a p ∨ 0 ≤ cross2 b p ∨ 0 ≤ cross2 c p) ∧
    (cross2 a p ≤ 0 ∨ cross2 b p ≤ 0 ∨ cross2 c p ≤ 0) := by
  have hid : cross2 b c * cross2 a p + cross2 c a * cross2 b p + cross2 a b * cross2 c p = 0 := by
    unfold cross2; ring
  constructor
  · by_contra h; push Not at h
    have h1 : cross2 b c * cross2 a p < 0 := mul_neg_of_pos_of_neg hbc h.1
    have h2 : cross2 c a * cross2 b p < 0 := mul_neg_of_pos_of_neg hca h.2.1
    have h3 : cross2 a b * cross2 c p < 0 := mul_neg_of_pos_of_neg hab h.2.2
    linarith only [hid, h1, h2, h3]
  · by_contra h; push Not at h
    have h1 : 0 < cross2 b c * cross2 a p := mul_pos hbc h.1
    have h2 : 0 < cross2 c a * cross2 b p := mul_pos hca h.2.1
    have h3 : 0 < cross2 a b * cross2 c p := mul_pos hab h.2.2
    linarith only [hid, h1, h2, h3]

private lemma checkKPolyArea_buildVerts_length (prev : ExactPlane) (l : List ExactPlane)
    (acc : List (Int × Int × Int)) (hok : (checkKPolyArea.buildVerts prev l acc).2 = true) :
    (checkKPolyArea.buildVerts prev l acc).1.length = acc.length + l.length := by
  induction l generalizing prev acc with
  | nil => simp [checkKPolyArea.buildVerts]
  | cons hd tl ih =>
    unfold checkKPolyArea.buildVerts at hok ⊢
    dsimp only at hok ⊢
    by_cases h1 : hd.2.2 ≤ 0
    · simp [h1] at hok
    · simp only [h1, ↓reduceIte] at hok ⊢
      by_cases h2 : (exactVertNum prev hd).2.2 ≤ 0
      · simp [h2] at hok
      · simp only [h2, ↓reduceIte] at hok ⊢
        have hrec := ih hd _ hok
        simp at hrec ⊢; omega

theorem exactPoly_volume_lt {i0 i1 i2 : Nat} {planes : List ExactPlane}
    (hchk : checkKPolyArea i0 i1 i2 planes = true) :
    volume (exactPolySet planes) < ENNReal.ofReal (211023203 / 250000000) := by
  have hO := one_pos_R
  cases hpl : planes with
  | nil => simp [checkKPolyArea, hpl] at hchk
  | cons p0 rest =>
    rw [hpl] at hchk
    set m := (p0 :: rest).length with hm_def
    have hm_pos : 0 < m := by simp [hm_def]
    unfold checkKPolyArea at hchk
    dsimp only at hchk
    set lastP := (p0 :: rest).getLastD p0
    let planeAt : Fin m → ExactPlane := fun k => (p0 :: rest)[k.1]'k.2
    let prevIdx : Fin m → Fin m := fun k =>
      ⟨if k.1 = 0 then m - 1 else k.1 - 1, by
        have hk2 : k.1 < m := k.2
        split_ifs <;> omega⟩
    let nextIdx : Fin m → Fin m := fun k =>
      ⟨(k.1 + 1) % m, Nat.mod_lt _ hm_pos⟩
    have hbuild_spec : ∀ (prev : ExactPlane) (l : List ExactPlane) (acc : List (Int × Int × Int))
        (hr : (checkKPolyArea.buildVerts prev l acc).2 = true),
          (∀ i : Nat, (hi : i < acc.length) →
            (checkKPolyArea.buildVerts prev l acc).1[i]'(by rw [checkKPolyArea_buildVerts_length _ _ _ hr]; omega) =
              acc.reverse[i]'(by simp [hi])) ∧
          (∀ j : Nat, (hj : j < l.length) →
            let pPrev := if h0 : j = 0 then prev else l[j - 1]'(by omega)
            (checkKPolyArea.buildVerts prev l acc).1[acc.length + j]'(by rw [checkKPolyArea_buildVerts_length _ _ _ hr]; omega) =
              exactVertNum pPrev (l[j]'hj) ∧
            0 < (exactVertNum pPrev (l[j]'hj)).2.2 ∧
            0 < (l[j]'hj).2.2) := by
      intro prev l
      induction l generalizing prev with
      | nil =>
        intro acc hr
        exact ⟨fun i hi => by simp [checkKPolyArea.buildVerts], fun j hj => by simp at hj⟩
      | cons hd tl ih =>
        intro acc hr
        unfold checkKPolyArea.buildVerts at hr
        dsimp only at hr
        by_cases hd_le : hd.2.2 ≤ 0
        · simp [hd_le] at hr
        · simp only [hd_le, ↓reduceIte] at hr
          by_cases hdet_le : (exactVertNum prev hd).2.2 ≤ 0
          · simp [hdet_le] at hr
          · simp only [hdet_le, ↓reduceIte] at hr
            have hd_pos : 0 < hd.2.2 := by omega
            have hdet_pos : 0 < (exactVertNum prev hd).2.2 := by omega
            have hstep : checkKPolyArea.buildVerts prev (hd :: tl) acc =
                checkKPolyArea.buildVerts hd tl (exactVertNum prev hd :: acc) := by
              conv_lhs => unfold checkKPolyArea.buildVerts
              simp only [hd_le, hdet_le, ↓reduceIte]
            have hrec := ih hd (exactVertNum prev hd :: acc) hr
            constructor
            · intro i hi
              have h1 := hrec.1 i (by simp; omega)
              simp only [hstep, h1, List.reverse_cons, List.getElem_append_left, List.length_reverse, hi]
            · intro j hj
              cases j with
              | zero =>
                have h1 := hrec.1 acc.length (by simp)
                refine ⟨?_, hdet_pos, hd_pos⟩
                simp only [hstep, Nat.add_zero, h1, List.reverse_cons, List.getElem_append_right,
                  List.length_reverse, le_refl, Nat.sub_self, ↓reduceDIte, List.getElem_cons_zero]
              | succ j' =>
                have h2 := hrec.2 j' (by simp at hj; omega)
                have heq_idx : (exactVertNum prev hd :: acc).length + j' = acc.length + (j' + 1) := by simp; omega
                have hstep_get : (checkKPolyArea.buildVerts prev (hd :: tl) acc).1[acc.length + (j' + 1)]'(by rw [hstep, checkKPolyArea_buildVerts_length _ _ _ hr]; simp at hj ⊢; omega) =
                    (checkKPolyArea.buildVerts hd tl (exactVertNum prev hd :: acc)).1[(exactVertNum prev hd :: acc).length + j']'(by rw [checkKPolyArea_buildVerts_length _ _ _ hr]; simp at hj ⊢; omega) := by
                  simp only [hstep, heq_idx]
                cases j' with
                | zero =>
                  simp only [Nat.add_sub_cancel, ↓reduceDIte, List.getElem_cons_zero, List.getElem_cons_succ, hstep_get] at h2 ⊢
                  exact h2
                | succ j'' =>
                  simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceDIte, List.getElem_cons_succ, hstep_get] at h2 ⊢
                  exact h2
    set vr := checkKPolyArea.buildVerts lastP (p0 :: rest) []
    have hvr_ok : vr.2 = true := by
      by_contra h
      have hbf : vr.2 = false := Bool.eq_false_iff.mpr h
      change (if (!vr.2) = true then false else _) = true at hchk
      simp [hbf] at hchk
    have hvr_len : vr.1.length = m := by
      simpa [vr, hm_def] using checkKPolyArea_buildVerts_length lastP (p0 :: rest) [] hvr_ok
    have hvr_spec := (hbuild_spec lastP (p0 :: rest) [] hvr_ok).2
    have hlast_eq : lastP = (p0 :: rest)[m - 1]'(by omega) := getLastD_cons_eq p0 rest
    have hvr_at : ∀ k : Fin m,
        vr.1[k.1]'(by omega) = exactVertNum (planeAt (prevIdx k)) (planeAt k) ∧
        0 < (exactVertNum (planeAt (prevIdx k)) (planeAt k)).2.2 ∧
        0 < (planeAt k).2.2 := by
      intro k
      have hk := hvr_spec k.1 k.2
      simp only [List.length_nil, Nat.zero_add] at hk
      dsimp only [prevIdx, planeAt] at hk ⊢
      by_cases h0 : k.1 = 0
      · have hk0 : k = ⟨0, hm_pos⟩ := Fin.ext h0
        subst hk0
        simp only [↓reduceDIte, ↓reduceIte] at hk ⊢
        rw [← hlast_eq]
        exact hk
      · simp only [h0, ↓reduceDIte, ↓reduceIte] at hk ⊢
        exact hk
    set okSpan :=
      match vr.1[i0]?, vr.1[i1]?, vr.1[i2]? with
      | some a, some b, some c =>
        decide (a.1 * b.2.1 - a.2.1 * b.1 > 0 &&
                b.1 * c.2.1 - b.2.1 * c.1 > 0 &&
                c.1 * a.2.1 - c.2.1 * a.1 > 0)
      | _, _, _ => false
    have hchk_un : (if (!vr.2) = true then false
        else if (!okSpan) = true then false
        else match vr.1 with
          | [] => false
          | v0 :: _ =>
            (checkKPolyArea.sumEdges v0 vr.1 0).2 &&
            decide ((checkKPolyArea.sumEdges v0 vr.1 0).1 * 250000000 < 211023203 * 2 * ONE)) = true := hchk
    have hokSpan : okSpan = true := by
      by_contra h
      have hbf : okSpan = false := Bool.eq_false_iff.mpr h
      simp [hvr_ok, hbf] at hchk_un
    obtain ⟨v0, vrest, hv_eq⟩ : ∃ v0 vrest, vr.1 = v0 :: vrest := by
      cases h : vr.1 with
      | nil =>
        have : vr.1.length = 0 := by rw [h]; rfl
        omega
      | cons a l => exact ⟨a, l, rfl⟩
    have hv0_eq : v0 = vr.1[0]'(by omega) := by simp [hv_eq]
    have hsum_spec : ∀ (l : List (Int × Int × Int)) (acc : Int),
        (checkKPolyArea.sumEdges v0 l acc).2 = true →
          l ≠ [] →
          (∀ i : Nat, (hi : i < l.length) →
            let a := l[i]'hi
            let b := if h1 : i + 1 < l.length then l[i + 1]'h1 else v0
            0 < a.1 * b.2.1 - a.2.1 * b.1) ∧
          ((∀ i : Nat, (hi : i < l.length) → 0 < (l[i]'hi).2.2) →
            0 < v0.2.2 →
            (acc : ℝ) / (ONE : ℝ) +
              ∑ i ∈ Finset.range l.length,
                (if hi : i < l.length then
                  let a := l[i]'hi
                  let b := if h1 : i + 1 < l.length then l[i + 1]'h1 else v0
                  ((a.1 * b.2.1 - a.2.1 * b.1 : Int) : ℝ) / ((a.2.2 * b.2.2 : Int) : ℝ)
                else 0) ≤ ((checkKPolyArea.sumEdges v0 l acc).1 : ℝ) / (ONE : ℝ)) := by
      intro l
      induction l with
      | nil => intro acc _ hl; exact absurd rfl hl
      | cons a tl ih =>
        intro acc hr _
        cases tl with
        | nil =>
          unfold checkKPolyArea.sumEdges at hr ⊢
          dsimp only at hr ⊢
          by_cases hncr : a.1 * v0.2.1 - a.2.1 * v0.1 ≤ 0
          · simp [hncr] at hr
          · simp only [hncr, ↓reduceIte]
            have hncr_pos : 0 < a.1 * v0.2.1 - a.2.1 * v0.1 := by omega
            refine ⟨?_, ?_⟩
            · intro i hi
              have hi0 : i = 0 := by simp at hi; omega
              subst hi0; simpa using hncr_pos
            · intro hpos hv0p
              have hap : 0 < a.2.2 := hpos 0 (by simp)
              have hden_pos : 0 < (a.2.2 * v0.2.2).natAbs :=
                Int.natAbs_pos.mpr (ne_of_gt (Int.mul_pos hap hv0p))
              have hden_eq : ((a.2.2 * v0.2.2).natAbs : ℝ) = ((a.2.2 * v0.2.2 : Int) : ℝ) := by
                have : ((a.2.2 * v0.2.2).natAbs : Int) = a.2.2 * v0.2.2 :=
                  Int.natAbs_of_nonneg (Int.le_of_lt (Int.mul_pos hap hv0p))
                rw [← Int.cast_natCast, this]
              have hceil := le_divCeilNat ((a.1 * v0.2.1 - a.2.1 * v0.1) * ONE) hden_pos
              rw [hden_eq] at hceil
              have hterm : ((a.1 * v0.2.1 - a.2.1 * v0.1 : Int) : ℝ) / ((a.2.2 * v0.2.2 : Int) : ℝ) ≤
                  ((divCeilNat ((a.1 * v0.2.1 - a.2.1 * v0.1) * ONE) (a.2.2 * v0.2.2).natAbs : Int) : ℝ) / (ONE : ℝ) := by
                have hdp : (0 : ℝ) < ((a.2.2 * v0.2.2 : Int) : ℝ) := by exact_mod_cast Int.mul_pos hap hv0p
                rw [div_le_div_iff₀ hdp hO]
                push_cast at hceil ⊢; linarith only [hceil]
              have hn1 : ¬ (0 + 1 < 1) := by omega
              simp only [List.length_singleton, Finset.sum_range_one, zero_lt_one, ↓reduceDIte,
                hn1, List.getElem_cons_zero]
              rw [Int.cast_add, add_div]; linarith only [hterm]
        | cons b tl2 =>
          unfold checkKPolyArea.sumEdges at hr ⊢
          dsimp only at hr ⊢
          by_cases hncr : a.1 * b.2.1 - a.2.1 * b.1 ≤ 0
          · simp [hncr] at hr
          · simp only [hncr, ↓reduceIte] at hr ⊢
            have hncr_pos : 0 < a.1 * b.2.1 - a.2.1 * b.1 := by omega
            have hrec := ih (acc + divCeilNat ((a.1 * b.2.1 - a.2.1 * b.1) * ONE) (a.2.2 * b.2.2).natAbs) hr
              (List.cons_ne_nil b tl2)
            refine ⟨?_, ?_⟩
            · intro i hi
              cases i with
              | zero => simpa using hncr_pos
              | succ i' =>
                have h1 := hrec.1 i' (by simp at hi ⊢; omega)
                simpa using h1
            · intro hpos hv0p
              have hap : 0 < a.2.2 := hpos 0 (by simp)
              have hbp : 0 < b.2.2 := hpos 1 (by simp)
              have hrec_le := hrec.2 (fun i hi => hpos (i + 1) (by simp at hi ⊢; omega)) hv0p
              have hden_pos : 0 < (a.2.2 * b.2.2).natAbs :=
                Int.natAbs_pos.mpr (ne_of_gt (Int.mul_pos hap hbp))
              have hden_eq : ((a.2.2 * b.2.2).natAbs : ℝ) = ((a.2.2 * b.2.2 : Int) : ℝ) := by
                have : ((a.2.2 * b.2.2).natAbs : Int) = a.2.2 * b.2.2 :=
                  Int.natAbs_of_nonneg (Int.le_of_lt (Int.mul_pos hap hbp))
                rw [← Int.cast_natCast, this]
              have hceil := le_divCeilNat ((a.1 * b.2.1 - a.2.1 * b.1) * ONE) hden_pos
              rw [hden_eq] at hceil
              have hterm : ((a.1 * b.2.1 - a.2.1 * b.1 : Int) : ℝ) / ((a.2.2 * b.2.2 : Int) : ℝ) ≤
                  ((divCeilNat ((a.1 * b.2.1 - a.2.1 * b.1) * ONE) (a.2.2 * b.2.2).natAbs : Int) : ℝ) / (ONE : ℝ) := by
                have hdp : (0 : ℝ) < ((a.2.2 * b.2.2 : Int) : ℝ) := by exact_mod_cast Int.mul_pos hap hbp
                rw [div_le_div_iff₀ hdp hO]
                push_cast at hceil ⊢; linarith only [hceil]
              have hlen : Finset.range (a :: b :: tl2).length = Finset.range ((b :: tl2).length + 1) := rfl
              rw [hlen, Finset.sum_range_succ']
              have hhead : (if hi : 0 < (a :: b :: tl2).length then
                  let a' := (a :: b :: tl2)[0]'hi
                  let b' := if h1 : 0 + 1 < (a :: b :: tl2).length then (a :: b :: tl2)[0 + 1]'h1 else v0
                  ((a'.1 * b'.2.1 - a'.2.1 * b'.1 : Int) : ℝ) / ((a'.2.2 * b'.2.2 : Int) : ℝ) else 0) =
                  ((a.1 * b.2.1 - a.2.1 * b.1 : Int) : ℝ) / ((a.2.2 * b.2.2 : Int) : ℝ) := by simp
              have htail : ∑ x ∈ Finset.range (b :: tl2).length,
                  (if hi : x + 1 < (a :: b :: tl2).length then
                    let a' := (a :: b :: tl2)[x + 1]'hi
                    let b' := if h1 : x + 1 + 1 < (a :: b :: tl2).length then (a :: b :: tl2)[x + 1 + 1]'h1 else v0
                    ((a'.1 * b'.2.1 - a'.2.1 * b'.1 : Int) : ℝ) / ((a'.2.2 * b'.2.2 : Int) : ℝ) else 0) =
                  ∑ x ∈ Finset.range (b :: tl2).length,
                  (if hi : x < (b :: tl2).length then
                    let a' := (b :: tl2)[x]'hi
                    let b' := if h1 : x + 1 < (b :: tl2).length then (b :: tl2)[x + 1]'h1 else v0
                    ((a'.1 * b'.2.1 - a'.2.1 * b'.1 : Int) : ℝ) / ((a'.2.2 * b'.2.2 : Int) : ℝ) else 0) := by
                refine Finset.sum_congr rfl fun x hx => ?_
                have hxlt : x < (b :: tl2).length := Finset.mem_range.mp hx
                have hx1 : x + 1 < (a :: b :: tl2).length := by simp only [List.length_cons] at hxlt ⊢; omega
                simp only [hxlt, hx1, ↓reduceDIte, List.getElem_cons_succ]
                by_cases h2 : x + 1 < (b :: tl2).length
                · have h2' : x + 1 + 1 < (a :: b :: tl2).length := by simp only [List.length_cons] at h2 ⊢; omega
                  simp only [h2, h2', ↓reduceDIte]
                · have h2' : ¬ (x + 1 + 1 < (a :: b :: tl2).length) := by simp only [List.length_cons] at h2 ⊢; omega
                  simp only [h2, h2', ↓reduceDIte]
              rw [hhead, htail]
              rw [Int.cast_add, add_div] at hrec_le
              linarith only [hterm, hrec_le]
    set sr := checkKPolyArea.sumEdges v0 vr.1 0
    have hsr_both : sr.2 = true ∧ sr.1 * 250000000 < 211023203 * 2 * ONE := by
      simp only [hvr_ok, hokSpan, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk_un
      rw [hv_eq] at hchk_un
      simpa [sr, hv_eq, Bool.and_eq_true, decide_eq_true_eq] using hchk_un
    have hsr_spec := hsum_spec vr.1 0 hsr_both.1 (by rw [hv_eq]; exact List.cons_ne_nil _ _)
    have hpos_all : ∀ i : Nat, (hi : i < vr.1.length) → 0 < (vr.1[i]'hi).2.2 := by
      intro i hi
      have := hvr_at ⟨i, by omega⟩
      rw [this.1]; exact this.2.1
    have hv0_pos : 0 < v0.2.2 := by rw [hv0_eq]; exact hpos_all 0 (by omega)
    have hsum_le := hsr_spec.2 hpos_all hv0_pos
    let v : Fin m → Plane := fun k => exactVertReal (planeAt (prevIdx k)) (planeAt k)
    let n : Fin m → Plane := fun k => planeVec (planeAt k)
    let d : Fin m → ℝ := fun k => planeOff (planeAt k)
    have hK_all : ∀ p ∈ exactPolySet (p0 :: rest), ∀ k : Fin m, dot2 (n k) p ≤ d k := fun p hp k =>
      hp (planeAt k) (List.getElem_mem k.2)
    have hd_pos : ∀ k : Fin m, 0 < d k := fun k =>
      div_pos (by exact_mod_cast (hvr_at k).2.2) hO
    have hprev_next : ∀ k : Fin m, prevIdx (nextIdx k) = k := by
      intro k; ext; dsimp only [prevIdx, nextIdx]
      by_cases hlast : k.1 + 1 = m
      · have hm0 : (k.1 + 1) % m = 0 := by rw [hlast, Nat.mod_self]
        simp [hm0]; omega
      · have hlt : k.1 + 1 < m := by omega
        have hmod : (k.1 + 1) % m = k.1 + 1 := Nat.mod_eq_of_lt hlt
        simp [hmod]
    have hcross_pos : ∀ k : Fin m, 0 < cross2 (v k) (v (nextIdx k)) := by
      intro k
      have hk := hvr_at k
      have hkn := hvr_at (nextIdx k)
      have hkn_det : 0 < (exactVertNum (planeAt k) (planeAt (nextIdx k))).2.2 := by
        have := hkn.2.1; rwa [hprev_next k] at this
      have hcr_eq : cross2 (v k) (v (nextIdx k)) =
          (((vr.1[k.1]'(by omega)).1 * (vr.1[(nextIdx k).1]'(by omega)).2.1 -
            (vr.1[k.1]'(by omega)).2.1 * (vr.1[(nextIdx k).1]'(by omega)).1 : Int) : ℝ) /
          (((vr.1[k.1]'(by omega)).2.2 * (vr.1[(nextIdx k).1]'(by omega)).2.2 : Int) : ℝ) := by
        dsimp only [v]
        rw [hk.1, hkn.1, hprev_next k]
        exact cross2_exactVertReal hk.2.1 hkn_det
      rw [hcr_eq]
      have hnum_pos : 0 < (vr.1[k.1]'(by omega)).1 * (vr.1[(nextIdx k).1]'(by omega)).2.1 -
          (vr.1[k.1]'(by omega)).2.1 * (vr.1[(nextIdx k).1]'(by omega)).1 := by
        have h1 := hsr_spec.1 k.1 (by omega)
        dsimp only at h1
        by_cases hlast : k.1 + 1 < vr.1.length
        · have hmod : (nextIdx k).1 = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
          simpa [hlast, hmod] using h1
        · have hmod : (nextIdx k).1 = 0 := by
            have : k.1 + 1 = m := by omega
            simp [nextIdx, this]
          simpa [hlast, hmod, hv0_eq] using h1
      exact div_pos (by exact_mod_cast hnum_pos)
        (by exact_mod_cast Int.mul_pos (hpos_all k.1 (by omega)) (hpos_all (nextIdx k).1 (by omega)))
    have hspan : ∀ p : Plane,
        (∃ i : Fin m, 0 ≤ cross2 (v i) p) ∧ (∃ j : Fin m, cross2 (v j) p ≤ 0) := by
      cases hs0 : vr.1[i0]? with
      | none => simp [okSpan, hs0] at hokSpan
      | some a =>
        cases hs1 : vr.1[i1]? with
        | none => simp [okSpan, hs0, hs1] at hokSpan
        | some b =>
          cases hs2 : vr.1[i2]? with
          | none => simp [okSpan, hs0, hs1, hs2] at hokSpan
          | some c =>
            simp only [okSpan, hs0, hs1, hs2, decide_eq_true_eq, Bool.and_eq_true] at hokSpan
            have hi0 : i0 < m := by
              by_contra h; rw [List.getElem?_eq_none (by omega)] at hs0; cases hs0
            have hi1 : i1 < m := by
              by_contra h; rw [List.getElem?_eq_none (by omega)] at hs1; cases hs1
            have hi2 : i2 < m := by
              by_contra h; rw [List.getElem?_eq_none (by omega)] at hs2; cases hs2
            set k0 : Fin m := ⟨i0, hi0⟩
            set k1 : Fin m := ⟨i1, hi1⟩
            set k2 : Fin m := ⟨i2, hi2⟩
            have ha_eq : a = exactVertNum (planeAt (prevIdx k0)) (planeAt k0) := by
              rw [List.getElem?_eq_getElem (by omega)] at hs0
              exact (Option.some.inj hs0).symm.trans (hvr_at k0).1
            have hb_eq : b = exactVertNum (planeAt (prevIdx k1)) (planeAt k1) := by
              rw [List.getElem?_eq_getElem (by omega)] at hs1
              exact (Option.some.inj hs1).symm.trans (hvr_at k1).1
            have hc_eq : c = exactVertNum (planeAt (prevIdx k2)) (planeAt k2) := by
              rw [List.getElem?_eq_getElem (by omega)] at hs2
              exact (Option.some.inj hs2).symm.trans (hvr_at k2).1
            have hcr_pair : ∀ (x y : Fin m) (u w : Int × Int × Int),
                u = exactVertNum (planeAt (prevIdx x)) (planeAt x) →
                w = exactVertNum (planeAt (prevIdx y)) (planeAt y) →
                u.1 * w.2.1 - u.2.1 * w.1 > 0 → 0 < cross2 (v x) (v y) := by
              intro x y u w hu hw hpos
              have hx := (hvr_at x).2.1
              have hy := (hvr_at y).2.1
              have h1 : (u.2.2 : ℝ) ≠ 0 := by rw [hu]; exact_mod_cast (ne_of_gt hx)
              have h2 : (w.2.2 : ℝ) ≠ 0 := by rw [hw]; exact_mod_cast (ne_of_gt hy)
              have heq : cross2 (v x) (v y) = ((u.1 * w.2.1 - u.2.1 * w.1 : Int) : ℝ) / ((u.2.2 * w.2.2 : Int) : ℝ) := by
                dsimp only [v]; unfold cross2 exactVertReal; rw [← hu, ← hw]; dsimp only; push_cast; field_simp [h1, h2]
              rw [heq]
              exact div_pos (by exact_mod_cast hpos)
                (by rw [hu, hw]; exact_mod_cast Int.mul_pos hx hy)
            have hab := hcr_pair k0 k1 a b ha_eq hb_eq hokSpan.1.1
            have hbc := hcr_pair k1 k2 b c hb_eq hc_eq hokSpan.1.2
            have hca := hcr_pair k2 k0 c a hc_eq ha_eq hokSpan.2
            intro p
            obtain ⟨hpos, hneg⟩ := span_of_three_pos_cross hab hbc hca p
            constructor
            · rcases hpos with h | h | h
              · exact ⟨k0, h⟩
              · exact ⟨k1, h⟩
              · exact ⟨k2, h⟩
            · rcases hneg with h | h | h
              · exact ⟨k0, h⟩
              · exact ⟨k1, h⟩
              · exact ⟨k2, h⟩
    have hvol_le := volume_convexPolygon_le hm_pos v n d (exactPolySet (p0 :: rest))
      hK_all hd_pos hcross_pos
      (fun k => exactVertReal_dot_right (ne_of_gt (hvr_at k).2.1))
      (fun k => by
        change dot2 (planeVec (planeAt k)) (exactVertReal (planeAt (prevIdx (nextIdx k))) (planeAt (nextIdx k))) = planeOff (planeAt k)
        have h := exactVertReal_dot_left (ne_of_gt (hvr_at (nextIdx k)).2.1)
        rw [hprev_next k] at h ⊢; exact h)
      hspan
    have hsum_eq : ∑ k : Fin m, cross2 (v k) (v (nextIdx k)) =
        ∑ i ∈ Finset.range vr.1.length,
          (if hi : i < vr.1.length then
            let a := vr.1[i]'hi
            let b := if h1 : i + 1 < vr.1.length then vr.1[i + 1]'h1 else v0
            ((a.1 * b.2.1 - a.2.1 * b.1 : Int) : ℝ) / ((a.2.2 * b.2.2 : Int) : ℝ)
          else 0) := by
      have hfin_eq : ∑ k : Fin m, cross2 (v k) (v (nextIdx k)) =
          ∑ i ∈ Finset.range m,
            (if hi : i < m then
              let k : Fin m := ⟨i, hi⟩
              cross2 (v k) (v (nextIdx k))
            else 0) := by
        rw [← Fin.sum_univ_eq_sum_range (fun i =>
          if hi : i < m then let k : Fin m := ⟨i, hi⟩; cross2 (v k) (v (nextIdx k)) else 0) m]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [k.2, ↓reduceDIte, Fin.eta]
      rw [hfin_eq]
      have hrg : Finset.range m = Finset.range vr.1.length := by rw [hvr_len]
      rw [hrg]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hivr : i < vr.1.length := Finset.mem_range.mp hi
      have him : i < m := by omega
      simp only [him, hivr, ↓reduceDIte]
      set k : Fin m := ⟨i, him⟩
      have hk := hvr_at k
      have hkn := hvr_at (nextIdx k)
      have hkn_det : 0 < (exactVertNum (planeAt k) (planeAt (nextIdx k))).2.2 := by
        have := hkn.2.1; rwa [hprev_next k] at this
      have hcr : cross2 (v k) (v (nextIdx k)) =
          (((vr.1[k.1]'(by omega)).1 * (vr.1[(nextIdx k).1]'(by omega)).2.1 -
            (vr.1[k.1]'(by omega)).2.1 * (vr.1[(nextIdx k).1]'(by omega)).1 : Int) : ℝ) /
          (((vr.1[k.1]'(by omega)).2.2 * (vr.1[(nextIdx k).1]'(by omega)).2.2 : Int) : ℝ) := by
        dsimp only [v]; rw [hk.1, hkn.1, hprev_next k]
        exact cross2_exactVertReal hk.2.1 hkn_det
      rw [hcr]
      by_cases hlast : i + 1 < vr.1.length
      · have hmod : (nextIdx k).1 = i + 1 := by
          dsimp only [nextIdx, k]; exact Nat.mod_eq_of_lt (by have := hvr_len; omega)
        simp [k, hlast, hmod]
      · have hmod : (nextIdx k).1 = 0 := by
          have : i + 1 = m := by have := hvr_len; omega
          simp [nextIdx, k, this]
        simp [k, hlast, hmod, hv0_eq]
    have hsum_div : (∑ k : Fin m, cross2 (v k) (v (nextIdx k)) / 2) =
        (∑ k : Fin m, cross2 (v k) (v (nextIdx k))) / 2 := by
      rw [Finset.sum_div]
    have harea_lt : (∑ k : Fin m, cross2 (v k) (v (nextIdx k))) / 2 < 211023203 / 250000000 := by
      have hsum_bound : ∑ k : Fin m, cross2 (v k) (v (nextIdx k)) ≤ (sr.1 : ℝ) / (ONE : ℝ) := by
        rw [hsum_eq]; simpa using hsum_le
      have hsr_lt : (sr.1 : ℝ) / (2 * (ONE : ℝ)) < 211023203 / 250000000 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        have hltR : (sr.1 : ℝ) * 250000000 < 211023203 * 2 * (ONE : ℝ) := by exact_mod_cast hsr_both.2
        linarith only [hltR]
      have hdiv2 : (sr.1 : ℝ) / (ONE : ℝ) / 2 = (sr.1 : ℝ) / (2 * (ONE : ℝ)) := by ring
      linarith only [hsum_bound, hsr_lt, hdiv2]
    calc volume (exactPolySet (p0 :: rest))
        ≤ ENNReal.ofReal (∑ k : Fin m, cross2 (v k) (v (nextIdx k)) / 2) := hvol_le
      _ = ENNReal.ofReal ((∑ k : Fin m, cross2 (v k) (v (nextIdx k))) / 2) := by rw [hsum_div]
      _ < ENNReal.ofReal (211023203 / 250000000) :=
          (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr harea_lt


lemma extractSorted_mem {α : Type} {table : List α} {idxs : List Nat}
    (hok : (extractSorted table idxs).2 = true) :
    ∀ x ∈ (extractSorted table idxs).1, x ∈ table := by
  have hgo : ∀ (cur : Nat) (tab : List α) (ids : List Nat) (acc : List α),
      (extractSorted.go cur tab ids acc).2 = true →
      ∀ x ∈ (extractSorted.go cur tab ids acc).1, x ∈ acc ∨ x ∈ tab := by
    intro cur tab
    induction tab generalizing cur with
    | nil =>
      intro ids acc hr x hx
      cases ids with
      | nil =>
        simp only [extractSorted.go] at hx
        exact Or.inl (List.mem_reverse.mp hx)
      | cons i irest =>
        unfold extractSorted.go at hr
        dsimp only at hr
        by_cases hlt : i < cur
        · simp [hlt] at hr
        · simp [hlt] at hr
    | cons hd tl ih =>
      intro ids acc hr x hx
      cases ids with
      | nil =>
        simp only [extractSorted.go] at hx
        exact Or.inl (List.mem_reverse.mp hx)
      | cons i irest =>
        unfold extractSorted.go at hr hx
        dsimp only at hr hx
        by_cases hlt : i < cur
        · simp [hlt] at hr
        · simp only [hlt, ↓reduceIte] at hr hx
          by_cases heq : cur = i
          · subst heq
            simp only [beq_self_eq_true, ↓reduceIte] at hr hx
            rcases ih (cur + 1) irest (hd :: acc) hr x hx with hacc | htl
            · rcases List.mem_cons.mp hacc with rfl | hacc'
              · exact Or.inr List.mem_cons_self
              · exact Or.inl hacc'
            · exact Or.inr (List.mem_cons_of_mem hd htl)
          · have hbf : (cur == i) = false := beq_false_of_ne heq
            simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hr hx
            rcases ih (cur + 1) (i :: irest) acc hr x hx with hacc | htl
            · exact Or.inl hacc
            · exact Or.inr (List.mem_cons_of_mem hd htl)
  intro x hx
  rcases hgo 0 table idxs [] hok x hx with hnil | htab
  · cases hnil
  · exact htab

lemma expandSparseNat_length {len : Nat} {sparse : List (Nat × Nat)}
    (hok : (expandSparseNat len sparse).2 = true) :
    (expandSparseNat len sparse).1.length = len := by
  have hgo : ∀ (rem cur : Nat) (sp : List (Nat × Nat)) (acc : List Nat),
      (expandSparseNat.go cur rem sp acc).2 = true →
      (expandSparseNat.go cur rem sp acc).1.length = acc.length + rem := by
    intro rem
    induction rem with
    | zero =>
      intro cur sp acc hr
      cases sp with
      | nil => simp [expandSparseNat.go]
      | cons hd tl => simp [expandSparseNat.go] at hr
    | succ r ih =>
      intro cur sp acc hr
      cases sp with
      | nil =>
        unfold expandSparseNat.go at hr ⊢
        dsimp only at hr ⊢
        have h := ih (cur + 1) [] (0 :: acc) hr
        simp at h ⊢; omega
      | cons hd tl =>
        rcases hd with ⟨idx, v⟩
        unfold expandSparseNat.go at hr ⊢
        dsimp only at hr ⊢
        by_cases h1 : idx < cur
        · simp [h1] at hr
        · simp only [h1, ↓reduceIte] at hr ⊢
          by_cases h2 : idx = cur
          · simp only [h2, beq_self_eq_true, ↓reduceIte] at hr ⊢
            have h := ih (cur + 1) tl (v :: acc) hr
            simp at h ⊢; omega
          · have hbf : (idx == cur) = false := beq_false_of_ne h2
            simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hr ⊢
            have h := ih (cur + 1) ((idx, v) :: tl) (0 :: acc) hr
            simp at h ⊢; omega
  unfold expandSparseNat at hok ⊢
  simpa using hgo len 0 sparse [] hok

private lemma buildDenseC_go_length (M : Nat) (terms : List (Nat × Iv)) (j : Nat) (accP accN : List Iv) :
    (buildDenseC.go M terms j accP accN).1.length = j + accP.length ∧
    (buildDenseC.go M terms j accP accN).2.length = j + accN.length := by
  induction j generalizing accP accN with
  | zero => simp [buildDenseC.go]
  | succ j' ih =>
    unfold buildDenseC.go
    have h := ih (buildDenseC.evalAt j' terms :: accP) (buildDenseC.evalAt (j' + M) terms :: accN)
    simp at h ⊢; omega

lemma buildDenseC_length (M : Nat) (terms : List (Nat × Iv)) :
    (buildDenseC M terms).1.length = M ∧ (buildDenseC M terms).2.length = M := by
  unfold buildDenseC
  simpa using buildDenseC_go_length M terms M [] []

lemma buildDenseC_sound (M : Nat) (terms : List (Nat × Iv)) (vals : List (Nat × ℝ))
    (hlen : terms.length = vals.length)
    (hmatch : ∀ i : Nat, (hi : i < terms.length) →
      (terms[i]'hi).1 = (vals[i]'(by omega)).1 ∧ inIv (vals[i]'(by omega)).2 (terms[i]'hi).2) :
    (∀ k : Nat, (hk : k < M) →
      inIv (∑ i ∈ Finset.range vals.length,
        if hi : i < vals.length then (if (vals[i]'hi).1 = k then (vals[i]'hi).2 else 0) else 0)
        ((buildDenseC M terms).1[k]'(by rw [(buildDenseC_length M terms).1]; exact hk))) ∧
    (∀ k : Nat, (hk : k < M) →
      inIv (∑ i ∈ Finset.range vals.length,
        if hi : i < vals.length then (if (vals[i]'hi).1 = k + M then (vals[i]'hi).2 else 0) else 0)
        ((buildDenseC M terms).2[k]'(by rw [(buildDenseC_length M terms).2]; exact hk))) := by
  have heval : ∀ (k : Nat) (ts : List (Nat × Iv)) (vs : List (Nat × ℝ))
      (hl : ts.length = vs.length),
      (∀ i : Nat, (hi : i < ts.length) →
        (ts[i]'hi).1 = (vs[i]'(by omega)).1 ∧ inIv (vs[i]'(by omega)).2 (ts[i]'hi).2) →
      inIv (∑ i ∈ Finset.range vs.length,
        if hi : i < vs.length then (if (vs[i]'hi).1 = k then (vs[i]'hi).2 else 0) else 0)
        (buildDenseC.evalAt k ts) := by
    intro k ts
    induction ts with
    | nil =>
      intro vs hlen' _
      cases vs with
      | nil => simpa [buildDenseC.evalAt] using inIv_zero
      | cons _ _ => simp at hlen'
    | cons t0 tr ih =>
      intro vs hlen' hm'
      cases vs with
      | nil => simp at hlen'
      | cons v0 vr =>
        have hlen_r : tr.length = vr.length := by simp at hlen'; omega
        have hm0 := hm' 0 (by simp)
        have hmr : ∀ i : Nat, (hi : i < tr.length) →
            (tr[i]'hi).1 = (vr[i]'(by omega)).1 ∧ inIv (vr[i]'(by omega)).2 (tr[i]'hi).2 :=
          fun i hi => hm' (i + 1) (by simp; omega)
        have htail := ih vr hlen_r hmr
        have hsum_split :
            (∑ i ∈ Finset.range (v0 :: vr).length,
              if hi : i < (v0 :: vr).length then (if ((v0 :: vr)[i]'hi).1 = k then ((v0 :: vr)[i]'hi).2 else 0) else 0) =
            (if v0.1 = k then v0.2 else 0) +
            (∑ i ∈ Finset.range vr.length,
              if hi : i < vr.length then (if (vr[i]'hi).1 = k then (vr[i]'hi).2 else 0) else 0) := by
          have hrg : Finset.range (v0 :: vr).length = Finset.range (vr.length + 1) := rfl
          rw [hrg, Finset.sum_range_succ', add_comm]
          have h0 : (if hi : 0 < (v0 :: vr).length then (if ((v0 :: vr)[0]'hi).1 = k then ((v0 :: vr)[0]'hi).2 else 0) else 0) =
              (if v0.1 = k then v0.2 else 0) := by simp
          have ht : ∑ x ∈ Finset.range vr.length,
              (if hi : x + 1 < (v0 :: vr).length then (if ((v0 :: vr)[x + 1]'hi).1 = k then ((v0 :: vr)[x + 1]'hi).2 else 0) else 0) =
              ∑ x ∈ Finset.range vr.length,
              (if hi : x < vr.length then (if (vr[x]'hi).1 = k then (vr[x]'hi).2 else 0) else 0) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hxlt : x < vr.length := Finset.mem_range.mp hx
            simp [hxlt]
          rw [h0, ht]
        rw [hsum_split]
        unfold buildDenseC.evalAt
        dsimp only at hm0 ⊢
        by_cases hk_eq : t0.1 = k
        · have hv_eq : v0.1 = k := hm0.1.symm.trans hk_eq
          simp only [hk_eq, hv_eq, beq_self_eq_true, ↓reduceIte]
          exact inIv_add hm0.2 htail
        · have hv_ne : v0.1 ≠ k := fun h => hk_eq (hm0.1.trans h)
          have hbf : (t0.1 == k) = false := beq_false_of_ne hk_eq
          simp only [hbf, hv_ne, Bool.false_eq_true, ↓reduceIte, zero_add]
          exact htail
  have hgo : ∀ (j : Nat) (accP accN : List Iv),
      (∀ k : Nat, (hk : k < j) →
        (buildDenseC.go M terms j accP accN).1[k]'(by rw [(buildDenseC_go_length M terms j accP accN).1]; omega) =
          buildDenseC.evalAt k terms ∧
        (buildDenseC.go M terms j accP accN).2[k]'(by rw [(buildDenseC_go_length M terms j accP accN).2]; omega) =
          buildDenseC.evalAt (k + M) terms) ∧
      (∀ k : Nat, (hk : k < accP.length) →
        (buildDenseC.go M terms j accP accN).1[j + k]'(by rw [(buildDenseC_go_length M terms j accP accN).1]; omega) =
          accP[k]'hk) ∧
      (∀ k : Nat, (hk : k < accN.length) →
        (buildDenseC.go M terms j accP accN).2[j + k]'(by rw [(buildDenseC_go_length M terms j accP accN).2]; omega) =
          accN[k]'hk) := by
    intro j
    induction j with
    | zero =>
      intro accP accN
      exact ⟨fun k hk => by omega, fun k hk => by simp [buildDenseC.go], fun k hk => by simp [buildDenseC.go]⟩
    | succ j' ih =>
      intro accP accN
      have hrec := ih (buildDenseC.evalAt j' terms :: accP) (buildDenseC.evalAt (j' + M) terms :: accN)
      unfold buildDenseC.go
      refine ⟨?_, ?_, ?_⟩
      · intro k hk
        by_cases hlt : k < j'
        · exact hrec.1 k hlt
        · have hkj : k = j' := by omega
          subst hkj
          have h1 := hrec.2.1 0 (by simp)
          have h2 := hrec.2.2 0 (by simp)
          simp only [Nat.add_zero, List.getElem_cons_zero] at h1 h2
          exact ⟨h1, h2⟩
      · intro k hk
        have h1 := hrec.2.1 (k + 1) (by simp; omega)
        have hidx : j' + (k + 1) = j' + 1 + k := by omega
        simpa [hidx] using h1
      · intro k hk
        have h1 := hrec.2.2 (k + 1) (by simp; omega)
        have hidx : j' + (k + 1) = j' + 1 + k := by omega
        simpa [hidx] using h1
  have hM := (hgo M [] []).1
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · have h1 := (hM k hk).1
    change inIv _ ((buildDenseC.go M terms M [] []).1[k]'(by rw [(buildDenseC_go_length M terms M [] []).1]; simp [hk]))
    rw [h1]; exact heval k terms vals hlen hmatch
  · have h2 := (hM k hk).2
    change inIv _ ((buildDenseC.go M terms M [] []).2[k]'(by rw [(buildDenseC_go_length M terms M [] []).2]; simp [hk]))
    rw [h2]; exact heval (k + M) terms vals hlen hmatch

lemma IsOrbiform.cross2_sublinear {O : Set Plane} (hO : IsOrbiform O)
    (uPrev uCurr uNext : Plane)
    (hcm : 0 < cross2 uCurr uNext) (hcp : 0 < cross2 uPrev uCurr) (hc0 : 0 < cross2 uPrev uNext) :
    cross2 uPrev uNext * supportFn O uCurr -
      cross2 uCurr uNext * supportFn O uPrev -
      cross2 uPrev uCurr * supportFn O uNext ≤ 0 := by
  have hvec : cross2 uPrev uNext • uCurr =
      cross2 uCurr uNext • uPrev + cross2 uPrev uCurr • uNext := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, cross2_apply]; ring
    · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, cross2_apply]; ring
  have hle : supportFn O (cross2 uPrev uNext • uCurr) ≤
      supportFn O (cross2 uCurr uNext • uPrev) + supportFn O (cross2 uPrev uCurr • uNext) := by
    rw [hvec]; exact hO.supportFn_add_le _ _
  rw [hO.supportFn_smul hc0.le, hO.supportFn_smul hcm.le, hO.supportFn_smul hcp.le] at hle
  linarith only [hle]

private lemma buildTriCoeffs_go_length (u0 uPrev : Vec2Iv) (rest : List Vec2Iv) (acm acp ac0 : List Iv)
    (hr : (buildTriCoeffs.go u0 uPrev rest acm acp ac0).2 = true) :
    (buildTriCoeffs.go u0 uPrev rest acm acp ac0).1.1.length = acm.length + rest.length ∧
    (buildTriCoeffs.go u0 uPrev rest acm acp ac0).1.2.1.length = acp.length + rest.length ∧
    (buildTriCoeffs.go u0 uPrev rest acm acp ac0).1.2.2.length = ac0.length + rest.length := by
  induction rest generalizing uPrev acm acp ac0 with
  | nil => simp [buildTriCoeffs.go]
  | cons hd tl ih =>
    unfold buildTriCoeffs.go at hr ⊢
    dsimp only at hr ⊢
    set uNext := match tl with | h :: _ => h | [] => v2Neg u0
    set bad : Bool := ((v2Cross hd uNext).1 ≤ 0 || (v2Cross uPrev hd).1 ≤ 0 || (v2Cross uPrev uNext).1 ≤ 0)
    change (if bad = true then (([], [], []), false) else buildTriCoeffs.go u0 hd tl (v2Cross hd uNext :: acm) (v2Cross uPrev hd :: acp) (v2Cross uPrev uNext :: ac0)).2 = true at hr
    change (if bad = true then (([], [], []), false) else buildTriCoeffs.go u0 hd tl (v2Cross hd uNext :: acm) (v2Cross uPrev hd :: acp) (v2Cross uPrev uNext :: ac0)).1.1.length = _ ∧
           (if bad = true then (([], [], []), false) else buildTriCoeffs.go u0 hd tl (v2Cross hd uNext :: acm) (v2Cross uPrev hd :: acp) (v2Cross uPrev uNext :: ac0)).1.2.1.length = _ ∧
           (if bad = true then (([], [], []), false) else buildTriCoeffs.go u0 hd tl (v2Cross hd uNext :: acm) (v2Cross uPrev hd :: acp) (v2Cross uPrev uNext :: ac0)).1.2.2.length = _
    by_cases hbad : bad = true
    · simp only [hbad, ↓reduceIte] at hr; cases hr
    · have hbf : bad = false := Bool.eq_false_iff.mpr hbad
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hr ⊢
      have hrec := ih hd _ _ _ hr
      simp at hrec ⊢; omega

lemma buildTriCoeffs_length {uHalf : List Vec2Iv} (hok : (buildTriCoeffs uHalf).2 = true) :
    2 ≤ uHalf.length ∧
    (buildTriCoeffs uHalf).1.1.length = uHalf.length ∧
    (buildTriCoeffs uHalf).1.2.1.length = uHalf.length ∧
    (buildTriCoeffs uHalf).1.2.2.length = uHalf.length := by
  cases uHalf with
  | nil => simp [buildTriCoeffs] at hok
  | cons u0 r1 =>
    cases r1 with
    | nil => simp [buildTriCoeffs] at hok
    | cons u1 r2 =>
      unfold buildTriCoeffs at hok ⊢
      have h := buildTriCoeffs_go_length u0 _ (u0 :: u1 :: r2) [] [] [] hok
      refine ⟨by simp, by simpa using h.1, by simpa using h.2.1, by simpa using h.2.2⟩

lemma buildTriCoeffs_sound : ∀ {uHalf : List Vec2Iv} {uReal : Fin uHalf.length → Plane}
    (_hu : ∀ j : Fin uHalf.length, inVec2 (uReal j) (uHalf[j.1]'j.2))
    (hok : (buildTriCoeffs uHalf).2 = true),
    let M := uHalf.length
    ∀ j : Fin M,
      let uPrev : Plane := if j.1 = 0 then -uReal ⟨M - 1, by have := (buildTriCoeffs_length hok).1; omega⟩ else uReal ⟨j.1 - 1, by omega⟩
      let uCurr : Plane := uReal j
      let uNext : Plane := if h1 : j.1 + 1 < M then uReal ⟨j.1 + 1, h1⟩ else -uReal ⟨0, by have := (buildTriCoeffs_length hok).1; omega⟩
      inIv (cross2 uCurr uNext) ((buildTriCoeffs uHalf).1.1[j.1]'(by rw [(buildTriCoeffs_length hok).2.1]; exact j.2)) ∧
      inIv (cross2 uPrev uCurr) ((buildTriCoeffs uHalf).1.2.1[j.1]'(by rw [(buildTriCoeffs_length hok).2.2.1]; exact j.2)) ∧
      inIv (cross2 uPrev uNext) ((buildTriCoeffs uHalf).1.2.2[j.1]'(by rw [(buildTriCoeffs_length hok).2.2.2]; exact j.2)) ∧
      0 < ((buildTriCoeffs uHalf).1.1[j.1]'(by rw [(buildTriCoeffs_length hok).2.1]; exact j.2)).1 ∧
      0 < ((buildTriCoeffs uHalf).1.2.1[j.1]'(by rw [(buildTriCoeffs_length hok).2.2.1]; exact j.2)).1 ∧
      0 < ((buildTriCoeffs uHalf).1.2.2[j.1]'(by rw [(buildTriCoeffs_length hok).2.2.2]; exact j.2)).1
  | [], _, _, hok => by simp [buildTriCoeffs] at hok
  | [_], _, _, hok => by simp [buildTriCoeffs] at hok
  | u0 :: u1 :: r2, uReal, hu, hok => by
      have hM2 : 2 ≤ (u0 :: u1 :: r2).length := by simp
      have hok_go : (buildTriCoeffs.go u0 (v2Neg ((u0 :: u1 :: r2).getLastD u0)) (u0 :: u1 :: r2) [] [] []).2 = true := hok
      have huLast_eq : (u0 :: u1 :: r2).getLastD u0 = (u0 :: u1 :: r2)[(u0 :: u1 :: r2).length - 1]'(by omega) :=
        getLastD_cons_eq u0 (u1 :: r2)
      have hgo : ∀ (uPrevIv : Vec2Iv) (rest : List Vec2Iv) (acm acp ac0 : List Iv)
          (hr : (buildTriCoeffs.go u0 uPrevIv rest acm acp ac0).2 = true),
          let r := buildTriCoeffs.go u0 uPrevIv rest acm acp ac0
          (∀ i : Nat, (hi : i < acm.length) → r.1.1[i]'(by rw [(buildTriCoeffs_go_length _ _ _ _ _ _ hr).1]; omega) = acm.reverse[i]'(by simp [hi])) ∧
          (∀ i : Nat, (hi : i < acp.length) → r.1.2.1[i]'(by rw [(buildTriCoeffs_go_length _ _ _ _ _ _ hr).2.1]; omega) = acp.reverse[i]'(by simp [hi])) ∧
          (∀ i : Nat, (hi : i < ac0.length) → r.1.2.2[i]'(by rw [(buildTriCoeffs_go_length _ _ _ _ _ _ hr).2.2]; omega) = ac0.reverse[i]'(by simp [hi])) ∧
          (∀ j : Nat, (hj : j < rest.length) →
            let pIv := if h0 : j = 0 then uPrevIv else rest[j - 1]'(by omega)
            let cIv := rest[j]'hj
            let nIv := if h1 : j + 1 < rest.length then rest[j + 1]'h1 else v2Neg u0
            r.1.1[acm.length + j]'(by rw [(buildTriCoeffs_go_length _ _ _ _ _ _ hr).1]; omega) = v2Cross cIv nIv ∧
            r.1.2.1[acp.length + j]'(by rw [(buildTriCoeffs_go_length _ _ _ _ _ _ hr).2.1]; omega) = v2Cross pIv cIv ∧
            r.1.2.2[ac0.length + j]'(by rw [(buildTriCoeffs_go_length _ _ _ _ _ _ hr).2.2]; omega) = v2Cross pIv nIv ∧
            0 < (v2Cross cIv nIv).1 ∧ 0 < (v2Cross pIv cIv).1 ∧ 0 < (v2Cross pIv nIv).1) := by
        intro uPrevIv rest
        induction rest generalizing uPrevIv with
        | nil =>
          intro acm acp ac0 hr
          exact ⟨fun i hi => by simp [buildTriCoeffs.go], fun i hi => by simp [buildTriCoeffs.go],
                 fun i hi => by simp [buildTriCoeffs.go], fun j hj => by simp at hj⟩
        | cons hd tl ih =>
          intro acm acp ac0 hr
          unfold buildTriCoeffs.go at hr
          dsimp only at hr
          set uNextIv := match tl with | h :: _ => h | [] => v2Neg u0
          set bad : Bool := ((v2Cross hd uNextIv).1 ≤ 0 || (v2Cross uPrevIv hd).1 ≤ 0 || (v2Cross uPrevIv uNextIv).1 ≤ 0)
          change (if bad = true then (([], [], []), false) else buildTriCoeffs.go u0 hd tl (v2Cross hd uNextIv :: acm) (v2Cross uPrevIv hd :: acp) (v2Cross uPrevIv uNextIv :: ac0)).2 = true at hr
          by_cases hbad : bad = true
          · simp only [hbad, ↓reduceIte] at hr; cases hr
          · have hbf : bad = false := Bool.eq_false_iff.mpr hbad
            simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hr
            have hnot : ((v2Cross hd uNextIv).1 ≤ 0 || (v2Cross uPrevIv hd).1 ≤ 0 || (v2Cross uPrevIv uNextIv).1 ≤ 0) = false :=
              hbf
            have hpos3 : 0 < (v2Cross hd uNextIv).1 ∧ 0 < (v2Cross uPrevIv hd).1 ∧ 0 < (v2Cross uPrevIv uNextIv).1 := by
              have hnot' := hnot
              simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hnot'; omega
            have hstep : buildTriCoeffs.go u0 uPrevIv (hd :: tl) acm acp ac0 =
                buildTriCoeffs.go u0 hd tl (v2Cross hd uNextIv :: acm) (v2Cross uPrevIv hd :: acp) (v2Cross uPrevIv uNextIv :: ac0) := by
              conv_lhs => unfold buildTriCoeffs.go
              dsimp only
              change (if bad = true then (([], [], []), false) else _) = _
              simp only [hbf, Bool.false_eq_true, ↓reduceIte]; rfl
            have hrec := ih hd (v2Cross hd uNextIv :: acm) (v2Cross uPrevIv hd :: acp) (v2Cross uPrevIv uNextIv :: ac0) hr
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro i hi; simp only [hstep, hrec.1 i (by simp; omega), List.reverse_cons, List.getElem_append_left, List.length_reverse, hi]
            · intro i hi; simp only [hstep, hrec.2.1 i (by simp; omega), List.reverse_cons, List.getElem_append_left, List.length_reverse, hi]
            · intro i hi; simp only [hstep, hrec.2.2.1 i (by simp; omega), List.reverse_cons, List.getElem_append_left, List.length_reverse, hi]
            · intro j hj
              cases j with
              | zero =>
                have hn_eq : (if h1 : 0 + 1 < (hd :: tl).length then (hd :: tl)[0 + 1]'h1 else v2Neg u0) = uNextIv := by
                  cases tl <;> simp [uNextIv]
                have h1 := hrec.1 acm.length (by simp)
                have h2 := hrec.2.1 acp.length (by simp)
                have h3 := hrec.2.2.1 ac0.length (by simp)
                simp only [↓reduceDIte, List.getElem_cons_zero, hn_eq]
                exact ⟨by simp only [hstep, Nat.add_zero, h1, List.reverse_cons, List.getElem_append_right, List.length_reverse, le_refl, Nat.sub_self, List.getElem_singleton],
                       by simp only [hstep, Nat.add_zero, h2, List.reverse_cons, List.getElem_append_right, List.length_reverse, le_refl, Nat.sub_self, List.getElem_singleton],
                       by simp only [hstep, Nat.add_zero, h3, List.reverse_cons, List.getElem_append_right, List.length_reverse, le_refl, Nat.sub_self, List.getElem_singleton],
                       hpos3.1, hpos3.2.1, hpos3.2.2⟩
              | succ j' =>
                have h2 := hrec.2.2.2 j' (by simp at hj; omega)
                have hm_idx : (v2Cross hd uNextIv :: acm).length + j' = acm.length + (j' + 1) := by simp; omega
                have hp_idx : (v2Cross uPrevIv hd :: acp).length + j' = acp.length + (j' + 1) := by simp; omega
                have h0_idx : (v2Cross uPrevIv uNextIv :: ac0).length + j' = ac0.length + (j' + 1) := by simp; omega
                have hgm : (buildTriCoeffs.go u0 uPrevIv (hd :: tl) acm acp ac0).1.1[acm.length + (j' + 1)]'(by rw [hstep, (buildTriCoeffs_go_length _ _ _ _ _ _ hr).1]; simp at hj ⊢; omega) =
                    (buildTriCoeffs.go u0 hd tl (v2Cross hd uNextIv :: acm) (v2Cross uPrevIv hd :: acp) (v2Cross uPrevIv uNextIv :: ac0)).1.1[(v2Cross hd uNextIv :: acm).length + j']'(by rw [(buildTriCoeffs_go_length _ _ _ _ _ _ hr).1]; simp at hj ⊢; omega) := by
                  simp only [hstep, hm_idx]
                have hgp : (buildTriCoeffs.go u0 uPrevIv (hd :: tl) acm acp ac0).1.2.1[acp.length + (j' + 1)]'(by rw [hstep, (buildTriCoeffs_go_length _ _ _ _ _ _ hr).2.1]; simp at hj ⊢; omega) =
                    (buildTriCoeffs.go u0 hd tl (v2Cross hd uNextIv :: acm) (v2Cross uPrevIv hd :: acp) (v2Cross uPrevIv uNextIv :: ac0)).1.2.1[(v2Cross uPrevIv hd :: acp).length + j']'(by rw [(buildTriCoeffs_go_length _ _ _ _ _ _ hr).2.1]; simp at hj ⊢; omega) := by
                  simp only [hstep, hp_idx]
                have hg0 : (buildTriCoeffs.go u0 uPrevIv (hd :: tl) acm acp ac0).1.2.2[ac0.length + (j' + 1)]'(by rw [hstep, (buildTriCoeffs_go_length _ _ _ _ _ _ hr).2.2]; simp at hj ⊢; omega) =
                    (buildTriCoeffs.go u0 hd tl (v2Cross hd uNextIv :: acm) (v2Cross uPrevIv hd :: acp) (v2Cross uPrevIv uNextIv :: ac0)).1.2.2[(v2Cross uPrevIv uNextIv :: ac0).length + j']'(by rw [(buildTriCoeffs_go_length _ _ _ _ _ _ hr).2.2]; simp at hj ⊢; omega) := by
                  simp only [hstep, h0_idx]
                have hnext_eq : (if h1 : j' + 1 + 1 < (hd :: tl).length then (hd :: tl)[j' + 1 + 1]'h1 else v2Neg u0) =
                    (if h1 : j' + 1 < tl.length then tl[j' + 1]'h1 else v2Neg u0) := by
                  by_cases h1 : j' + 1 < tl.length
                  · have h1' : j' + 1 + 1 < (hd :: tl).length := by simp; omega
                    simp only [h1, h1', ↓reduceDIte, List.getElem_cons_succ]
                  · have h1' : ¬ (j' + 1 + 1 < (hd :: tl).length) := by simp; omega
                    simp only [h1, h1', ↓reduceDIte]
                dsimp only
                rw [hgm, hgp, hg0, hnext_eq]
                cases j' with
                | zero =>
                  simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceDIte, List.getElem_cons_zero, List.getElem_cons_succ] at h2 ⊢
                  exact h2
                | succ j'' =>
                  simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceDIte, List.getElem_cons_succ] at h2 ⊢
                  exact h2
      have hres := (hgo (v2Neg ((u0 :: u1 :: r2).getLastD u0)) (u0 :: u1 :: r2) [] [] [] hok_go).2.2.2
      dsimp only
      intro j
      have hjM : j.1 < (u0 :: u1 :: r2).length := j.2
      have hj := hres j.1 hjM
      simp only [List.length_nil, Nat.zero_add] at hj
      set pIv := if h0 : j.1 = 0 then v2Neg ((u0 :: u1 :: r2).getLastD u0) else (u0 :: u1 :: r2)[j.1 - 1]'(by omega)
      set cIv := (u0 :: u1 :: r2)[j.1]'hjM
      set nIv := if h1 : j.1 + 1 < (u0 :: u1 :: r2).length then (u0 :: u1 :: r2)[j.1 + 1]'h1 else v2Neg u0
      have hp_in : inVec2 (if h0 : j.1 = 0 then -uReal ⟨(u0 :: u1 :: r2).length - 1, by omega⟩ else uReal ⟨j.1 - 1, by omega⟩) pIv := by
        by_cases h0 : j.1 = 0
        · simp only [pIv, h0, ↓reduceDIte, huLast_eq]
          have h := hu ⟨(u0 :: u1 :: r2).length - 1, by omega⟩
          exact ⟨inIv_neg h.1, inIv_neg h.2⟩
        · simp only [pIv, h0, ↓reduceDIte]
          exact hu ⟨j.1 - 1, by omega⟩
      have hc_in : inVec2 (uReal j) cIv := hu j
      have hn_in : inVec2 (if h1 : j.1 + 1 < (u0 :: u1 :: r2).length then uReal ⟨j.1 + 1, h1⟩ else -uReal ⟨0, by omega⟩) nIv := by
        by_cases h1 : j.1 + 1 < (u0 :: u1 :: r2).length
        · simp only [nIv, h1, ↓reduceDIte]
          exact hu ⟨j.1 + 1, h1⟩
        · simp only [nIv, h1, ↓reduceDIte]
          have h := hu ⟨0, by omega⟩
          exact ⟨inIv_neg h.1, inIv_neg h.2⟩
      obtain ⟨hcm_eq, hcp_eq, hc0_eq, hcm_p, hcp_p, hc0_p⟩ := hj
      have hcm_eq' : (buildTriCoeffs (u0 :: u1 :: r2)).1.1[j.1]'(by rw [(buildTriCoeffs_length hok).2.1]; exact hjM) = v2Cross cIv nIv := hcm_eq
      have hcp_eq' : (buildTriCoeffs (u0 :: u1 :: r2)).1.2.1[j.1]'(by rw [(buildTriCoeffs_length hok).2.2.1]; exact hjM) = v2Cross pIv cIv := hcp_eq
      have hc0_eq' : (buildTriCoeffs (u0 :: u1 :: r2)).1.2.2[j.1]'(by rw [(buildTriCoeffs_length hok).2.2.2]; exact hjM) = v2Cross pIv nIv := hc0_eq
      rw [hcm_eq', hcp_eq', hc0_eq']
      exact ⟨inIv_v2Cross hc_in hn_in, inIv_v2Cross hp_in hc_in, inIv_v2Cross hp_in hn_in,
             hcm_p, hcp_p, hc0_p⟩

private lemma evalDualCyclic_step_le {lo0 hi0 : Int} {wP_iv wN_iv : Iv} {h0 wP0 wN0 : ℝ}
    (hlo : (lo0 : ℝ) / (ONE : ℝ) ≤ h0) (hhi : h0 ≤ (hi0 : ℝ) / (ONE : ℝ))
    (hwP : inIv wP0 wP_iv) (hwN : inIv wN0 wN_iv) :
    let diff := ivSub wP_iv wN_iv
    let p1 := if lo0 ≥ 0 then diff.2 * lo0 else diff.1 * lo0
    let p2 := if hi0 ≥ 0 then diff.2 * hi0 else diff.1 * hi0
    let step := wN_iv.2 + divCeil (if p1 ≥ p2 then p1 else p2)
    wN0 + (wP0 - wN0) * h0 ≤ (step : ℝ) / (ONE : ℝ) := by
  have hO1 := one_pos_R
  have hO2 : 0 < (ONE : ℝ) * (ONE : ℝ) := mul_pos hO1 hO1
  dsimp only
  set diff := ivSub wP_iv wN_iv
  set p1 := if lo0 ≥ 0 then diff.2 * lo0 else diff.1 * lo0
  set p2 := if hi0 ≥ 0 then diff.2 * hi0 else diff.1 * hi0
  have hdiff_in : inIv (wP0 - wN0) diff := inIv_sub hwP hwN
  have hmul_end : ∀ (x : Int),
      (wP0 - wN0) * ((x : ℝ) / (ONE : ℝ)) ≤
        ((if x ≥ 0 then diff.2 * x else diff.1 * x : Int) : ℝ) / ((ONE : ℝ) * (ONE : ℝ)) := by
    intro x
    split_ifs with hx
    · have hxR : (0 : ℝ) ≤ (x : ℝ) / (ONE : ℝ) := div_nonneg (by exact_mod_cast hx) hO1.le
      have h := mul_le_mul_of_nonneg_right hdiff_in.2 hxR
      have heq : ((diff.2 : ℝ) / (ONE : ℝ)) * ((x : ℝ) / (ONE : ℝ)) =
          ((diff.2 * x : Int) : ℝ) / ((ONE : ℝ) * (ONE : ℝ)) := by push_cast; ring
      linarith only [h, heq]
    · have hxR : (x : ℝ) / (ONE : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (show x ≤ 0 by omega)) hO1.le
      have h := mul_le_mul_of_nonpos_right hdiff_in.1 hxR
      have heq : ((diff.1 : ℝ) / (ONE : ℝ)) * ((x : ℝ) / (ONE : ℝ)) =
          ((diff.1 * x : Int) : ℝ) / ((ONE : ℝ) * (ONE : ℝ)) := by push_cast; ring
      linarith only [h, heq]
  have hlin : (wP0 - wN0) * h0 ≤ max ((wP0 - wN0) * ((lo0 : ℝ) / (ONE : ℝ)))
      ((wP0 - wN0) * ((hi0 : ℝ) / (ONE : ℝ))) := by
    rcases le_total 0 (wP0 - wN0) with hd | hd
    · exact le_trans (mul_le_mul_of_nonneg_left hhi hd) (le_max_right _ _)
    · exact le_trans (mul_le_mul_of_nonpos_left hlo hd) (le_max_left _ _)
  have hp1_le : p1 ≤ (if p1 ≥ p2 then p1 else p2) := by split_ifs <;> omega
  have hp2_le : p2 ≤ (if p1 ≥ p2 then p1 else p2) := by split_ifs <;> omega
  have hmax_le : max ((wP0 - wN0) * ((lo0 : ℝ) / (ONE : ℝ)))
      ((wP0 - wN0) * ((hi0 : ℝ) / (ONE : ℝ))) ≤
      ((if p1 ≥ p2 then p1 else p2 : Int) : ℝ) / ((ONE : ℝ) * (ONE : ℝ)) := by
    refine max_le (le_trans (hmul_end lo0) ?_) (le_trans (hmul_end hi0) ?_)
    · rw [div_le_div_iff_of_pos_right hO2]; exact_mod_cast hp1_le
    · rw [div_le_div_iff_of_pos_right hO2]; exact_mod_cast hp2_le
  have hceil_le : ((if p1 ≥ p2 then p1 else p2 : Int) : ℝ) / ((ONE : ℝ) * (ONE : ℝ)) ≤
      ((divCeil (if p1 ≥ p2 then p1 else p2) : Int) : ℝ) / (ONE : ℝ) := by
    rw [div_le_div_iff₀ hO2 hO1]
    nlinarith only [le_divCeil (if p1 ≥ p2 then p1 else p2), hO1]
  have hstep_eq : ((wN_iv.2 + divCeil (if p1 ≥ p2 then p1 else p2) : Int) : ℝ) / (ONE : ℝ) =
      (wN_iv.2 : ℝ) / (ONE : ℝ) + ((divCeil (if p1 ≥ p2 then p1 else p2) : Int) : ℝ) / (ONE : ℝ) := by
    push_cast; ring
  linarith only [hwN.2, hlin, hmax_le, hceil_le, hstep_eq]

private lemma evalDualCyclic_loop_sound (acc : Int) (accR : ℝ)
    (hacc : accR ≤ (acc : ℝ) / (ONE : ℝ))
    (lLo lHi : List Int) (lc0 lcp lcm lcP lcN : List Iv)
    (lyp lypm lypp lyn lynm lynp : List Nat)
    (hR wPRl wNRl : List ℝ)
    (h1 : lLo.length = hR.length) (h2 : lHi.length = hR.length)
    (h3 : lc0.length = hR.length) (h4 : lcp.length = hR.length) (h5 : lcm.length = hR.length)
    (h6 : lcP.length = hR.length) (h7 : lcN.length = hR.length)
    (h8 : lyp.length = hR.length) (h9 : lypm.length = hR.length) (h10 : lypp.length = hR.length)
    (h11 : lyn.length = hR.length) (h12 : lynm.length = hR.length) (h13 : lynp.length = hR.length)
    (h14 : wPRl.length = hR.length) (h15 : wNRl.length = hR.length)
    (hcond : ∀ i : Nat, (hi : i < hR.length) →
      ((lLo[i]'(h1.symm ▸ hi) : Int) : ℝ) / (ONE : ℝ) ≤ hR[i]'hi ∧
      hR[i]'hi ≤ ((lHi[i]'(h2.symm ▸ hi) : Int) : ℝ) / (ONE : ℝ) ∧
      let yIv := fun (q : Nat) => if q == 0 then ZERO_IV else ivRat (Int.ofNat q) Y_SCALE
      let atyP := ivSub (ivSub (ivMulPos (lc0[i]'(h3.symm ▸ hi)) (yIv (lyp[i]'(h8.symm ▸ hi))))
                        (ivMulPos (lcp[i]'(h4.symm ▸ hi)) (yIv (lypm[i]'(h9.symm ▸ hi)))))
                        (ivMulPos (lcm[i]'(h5.symm ▸ hi)) (yIv (lypp[i]'(h10.symm ▸ hi))))
      let atyN := ivSub (ivSub (ivMulPos (lc0[i]'(h3.symm ▸ hi)) (yIv (lyn[i]'(h11.symm ▸ hi))))
                        (ivMulPos (lcp[i]'(h4.symm ▸ hi)) (yIv (lynm[i]'(h12.symm ▸ hi)))))
                        (ivMulPos (lcm[i]'(h5.symm ▸ hi)) (yIv (lynp[i]'(h13.symm ▸ hi))))
      inIv (wPRl[i]'(h14.symm ▸ hi)) (ivSub (lcP[i]'(h6.symm ▸ hi)) atyP) ∧
      inIv (wNRl[i]'(h15.symm ▸ hi)) (ivSub (lcN[i]'(h7.symm ▸ hi)) atyN))
    (hok_l : (evalDualCyclic.loop acc lLo lHi lc0 lcp lcm lcP lcN lyp lypm lypp lyn lynm lynp).2 = true) :
    accR + ∑ i ∈ Finset.range hR.length,
        (if hi : i < hR.length then
          wNRl[i]'(h15.symm ▸ hi) + (wPRl[i]'(h14.symm ▸ hi) - wNRl[i]'(h15.symm ▸ hi)) * hR[i]'hi
        else 0)
      ≤ ((evalDualCyclic.loop acc lLo lHi lc0 lcp lcm lcP lcN lyp lypm lypp lyn lynm lynp).1 : ℝ) / (ONE : ℝ) := by
  induction hR generalizing acc accR lLo lHi lc0 lcp lcm lcP lcN lyp lypm lypp lyn lynm lynp wPRl wNRl with
  | nil =>
    cases lLo; swap; · simp at h1
    cases lHi; swap; · simp at h2
    cases lc0; swap; · simp at h3
    cases lcp; swap; · simp at h4
    cases lcm; swap; · simp at h5
    cases lcP; swap; · simp at h6
    cases lcN; swap; · simp at h7
    cases lyp; swap; · simp at h8
    cases lypm; swap; · simp at h9
    cases lypp; swap; · simp at h10
    cases lyn; swap; · simp at h11
    cases lynm; swap; · simp at h12
    cases lynp; swap; · simp at h13
    simpa [evalDualCyclic.loop] using hacc
  | cons h0 htl ih =>
    cases lLo with | nil => simp at h1 | cons lo0 rlo =>
    cases lHi with | nil => simp at h2 | cons hi0 rhi =>
    cases lc0 with | nil => simp at h3 | cons c00 rc0 =>
    cases lcp with | nil => simp at h4 | cons cp0' rcp =>
    cases lcm with | nil => simp at h5 | cons cm0' rcm =>
    cases lcP with | nil => simp at h6 | cons cP0 rcP =>
    cases lcN with | nil => simp at h7 | cons cN0 rcN =>
    cases lyp with | nil => simp at h8 | cons yp0 ryp =>
    cases lypm with | nil => simp at h9 | cons ypm0 rypm =>
    cases lypp with | nil => simp at h10 | cons ypp0 rypp =>
    cases lyn with | nil => simp at h11 | cons yn0 ryn =>
    cases lynm with | nil => simp at h12 | cons ynm0 rynm =>
    cases lynp with | nil => simp at h13 | cons ynp0 rynp =>
    cases wPRl with | nil => simp at h14 | cons wP0 rwP =>
    cases wNRl with | nil => simp at h15 | cons wN0 rwN =>
    have hc0 := hcond 0 (Nat.zero_lt_succ _)
    dsimp only [List.getElem_cons_zero] at hc0
    have hterm0 := evalDualCyclic_step_le hc0.1 hc0.2.1 hc0.2.2.1 hc0.2.2.2
    dsimp only at hterm0
    set yIv := fun (q : Nat) => if q == 0 then ZERO_IV else ivRat (Int.ofNat q) Y_SCALE
    set atyP0 := ivSub (ivSub (ivMulPos c00 (yIv yp0)) (ivMulPos cp0' (yIv ypm0))) (ivMulPos cm0' (yIv ypp0))
    set atyN0 := ivSub (ivSub (ivMulPos c00 (yIv yn0)) (ivMulPos cp0' (yIv ynm0))) (ivMulPos cm0' (yIv ynp0))
    set wP_iv := ivSub cP0 atyP0
    set wN_iv := ivSub cN0 atyN0
    set diff := ivSub wP_iv wN_iv
    set p1 := if lo0 ≥ 0 then diff.2 * lo0 else diff.1 * lo0
    set p2 := if hi0 ≥ 0 then diff.2 * hi0 else diff.1 * hi0
    set step := wN_iv.2 + divCeil (if p1 ≥ p2 then p1 else p2)
    have hacc_next : accR + (wN0 + (wP0 - wN0) * h0) ≤ ((acc + step : Int) : ℝ) / (ONE : ℝ) := by
      rw [Int.cast_add, add_div]; linarith only [hacc, hterm0]
    unfold evalDualCyclic.loop at hok_l ⊢
    have h1' : rlo.length = htl.length := Nat.succ.inj h1
    have h2' : rhi.length = htl.length := Nat.succ.inj h2
    have h3' : rc0.length = htl.length := Nat.succ.inj h3
    have h4' : rcp.length = htl.length := Nat.succ.inj h4
    have h5' : rcm.length = htl.length := Nat.succ.inj h5
    have h6' : rcP.length = htl.length := Nat.succ.inj h6
    have h7' : rcN.length = htl.length := Nat.succ.inj h7
    have h8' : ryp.length = htl.length := Nat.succ.inj h8
    have h9' : rypm.length = htl.length := Nat.succ.inj h9
    have h10' : rypp.length = htl.length := Nat.succ.inj h10
    have h11' : ryn.length = htl.length := Nat.succ.inj h11
    have h12' : rynm.length = htl.length := Nat.succ.inj h12
    have h13' : rynp.length = htl.length := Nat.succ.inj h13
    have h14' : rwP.length = htl.length := Nat.succ.inj h14
    have h15' : rwN.length = htl.length := Nat.succ.inj h15
    have hrec := ih (acc + step) (accR + (wN0 + (wP0 - wN0) * h0)) hacc_next
      rlo rhi rc0 rcp rcm rcP rcN ryp rypm rypp ryn rynm rynp rwP rwN
      h1' h2' h3' h4' h5' h6' h7' h8' h9' h10' h11' h12' h13' h14' h15'
      (fun i hi => hcond (i + 1) (Nat.succ_lt_succ hi)) hok_l
    have hsum_cons :
        (∑ i ∈ Finset.range (h0 :: htl).length,
          if hi : i < (h0 :: htl).length then
            (wN0 :: rwN)[i]'(h15.symm ▸ hi) + ((wP0 :: rwP)[i]'(h14.symm ▸ hi) - (wN0 :: rwN)[i]'(h15.symm ▸ hi)) * (h0 :: htl)[i]'hi
          else 0) =
        (wN0 + (wP0 - wN0) * h0) +
        (∑ i ∈ Finset.range htl.length,
          if hi : i < htl.length then
            rwN[i]'(h15'.symm ▸ hi) + (rwP[i]'(h14'.symm ▸ hi) - rwN[i]'(h15'.symm ▸ hi)) * htl[i]'hi
          else 0) := by
      have hrg : Finset.range (h0 :: htl).length = Finset.range (htl.length + 1) := rfl
      rw [hrg, Finset.sum_range_succ', add_comm]
      have hhead : (if hi : 0 < (h0 :: htl).length then
          (wN0 :: rwN)[0]'(h15.symm ▸ hi) + ((wP0 :: rwP)[0]'(h14.symm ▸ hi) - (wN0 :: rwN)[0]'(h15.symm ▸ hi)) * (h0 :: htl)[0]'hi else 0) =
          wN0 + (wP0 - wN0) * h0 := by simp
      have htail : ∑ x ∈ Finset.range htl.length,
          (if hi : x + 1 < (h0 :: htl).length then
            (wN0 :: rwN)[x + 1]'(h15.symm ▸ hi) + ((wP0 :: rwP)[x + 1]'(h14.symm ▸ hi) - (wN0 :: rwN)[x + 1]'(h15.symm ▸ hi)) * (h0 :: htl)[x + 1]'hi else 0) =
          ∑ x ∈ Finset.range htl.length,
          (if hi : x < htl.length then
            rwN[x]'(h15'.symm ▸ hi) + (rwP[x]'(h14'.symm ▸ hi) - rwN[x]'(h15'.symm ▸ hi)) * htl[x]'hi else 0) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxlt : x < htl.length := Finset.mem_range.mp hx
        simp [hxlt]
      rw [hhead, htail]
    rw [hsum_cons]
    linarith only [hrec]

private lemma evalDualCyclic_haty_le {O : Set Plane} (hO : IsOrbiform O)
    {M : Nat} (hM2 : 2 ≤ M) (uReal : Fin M → Plane) (yR : Fin (2 * M) → ℝ)
    (hyR_nn : ∀ k : Fin (2 * M), 0 ≤ yR k)
    (htri_pos : ∀ j : Fin M,
      let uPrev : Plane := if j.1 = 0 then -uReal ⟨M - 1, by omega⟩ else uReal ⟨j.1 - 1, by omega⟩
      let uCurr : Plane := uReal j
      let uNext : Plane := if h1 : j.1 + 1 < M then uReal ⟨j.1 + 1, h1⟩ else -uReal ⟨0, by omega⟩
      0 < cross2 uCurr uNext ∧ 0 < cross2 uPrev uCurr ∧ 0 < cross2 uPrev uNext) :
    let h2M_pos : 0 < 2 * M := by omega
    let prev2M : Fin (2 * M) → Fin (2 * M) := fun k => ⟨(k.1 + 2 * M - 1) % (2 * M), Nat.mod_lt _ h2M_pos⟩
    let next2M : Fin (2 * M) → Fin (2 * M) := fun k => ⟨(k.1 + 1) % (2 * M), Nat.mod_lt _ h2M_pos⟩
    let hFull : Fin (2 * M) → ℝ := fun k =>
      if hk : k.1 < M then supportFn O (uReal ⟨k.1, hk⟩) else supportFn O (-uReal ⟨k.1 - M, by omega⟩)
    let cmR : Fin M → ℝ := fun j =>
      cross2 (uReal j) (if h1 : j.1 + 1 < M then uReal ⟨j.1 + 1, h1⟩ else -uReal ⟨0, by omega⟩)
    let cpR : Fin M → ℝ := fun j =>
      cross2 (if j.1 = 0 then -uReal ⟨M - 1, by omega⟩ else uReal ⟨j.1 - 1, by omega⟩) (uReal j)
    let c0R : Fin M → ℝ := fun j =>
      cross2 (if j.1 = 0 then -uReal ⟨M - 1, by omega⟩ else uReal ⟨j.1 - 1, by omega⟩)
             (if h1 : j.1 + 1 < M then uReal ⟨j.1 + 1, h1⟩ else -uReal ⟨0, by omega⟩)
    ∑ k : Fin (2 * M),
      (c0R ⟨k.1 % M, Nat.mod_lt _ (by omega)⟩ * yR k -
       cpR ⟨(prev2M k).1 % M, Nat.mod_lt _ (by omega)⟩ * yR (prev2M k) -
       cmR ⟨(next2M k).1 % M, Nat.mod_lt _ (by omega)⟩ * yR (next2M k)) * hFull k ≤ 0 := by
  have h2M_pos : 0 < 2 * M := by omega
  let prev2M : Fin (2 * M) → Fin (2 * M) := fun k => ⟨(k.1 + 2 * M - 1) % (2 * M), Nat.mod_lt _ h2M_pos⟩
  let next2M : Fin (2 * M) → Fin (2 * M) := fun k => ⟨(k.1 + 1) % (2 * M), Nat.mod_lt _ h2M_pos⟩
  let uFull : Fin (2 * M) → Plane := fun k =>
    if hk : k.1 < M then uReal ⟨k.1, hk⟩ else -uReal ⟨k.1 - M, by omega⟩
  let hFull : Fin (2 * M) → ℝ := fun k => supportFn O (uFull k)
  let cmR : Fin M → ℝ := fun j =>
    cross2 (uReal j) (if h1 : j.1 + 1 < M then uReal ⟨j.1 + 1, h1⟩ else -uReal ⟨0, by omega⟩)
  let cpR : Fin M → ℝ := fun j =>
    cross2 (if h0 : j.1 = 0 then -uReal ⟨M - 1, by omega⟩ else uReal ⟨j.1 - 1, by omega⟩) (uReal j)
  let c0R : Fin M → ℝ := fun j =>
    cross2 (if h0 : j.1 = 0 then -uReal ⟨M - 1, by omega⟩ else uReal ⟨j.1 - 1, by omega⟩)
           (if h1 : j.1 + 1 < M then uReal ⟨j.1 + 1, h1⟩ else -uReal ⟨0, by omega⟩)
  have hhFull_eq : ∀ k : Fin (2 * M), hFull k =
      (if hk : k.1 < M then supportFn O (uReal ⟨k.1, hk⟩) else supportFn O (-uReal ⟨k.1 - M, by omega⟩)) := by
    intro k; dsimp only [hFull, uFull]; split_ifs <;> rfl
  have hprev_next2M : ∀ k : Fin (2 * M), prev2M (next2M k) = k := by
    intro k; ext; dsimp only [prev2M, next2M]
    by_cases hlast : k.1 + 1 = 2 * M
    · have : (k.1 + 1) % (2 * M) = 0 := by rw [hlast, Nat.mod_self]
      rw [this, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · have hlt : k.1 + 1 < 2 * M := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have : k.1 + 1 + 2 * M - 1 = k.1 + 2 * M := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
  have hnext_prev2M : ∀ k : Fin (2 * M), next2M (prev2M k) = k := by
    intro k; ext; dsimp only [prev2M, next2M]
    by_cases h0 : k.1 = 0
    · simp only [h0, Nat.zero_add]
      rw [Nat.mod_eq_of_lt (by omega : 2 * M - 1 < 2 * M)]
      have : 2 * M - 1 + 1 = 2 * M := by omega
      rw [this, Nat.mod_self]
    · have : k.1 + 2 * M - 1 = (k.1 - 1) + 2 * M := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k.1 - 1 < 2 * M)]
      have h1 : k.1 - 1 + 1 = k.1 := by omega
      rw [h1, Nat.mod_eq_of_lt k.2]
  have hsub_full : ∀ k : Fin (2 * M),
      let r : Fin M := ⟨k.1 % M, Nat.mod_lt _ (by omega)⟩
      c0R r * hFull k - cmR r * hFull (prev2M k) - cpR r * hFull (next2M k) ≤ 0 := by
    intro k
    set r : Fin M := ⟨k.1 % M, Nat.mod_lt _ (by omega)⟩
    have htri_r := htri_pos r
    have hcm_p : 0 < cmR r := htri_r.1
    have hcp_p : 0 < cpR r := htri_r.2.1
    have hc0_p : 0 < c0R r := htri_r.2.2
    have hcr_neg : ∀ a b : Plane, cross2 (-a) (-b) = cross2 a b := fun a b => by
      unfold cross2; simp only [Complex.neg_re, Complex.neg_im]; ring
    by_cases hkM : k.1 < M
    · have hr_val : r.1 = k.1 := Nat.mod_eq_of_lt hkM
      have hp_eq : uFull (prev2M k) = if h0 : r.1 = 0 then -uReal ⟨M - 1, by omega⟩ else uReal ⟨r.1 - 1, by omega⟩ := by
        dsimp only [uFull, prev2M]
        by_cases h0 : k.1 = 0
        · have hr0 : r.1 = 0 := hr_val.trans h0
          have hidx : (k.1 + 2 * M - 1) % (2 * M) = 2 * M - 1 := by
            rw [h0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
          have hnlt : ¬ (2 * M - 1 < M) := by omega
          have hsub : 2 * M - 1 - M = M - 1 := by omega
          simp [hr0, hidx, hnlt, hsub]
        · have hr0 : r.1 ≠ 0 := by omega
          have hidx : (k.1 + 2 * M - 1) % (2 * M) = k.1 - 1 := by
            have : k.1 + 2 * M - 1 = (k.1 - 1) + 2 * M := by omega
            rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
          have hlt' : k.1 - 1 < M := by omega
          simp only [hidx, hlt', hr0, ↓reduceDIte]
          congr 1; ext; dsimp only; omega
      have hc_eq : uFull k = uReal r := by
        dsimp only [uFull]; simp only [hkM, ↓reduceDIte]; congr 1; ext; exact hr_val.symm
      have hn_eq : uFull (next2M k) = if h1 : r.1 + 1 < M then uReal ⟨r.1 + 1, h1⟩ else -uReal ⟨0, by omega⟩ := by
        dsimp only [uFull, next2M]
        have hidx : (k.1 + 1) % (2 * M) = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
        by_cases h1 : k.1 + 1 < M
        · have hr1 : r.1 + 1 < M := by omega
          simp only [hidx, h1, hr1, ↓reduceDIte]; congr 1; ext; dsimp only; omega
        · have hr1 : ¬ (r.1 + 1 < M) := by omega
          have hsub : k.1 + 1 - M = 0 := by omega
          simp [hidx, h1, hr1, hsub]
      dsimp only [hFull]
      rw [hp_eq, hc_eq, hn_eq]
      exact hO.cross2_sublinear _ _ _ hcm_p hcp_p hc0_p
    · have hr_val : r.1 = k.1 - M := by
        dsimp only [r]
        have hsplit : k.1 = (k.1 - M) + M := by omega
        have hltM : k.1 - M < M := by omega
        calc k.1 % M = ((k.1 - M) + M) % M := by rw [← hsplit]
          _ = (k.1 - M) % M := Nat.add_mod_right _ _
          _ = k.1 - M := Nat.mod_eq_of_lt hltM
      have hp_eq : uFull (prev2M k) = -(if h0 : r.1 = 0 then -uReal ⟨M - 1, by omega⟩ else uReal ⟨r.1 - 1, by omega⟩) := by
        dsimp only [uFull, prev2M]
        have hidx : (k.1 + 2 * M - 1) % (2 * M) = k.1 - 1 := by
          have : k.1 + 2 * M - 1 = (k.1 - 1) + 2 * M := by omega
          rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
        by_cases h0 : r.1 = 0
        · have hk1 : k.1 - 1 = M - 1 := by omega
          have hlt' : k.1 - 1 < M := by omega
          simp only [hidx, hlt', h0, ↓reduceDIte, neg_neg]
          congr 1; ext; exact hk1
        · have hnlt' : ¬ (k.1 - 1 < M) := by omega
          have hsub : k.1 - 1 - M = r.1 - 1 := by omega
          simp only [hidx, hnlt', h0, ↓reduceDIte]
          congr 2; ext; exact hsub
      have hc_eq : uFull k = -uReal r := by
        dsimp only [uFull]; simp only [hkM, ↓reduceDIte]; congr 2; ext; exact hr_val.symm
      have hn_eq : uFull (next2M k) = -(if h1 : r.1 + 1 < M then uReal ⟨r.1 + 1, h1⟩ else -uReal ⟨0, by omega⟩) := by
        dsimp only [uFull, next2M]
        by_cases h1 : r.1 + 1 < M
        · have hidx : (k.1 + 1) % (2 * M) = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
          have hnlt' : ¬ (k.1 + 1 < M) := by omega
          have hsub : k.1 + 1 - M = r.1 + 1 := by omega
          simp only [hidx, hnlt', h1, ↓reduceDIte]
          congr 2; ext; exact hsub
        · have hlast : k.1 + 1 = 2 * M := by omega
          have hidx : (k.1 + 1) % (2 * M) = 0 := by rw [hlast, Nat.mod_self]
          have h0lt : 0 < M := by omega
          simp [h1, hidx, h0lt]
      have hsub_neg := hO.cross2_sublinear (uFull (prev2M k)) (uFull k) (uFull (next2M k))
        (by rw [hc_eq, hn_eq, hcr_neg]; exact hcm_p)
        (by rw [hp_eq, hc_eq, hcr_neg]; exact hcp_p)
        (by rw [hp_eq, hn_eq, hcr_neg]; exact hc0_p)
      have e1 : cross2 (uFull k) (uFull (next2M k)) = cmR r := by rw [hc_eq, hn_eq, hcr_neg]
      have e2 : cross2 (uFull (prev2M k)) (uFull k) = cpR r := by rw [hp_eq, hc_eq, hcr_neg]
      have e3 : cross2 (uFull (prev2M k)) (uFull (next2M k)) = c0R r := by rw [hp_eq, hn_eq, hcr_neg]
      rw [e1, e2, e3] at hsub_neg
      exact hsub_neg
  have hnonpos : ∑ k : Fin (2 * M), yR k *
      (c0R ⟨k.1 % M, Nat.mod_lt _ (by omega)⟩ * hFull k -
       cmR ⟨k.1 % M, Nat.mod_lt _ (by omega)⟩ * hFull (prev2M k) -
       cpR ⟨k.1 % M, Nat.mod_lt _ (by omega)⟩ * hFull (next2M k)) ≤ 0 :=
    Finset.sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (hyR_nn k) (hsub_full k)
  have hsplit : ∑ k : Fin (2 * M), yR k *
      (c0R ⟨k.1 % M, Nat.mod_lt _ (by omega)⟩ * hFull k -
       cmR ⟨k.1 % M, Nat.mod_lt _ (by omega)⟩ * hFull (prev2M k) -
       cpR ⟨k.1 % M, Nat.mod_lt _ (by omega)⟩ * hFull (next2M k)) =
      (∑ k : Fin (2 * M), c0R ⟨k.1 % M, Nat.mod_lt _ (by omega)⟩ * yR k * hFull k) -
      (∑ k : Fin (2 * M), cmR ⟨k.1 % M, Nat.mod_lt _ (by omega)⟩ * yR k * hFull (prev2M k)) -
      (∑ k : Fin (2 * M), cpR ⟨k.1 % M, Nat.mod_lt _ (by omega)⟩ * yR k * hFull (next2M k)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · congr 1 <;> (refine Finset.sum_congr rfl fun k _ => ?_; ring)
    · refine Finset.sum_congr rfl fun k _ => ?_; ring
  have hcm_shift : (∑ k : Fin (2 * M), cmR ⟨k.1 % M, Nat.mod_lt _ (by omega)⟩ * yR k * hFull (prev2M k)) =
      ∑ k : Fin (2 * M), cmR ⟨(next2M k).1 % M, Nat.mod_lt _ (by omega)⟩ * yR (next2M k) * hFull k := by
    symm
    refine Fintype.sum_equiv ⟨next2M, prev2M, hprev_next2M, hnext_prev2M⟩ _ _ fun k => ?_
    simp [hprev_next2M]
  have hcp_shift : (∑ k : Fin (2 * M), cpR ⟨k.1 % M, Nat.mod_lt _ (by omega)⟩ * yR k * hFull (next2M k)) =
      ∑ k : Fin (2 * M), cpR ⟨(prev2M k).1 % M, Nat.mod_lt _ (by omega)⟩ * yR (prev2M k) * hFull k := by
    symm
    refine Fintype.sum_equiv ⟨prev2M, next2M, hnext_prev2M, hprev_next2M⟩ _ _ fun k => ?_
    simp [hnext_prev2M]
  have heq : ∑ k : Fin (2 * M),
      (c0R ⟨k.1 % M, Nat.mod_lt _ (by omega)⟩ * yR k -
       cpR ⟨(prev2M k).1 % M, Nat.mod_lt _ (by omega)⟩ * yR (prev2M k) -
       cmR ⟨(next2M k).1 % M, Nat.mod_lt _ (by omega)⟩ * yR (next2M k)) * hFull k =
      ∑ k : Fin (2 * M), yR k *
        (c0R ⟨k.1 % M, Nat.mod_lt _ (by omega)⟩ * hFull k -
         cmR ⟨k.1 % M, Nat.mod_lt _ (by omega)⟩ * hFull (prev2M k) -
         cpR ⟨k.1 % M, Nat.mod_lt _ (by omega)⟩ * hFull (next2M k)) := by
    rw [hsplit, hcm_shift, hcp_shift]
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  have hgoal_eq : (∑ k : Fin (2 * M),
      (c0R ⟨k.1 % M, Nat.mod_lt _ (by omega)⟩ * yR k -
       cpR ⟨(prev2M k).1 % M, Nat.mod_lt _ (by omega)⟩ * yR (prev2M k) -
       cmR ⟨(next2M k).1 % M, Nat.mod_lt _ (by omega)⟩ * yR (next2M k)) *
        (if hk : k.1 < M then supportFn O (uReal ⟨k.1, hk⟩) else supportFn O (-uReal ⟨k.1 - M, by omega⟩))) =
      ∑ k : Fin (2 * M),
      (c0R ⟨k.1 % M, Nat.mod_lt _ (by omega)⟩ * yR k -
       cpR ⟨(prev2M k).1 % M, Nat.mod_lt _ (by omega)⟩ * yR (prev2M k) -
       cmR ⟨(next2M k).1 % M, Nat.mod_lt _ (by omega)⟩ * yR (next2M k)) * hFull k := by
    refine Finset.sum_congr rfl fun k _ => ?_; rw [hhFull_eq]
  exact le_of_eq_of_le (hgoal_eq.trans heq) hnonpos

private lemma evalDualCyclic_split2M {M : Nat} (f : Fin (2 * M) → ℝ) :
    ∑ k : Fin (2 * M), f k = ∑ j : Fin M, (f ⟨j.1, by omega⟩ + f ⟨j.1 + M, by omega⟩) := by
  have hL : ∑ k : Fin (2 * M), f k = ∑ i ∈ Finset.range (2 * M), (if hi : i < 2 * M then f ⟨i, hi⟩ else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if hi : i < 2 * M then f ⟨i, hi⟩ else 0) (2 * M)]
    refine Finset.sum_congr rfl fun k _ => ?_; simp only [k.2, ↓reduceDIte, Fin.eta]
  have hR : ∑ j : Fin M, (f ⟨j.1, by omega⟩ + f ⟨j.1 + M, by omega⟩) =
      ∑ i ∈ Finset.range M, (if hi : i < M then f ⟨i, by omega⟩ + f ⟨i + M, by omega⟩ else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if hi : i < M then f ⟨i, by omega⟩ + f ⟨i + M, by omega⟩ else 0) M]
    refine Finset.sum_congr rfl fun j _ => ?_; simp only [j.2, ↓reduceDIte]
  have hrg : Finset.range (2 * M) = Finset.range (M + M) := by congr 1; omega
  rw [hL, hR, hrg, Finset.sum_range_add]
  have hsplit : ∑ i ∈ Finset.range M, (if hi : i < M then f ⟨i, by omega⟩ + f ⟨i + M, by omega⟩ else 0) =
      (∑ i ∈ Finset.range M, if hi : i < M then f ⟨i, by omega⟩ else 0) +
      (∑ i ∈ Finset.range M, if hi : i < M then f ⟨i + M, by omega⟩ else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h1 : i < M := Finset.mem_range.mp hi
    simp [h1]
  rw [hsplit]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have h1 : i < M := Finset.mem_range.mp hi
    have h2 : i < 2 * M := by omega
    simp [h1, h2]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have h1 : i < M := Finset.mem_range.mp hi
    have hadd : M + i = i + M := Nat.add_comm M i
    have h2' : i + M < 2 * M := by omega
    simp only [h1, hadd, h2', ↓reduceDIte]

private lemma evalDualCyclic_hrPN {M : Nat} (hM2 : 2 ≤ M) (k : Fin (2 * M)) :
    ((k.1 + 2 * M - 1) % (2 * M)) % M = (if k.1 % M = 0 then M - 1 else k.1 % M - 1) ∧
    ((k.1 + 1) % (2 * M)) % M = (k.1 % M + 1) % M := by
  constructor
  · by_cases hk0 : k.1 = 0
    · simp only [hk0, Nat.zero_add, Nat.zero_mod, ↓reduceIte]
      rw [Nat.mod_eq_of_lt (by omega : 2 * M - 1 < 2 * M)]
      have : 2 * M - 1 = (M - 1) + M := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have h1 : (k.1 + 2 * M - 1) % (2 * M) = k.1 - 1 := by
        have : k.1 + 2 * M - 1 = (k.1 - 1) + 2 * M := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      by_cases hkM : k.1 < M
      · rw [Nat.mod_eq_of_lt hkM, Nat.mod_eq_of_lt (by omega)]
        simp [hk0]
      · have hmod : k.1 % M = k.1 - M := by
          have : k.1 = (k.1 - M) + M := by omega
          have hltM : k.1 - M < M := by omega
          calc k.1 % M = ((k.1 - M) + M) % M := by rw [← this]
            _ = (k.1 - M) % M := Nat.add_mod_right _ _
            _ = k.1 - M := Nat.mod_eq_of_lt hltM
        rw [hmod]
        by_cases hkeq : k.1 = M
        · simp [hkeq]
        · have hne : k.1 - M ≠ 0 := by omega
          simp only [hne, ↓reduceIte]
          have : k.1 - 1 = (k.1 - M - 1) + M := by omega
          have hltM : k.1 - M - 1 < M := by omega
          calc (k.1 - 1) % M = ((k.1 - M - 1) + M) % M := by rw [← this]
            _ = (k.1 - M - 1) % M := Nat.add_mod_right _ _
            _ = k.1 - M - 1 := Nat.mod_eq_of_lt hltM
  · by_cases hlast : k.1 + 1 = 2 * M
    · rw [hlast, Nat.mod_self, Nat.zero_mod]
      have hkm : k.1 = (M - 1) + M := by omega
      have hmod : k.1 % M = M - 1 := by
        calc k.1 % M = ((M - 1) + M) % M := by rw [← hkm]
          _ = (M - 1) % M := Nat.add_mod_right _ _
          _ = M - 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have hM1 : M - 1 + 1 = M := by omega
      rw [hM1, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (by omega : k.1 + 1 < 2 * M)]
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private lemma list_cyclic_shifts {α : Type} {M : Nat} (hM2 : 2 ≤ M)
    (l : List α) (hl : l.length = 2 * M)
    {yP0 yN0 : α} {yPr yNr : List α}
    (hyP_eq : l.take M = yP0 :: yPr) (hyN_eq : l.drop M = yN0 :: yNr) :
    let yPos := l.take M
    let yNeg := l.drop M
    let yPrevP := yNeg.getLastD yN0 :: yPos.dropLast
    let yNextP := yPos.tail ++ [yN0]
    let yPrevN := yPos.getLastD yP0 :: yNeg.dropLast
    let yNextN := yNeg.tail ++ [yP0]
    (∀ i : Nat, (hi : i < M) →
      yPrevP[i]'(by simp [yPrevP, yPos, hl]; omega) = l[(i + 2 * M - 1) % (2 * M)]'(by rw [hl]; exact Nat.mod_lt _ (by omega))) ∧
    (∀ i : Nat, (hi : i < M) →
      yNextP[i]'(by simp [yNextP, yPos, hl]; omega) = l[(i + 1) % (2 * M)]'(by rw [hl]; exact Nat.mod_lt _ (by omega))) ∧
    (∀ i : Nat, (hi : i < M) →
      yPrevN[i]'(by simp [yPrevN, yNeg, hl]; omega) = l[(i + M + 2 * M - 1) % (2 * M)]'(by rw [hl]; exact Nat.mod_lt _ (by omega))) ∧
    (∀ i : Nat, (hi : i < M) →
      yNextN[i]'(by simp [yNextN, yNeg, hl]; omega) = l[(i + M + 1) % (2 * M)]'(by rw [hl]; exact Nat.mod_lt _ (by omega))) := by
  have hyPos_len : (l.take M).length = M := by simp [hl]; omega
  have hyNeg_len : (l.drop M).length = M := by simp [hl]; omega
  have hyPLast : (l.take M).getLastD yP0 = l[M - 1]'(by omega) := by
    have h1 : (l.take M).getLastD yP0 = (yP0 :: yPr)[(yP0 :: yPr).length - 1]'(by simp) := by
      rw [hyP_eq]; exact getLastD_cons_eq yP0 yPr
    have hlen : (yP0 :: yPr).length = M := by rw [← hyP_eq]; exact hyPos_len
    have h2 : (yP0 :: yPr)[(yP0 :: yPr).length - 1]'(by simp) = (l.take M)[M - 1]'(by omega) := by
      simp only [hyP_eq, hlen]
    rw [h1, h2, List.getElem_take]
  have hyNLast : (l.drop M).getLastD yN0 = l[2 * M - 1]'(by omega) := by
    have h1 : (l.drop M).getLastD yN0 = (yN0 :: yNr)[(yN0 :: yNr).length - 1]'(by simp) := by
      rw [hyN_eq]; exact getLastD_cons_eq yN0 yNr
    have hlen : (yN0 :: yNr).length = M := by rw [← hyN_eq]; exact hyNeg_len
    have h2 : (yN0 :: yNr)[(yN0 :: yNr).length - 1]'(by simp) = (l.drop M)[M - 1]'(by omega) := by
      simp only [hyN_eq, hlen]
    rw [h1, h2, List.getElem_drop]
    congr 1; omega
  have hyP0_val : yP0 = l[0]'(by omega) := by
    have h1 : (l.take M)[0]'(by omega) = yP0 := by simp [hyP_eq]
    rw [← h1, List.getElem_take]
  have hyN0_val : yN0 = l[M]'(by omega) := by
    have h1 : (l.drop M)[0]'(by omega) = yN0 := by simp [hyN_eq]
    rw [← h1, List.getElem_drop]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero =>
      have hidx : (0 + 2 * M - 1) % (2 * M) = 2 * M - 1 := by
        rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      simp only [List.getElem_cons_zero, hidx, hyNLast]
    | succ i' =>
      have hidx : (i' + 1 + 2 * M - 1) % (2 * M) = i' := by
        have : i' + 1 + 2 * M - 1 = i' + 2 * M := by omega
        rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
      simp only [List.getElem_cons_succ, List.getElem_dropLast, List.getElem_take, hidx]
  · intro i hi
    have hidx : (i + 1) % (2 * M) = i + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [hidx]
    have hlen_t : (l.take M).tail.length = M - 1 := by simp [hyPos_len]
    by_cases hlast : i + 1 < M
    · rw [List.getElem_append_left (by omega)]
      simp only [List.getElem_tail, List.getElem_take]
    · have him : i = M - 1 := by omega
      rw [List.getElem_append_right (by omega)]
      have h0 : i - (l.take M).tail.length = 0 := by omega
      simp only [h0, List.getElem_singleton, hyN0_val]
      congr 1; omega
  · intro i hi
    have hidx : (i + M + 2 * M - 1) % (2 * M) = i + M - 1 := by
      have : i + M + 2 * M - 1 = (i + M - 1) + 2 * M := by omega
      rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
    simp only [hidx]
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, hyPLast]
      congr 1; omega
    | succ i' =>
      simp only [List.getElem_cons_succ, List.getElem_dropLast, List.getElem_drop]
      congr 1; omega
  · intro i hi
    have hlen_t : (l.drop M).tail.length = M - 1 := by simp [hl]; omega
    by_cases hlast : i + 1 < M
    · have hidx : (i + M + 1) % (2 * M) = i + M + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hidx]
      rw [List.getElem_append_left (by omega)]
      simp only [List.getElem_tail, List.getElem_drop]
      congr 1; omega
    · have him : i = M - 1 := by omega
      have hidx : (i + M + 1) % (2 * M) = 0 := by
        have : i + M + 1 = 2 * M := by omega
        rw [this, Nat.mod_self]
      simp only [hidx]
      rw [List.getElem_append_right (by omega)]
      have h0 : i - (l.drop M).tail.length = 0 := by omega
      simp only [h0, List.getElem_singleton, hyP0_val]

private lemma list_rotPrev_at {α : Type} {M : Nat} (hM2 : 2 ≤ M)
    (l : List α) (hl : l.length = M) {a0 : α} {ar : List α} (heq : l = a0 :: ar) :
    ∀ i : Nat, (hi : i < M) →
      (l.getLastD a0 :: l.dropLast)[i]'(by simp [hl]; omega) =
        l[if i = 0 then M - 1 else i - 1]'(by split_ifs <;> omega) := by
  intro i hi
  cases i with
  | zero =>
    simp only [List.getElem_cons_zero, ↓reduceIte]
    have h1 : l.getLastD a0 = (a0 :: ar)[(a0 :: ar).length - 1]'(by simp) := by
      rw [heq]; exact getLastD_cons_eq a0 ar
    have hlen : (a0 :: ar).length = M := by rw [← heq]; exact hl
    rw [h1]; simp only [heq, hlen]
  | succ i' => simp [List.getElem_dropLast]

private lemma list_rotNext_at {α : Type} {M : Nat} (hM2 : 2 ≤ M)
    (l : List α) (hl : l.length = M) {a0 : α} {ar : List α} (heq : l = a0 :: ar) :
    ∀ i : Nat, (hi : i < M) →
      (l.tail ++ [a0])[i]'(by simp [hl]; omega) =
        l[(i + 1) % M]'(by rw [hl]; exact Nat.mod_lt _ (by omega)) := by
  intro i hi
  have hlen_t : l.tail.length = M - 1 := by simp [hl]
  by_cases hlast : i + 1 < M
  · rw [List.getElem_append_left (by omega)]
    simp only [Nat.mod_eq_of_lt hlast, List.getElem_tail]
  · have him : i = M - 1 := by omega
    have hmod0 : (i + 1) % M = 0 := by
      have : i + 1 = M := by omega
      rw [this, Nat.mod_self]
    rw [List.getElem_append_right (by omega)]
    have h0 : i - l.tail.length = 0 := by omega
    have ha0 : a0 = l[0]'(by omega) := by simp [heq]
    simp only [h0, hmod0, List.getElem_singleton, ha0]

private lemma evalDualCyclic_loop_main {O : Set Plane} (hO : IsOrbiform O)
    {M : Nat} (hM2 : 2 ≤ M)
    (uReal : Fin M → Plane) (hunit : ∀ j : Fin M, ‖uReal j‖ = 1)
    {lo hi : List Int} {cm cp c0r cP cN : List Iv} {yL : List Nat}
    {cVals : List (Nat × ℝ)} {c0Iv : Iv} {c0Val : ℝ}
    {yP0 yN0 : Nat} {yPr yNr : List Nat} {cp0 cm0 : Iv} {cpr cmr : List Iv}
    (hlo_len : lo.length = M) (hhi_len : hi.length = M)
    (hcm_len : cm.length = M) (hcp_len : cp.length = M) (hc0_len : c0r.length = M)
    (hcP_len : cP.length = M) (hcN_len : cN.length = M) (hyL_len : yL.length = 2 * M)
    (hyP_eq : yL.take M = yP0 :: yPr) (hyN_eq : yL.drop M = yN0 :: yNr)
    (hcp_eq : cp = cp0 :: cpr) (hcm_eq : cm = cm0 :: cmr)
    (hc0_in : inIv c0Val c0Iv)
    (hcVals_lt : ∀ i : Nat, (hi_i : i < cVals.length) → (cVals[i]'hi_i).1 < 2 * M)
    (hcP_in : ∀ k : Nat, (hk : k < M) →
      inIv (∑ i ∈ Finset.range cVals.length, if hi_i : i < cVals.length then (if (cVals[i]'hi_i).1 = k then (cVals[i]'hi_i).2 else 0) else 0) (cP[k]'(by omega)))
    (hcN_in : ∀ k : Nat, (hk : k < M) →
      inIv (∑ i ∈ Finset.range cVals.length, if hi_i : i < cVals.length then (if (cVals[i]'hi_i).1 = k + M then (cVals[i]'hi_i).2 else 0) else 0) (cN[k]'(by omega)))
    (hbox : ∀ j : Fin M,
      ((lo[j.1]'(by omega) : Int) : ℝ) / (ONE : ℝ) ≤ supportFn O (uReal j) ∧
      supportFn O (uReal j) ≤ ((hi[j.1]'(by omega) : Int) : ℝ) / (ONE : ℝ))
    (htri : ∀ j : Fin M,
      let uPrev : Plane := if j.1 = 0 then -uReal ⟨M - 1, by omega⟩ else uReal ⟨j.1 - 1, by omega⟩
      let uCurr : Plane := uReal j
      let uNext : Plane := if h1 : j.1 + 1 < M then uReal ⟨j.1 + 1, h1⟩ else -uReal ⟨0, by omega⟩
      inIv (cross2 uCurr uNext) (cm[j.1]'(by omega)) ∧
      inIv (cross2 uPrev uCurr) (cp[j.1]'(by omega)) ∧
      inIv (cross2 uPrev uNext) (c0r[j.1]'(by omega)) ∧
      0 < (cm[j.1]'(by omega)).1 ∧ 0 < (cp[j.1]'(by omega)).1 ∧ 0 < (c0r[j.1]'(by omega)).1)
    (hloop_ok : (evalDualCyclic.loop c0Iv.2 lo hi c0r
      (cp.getLastD cp0 :: cp.dropLast) (cm.tail ++ [cm0]) cP cN
      (yL.take M) ((yL.drop M).getLastD yN0 :: (yL.take M).dropLast) ((yL.take M).tail ++ [yN0])
      (yL.drop M) ((yL.take M).getLastD yP0 :: (yL.drop M).dropLast) ((yL.drop M).tail ++ [yP0])).2 = true) :
    let hFull : Fin (2 * M) → ℝ := fun k =>
      if hk : k.1 < M then supportFn O (uReal ⟨k.1, hk⟩) else supportFn O (-uReal ⟨k.1 - M, by omega⟩)
    c0Val + ∑ i ∈ Finset.range cVals.length,
        (if hi_i : i < cVals.length then
          (cVals[i]'hi_i).2 * hFull ⟨(cVals[i]'hi_i).1, hcVals_lt i hi_i⟩
        else 0)
      ≤ ((evalDualCyclic.loop c0Iv.2 lo hi c0r
          (cp.getLastD cp0 :: cp.dropLast) (cm.tail ++ [cm0]) cP cN
          (yL.take M) ((yL.drop M).getLastD yN0 :: (yL.take M).dropLast) ((yL.take M).tail ++ [yN0])
          (yL.drop M) ((yL.take M).getLastD yP0 :: (yL.drop M).dropLast) ((yL.drop M).tail ++ [yP0])).1 : ℝ) / (ONE : ℝ) := by
  have hO1 := one_pos_R
  have hM0 : 0 < M := Nat.lt_of_lt_of_le (by decide) hM2
  have h2M_pos : 0 < 2 * M := by linarith only [hM0]
  have hy_in : ∀ (q : Nat), inIv ((q : ℝ) / (Y_SCALE : ℝ)) (if q == 0 then ZERO_IV else ivRat (Int.ofNat q) Y_SCALE) := by
    intro q
    by_cases hq : q = 0
    · subst hq; simpa using inIv_zero
    · have hbf : (q == 0) = false := beq_false_of_ne hq
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      simpa using inIv_rat (Int.ofNat q) (by unfold Y_SCALE; decide : 0 < Y_SCALE)
  have hy_nn_iv : ∀ (q : Nat), 0 ≤ (if q == 0 then ZERO_IV else ivRat (Int.ofNat q) Y_SCALE).1 := by
    intro q
    by_cases hq : q = 0
    · subst hq; simp [ZERO_IV]
    · have hbf : (q == 0) = false := beq_false_of_ne hq
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      unfold ivRat divFloorNat
      cases h : Int.ofNat q * ONE with
      | ofNat n => exact Int.natCast_nonneg _
      | negSucc n =>
        have hnn : (0 : Int) ≤ Int.ofNat q * ONE :=
          Int.mul_nonneg (Int.natCast_nonneg q) (by unfold ONE; decide)
        omega
  have hshifts := list_cyclic_shifts hM2 yL hyL_len hyP_eq hyN_eq
  have hcpPrev_at := list_rotPrev_at hM2 cp hcp_len hcp_eq
  have hcmNext_at := list_rotNext_at hM2 cm hcm_len hcm_eq
  let hFull : Fin (2 * M) → ℝ := fun k =>
    if hk : k.1 < M then supportFn O (uReal ⟨k.1, hk⟩) else supportFn O (-uReal ⟨k.1 - M, by omega⟩)
  have hcw_full : ∀ j : Fin M, hFull ⟨j.1 + M, by omega⟩ = 1 - hFull ⟨j.1, by omega⟩ := by
    intro j
    have hlt : ¬ (j.1 + M < M) := by omega
    have hsub : j.1 + M - M = j.1 := by omega
    have h1 : hFull ⟨j.1 + M, by omega⟩ = supportFn O (-uReal j) := by dsimp only [hFull]; simp [hlt, hsub]
    have h2 : hFull ⟨j.1, by omega⟩ = supportFn O (uReal j) := by dsimp only [hFull]; simp [j.2]
    rw [h1, h2]; linarith only [hO.constant_width (hunit j)]
  let prev2M : Fin (2 * M) → Fin (2 * M) := fun k => ⟨(k.1 + 2 * M - 1) % (2 * M), Nat.mod_lt _ h2M_pos⟩
  let next2M : Fin (2 * M) → Fin (2 * M) := fun k => ⟨(k.1 + 1) % (2 * M), Nat.mod_lt _ h2M_pos⟩
  let yR : Fin (2 * M) → ℝ := fun k => ((yL[k.1]'(hyL_len.symm ▸ k.2) : Nat) : ℝ) / (Y_SCALE : ℝ)
  let cmR : Fin M → ℝ := fun j =>
    cross2 (uReal j) (if h1 : j.1 + 1 < M then uReal ⟨j.1 + 1, h1⟩ else -uReal ⟨0, hM0⟩)
  let cpR : Fin M → ℝ := fun j =>
    cross2 (if j.1 = 0 then -uReal ⟨M - 1, Nat.sub_lt hM0 Nat.one_pos⟩ else uReal ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩) (uReal j)
  let c0R : Fin M → ℝ := fun j =>
    cross2 (if j.1 = 0 then -uReal ⟨M - 1, Nat.sub_lt hM0 Nat.one_pos⟩ else uReal ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩)
           (if h1 : j.1 + 1 < M then uReal ⟨j.1 + 1, h1⟩ else -uReal ⟨0, hM0⟩)
  let atyR : Fin (2 * M) → ℝ := fun k =>
    c0R ⟨k.1 % M, Nat.mod_lt _ hM0⟩ * yR k -
    cpR ⟨(prev2M k).1 % M, Nat.mod_lt _ hM0⟩ * yR (prev2M k) -
    cmR ⟨(next2M k).1 % M, Nat.mod_lt _ hM0⟩ * yR (next2M k)
  have haty_sum_le : ∑ k : Fin (2 * M), atyR k * hFull k ≤ 0 :=
    evalDualCyclic_haty_le hO hM2 uReal yR (fun k => by dsimp only [yR]; positivity) (fun j =>
      let h := htri j
      ⟨lt_of_lt_of_le (div_pos (by exact_mod_cast h.2.2.2.1) hO1) h.1.1,
       lt_of_lt_of_le (div_pos (by exact_mod_cast h.2.2.2.2.1) hO1) h.2.1.1,
       lt_of_lt_of_le (div_pos (by exact_mod_cast h.2.2.2.2.2) hO1) h.2.2.1.1⟩)
  let cR : Fin (2 * M) → ℝ := fun k =>
    ∑ i ∈ Finset.range cVals.length,
      if hi_i : i < cVals.length then (if (cVals[i]'hi_i).1 = k.1 then (cVals[i]'hi_i).2 else 0) else 0
  have hobj_eq : (∑ i ∈ Finset.range cVals.length,
        if hi_i : i < cVals.length then
          (cVals[i]'hi_i).2 * hFull ⟨(cVals[i]'hi_i).1, hcVals_lt i hi_i⟩
        else 0) =
      ∑ k : Fin (2 * M), cR k * hFull k := by
    simp only [cR, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_lt : i < cVals.length := Finset.mem_range.mp hi
    have hidx_lt : (cVals[i]'hi_lt).1 < 2 * M := hcVals_lt i hi_lt
    simp only [hi_lt, ↓reduceDIte]
    have hsingle : ∀ k : Fin (2 * M),
        (if (cVals[i]'hi_lt).1 = k.1 then (cVals[i]'hi_lt).2 else 0) * hFull k =
        if k = ⟨(cVals[i]'hi_lt).1, hidx_lt⟩ then (cVals[i]'hi_lt).2 * hFull k else 0 := by
      intro k
      by_cases h : k = ⟨(cVals[i]'hi_lt).1, hidx_lt⟩
      · subst h; simp
      · have hne : (cVals[i]'hi_lt).1 ≠ k.1 := fun heq => h (Fin.ext heq.symm)
        simp [h, hne]
    simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  let wPR : Fin M → ℝ := fun j => cR ⟨j.1, by linarith [j.2]⟩ - atyR ⟨j.1, by linarith [j.2]⟩
  let wNR : Fin M → ℝ := fun j => cR ⟨j.1 + M, by linarith [j.2]⟩ - atyR ⟨j.1 + M, by linarith [j.2]⟩
  have hweak : c0Val + ∑ k : Fin (2 * M), cR k * hFull k ≤
      c0Val + ∑ j : Fin M, (wNR j + (wPR j - wNR j) * hFull ⟨j.1, by linarith [j.2]⟩) := by
    have hdiff_ge : ∑ k : Fin (2 * M), cR k * hFull k ≤ ∑ k : Fin (2 * M), (cR k - atyR k) * hFull k := by
      have : ∑ k : Fin (2 * M), (cR k - atyR k) * hFull k =
          (∑ k : Fin (2 * M), cR k * hFull k) - (∑ k : Fin (2 * M), atyR k * hFull k) := by
        simp only [sub_mul, Finset.sum_sub_distrib]
      linarith only [this, haty_sum_le]
    have hpair_eq : ∑ k : Fin (2 * M), (cR k - atyR k) * hFull k =
        ∑ j : Fin M, (wNR j + (wPR j - wNR j) * hFull ⟨j.1, by linarith [j.2]⟩) := by
      rw [evalDualCyclic_split2M]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [wPR, wNR]
      rw [hcw_full j]; ring
    linarith only [hdiff_ge, hpair_eq]
  let hRl : List ℝ := List.ofFn (fun j : Fin M => hFull ⟨j.1, by linarith [j.2]⟩)
  let wPRl : List ℝ := List.ofFn wPR
  let wNRl : List ℝ := List.ofFn wNR
  have hhRl_len : hRl.length = M := List.length_ofFn
  have htake_len : (yL.take M).length = M := by simp [hyL_len]; exact Nat.le_mul_of_pos_left M (by decide)
  have hdrop_len : (yL.drop M).length = M := by rw [List.length_drop, hyL_len, Nat.two_mul, Nat.add_sub_cancel]
  have hcpP_len : (cp.getLastD cp0 :: cp.dropLast).length = M := by
    rw [List.length_cons, List.length_dropLast, hcp_len]; exact Nat.sub_add_cancel hM0
  have hcmN_len : (cm.tail ++ [cm0]).length = M := by
    rw [List.length_append, List.length_tail, hcm_len, List.length_singleton]; exact Nat.sub_add_cancel hM0
  have hyPP_len : ((yL.drop M).getLastD yN0 :: (yL.take M).dropLast).length = M := by
    rw [List.length_cons, List.length_dropLast, htake_len]; exact Nat.sub_add_cancel hM0
  have hyNP_len : ((yL.take M).tail ++ [yN0]).length = M := by
    rw [List.length_append, List.length_tail, htake_len, List.length_singleton]; exact Nat.sub_add_cancel hM0
  have hyPN_len : ((yL.take M).getLastD yP0 :: (yL.drop M).dropLast).length = M := by
    rw [List.length_cons, List.length_dropLast, hdrop_len]; exact Nat.sub_add_cancel hM0
  have hyNN_len : ((yL.drop M).tail ++ [yP0]).length = M := by
    rw [List.length_append, List.length_tail, hdrop_len, List.length_singleton]; exact Nat.sub_add_cancel hM0
  have hloop_res := evalDualCyclic_loop_sound c0Iv.2 c0Val hc0_in.2 lo hi c0r
    (cp.getLastD cp0 :: cp.dropLast) (cm.tail ++ [cm0]) cP cN
    (yL.take M) ((yL.drop M).getLastD yN0 :: (yL.take M).dropLast) ((yL.take M).tail ++ [yN0])
    (yL.drop M) ((yL.take M).getLastD yP0 :: (yL.drop M).dropLast) ((yL.drop M).tail ++ [yP0])
    hRl wPRl wNRl
    (hlo_len.trans hhRl_len.symm) (hhi_len.trans hhRl_len.symm) (hc0_len.trans hhRl_len.symm)
    (hcpP_len.trans hhRl_len.symm) (hcmN_len.trans hhRl_len.symm)
    (hcP_len.trans hhRl_len.symm) (hcN_len.trans hhRl_len.symm)
    (htake_len.trans hhRl_len.symm) (hyPP_len.trans hhRl_len.symm) (hyNP_len.trans hhRl_len.symm)
    (hdrop_len.trans hhRl_len.symm) (hyPN_len.trans hhRl_len.symm) (hyNN_len.trans hhRl_len.symm)
    (List.length_ofFn.trans hhRl_len.symm) (List.length_ofFn.trans hhRl_len.symm)
    (by
      intro i hi
      have hiM : i < M := hhRl_len ▸ hi
      have hi2M : i < 2 * M := by linarith only [hiM, hM0]
      have hiM2M : i + M < 2 * M := by linarith only [hiM]
      have hip_lt : (if i = 0 then M - 1 else i - 1) < M := by
        split_ifs
        · exact Nat.sub_lt hM0 Nat.one_pos
        · exact Nat.lt_of_le_of_lt (Nat.sub_le i 1) hiM
      set j : Fin M := ⟨i, hiM⟩
      set jPrev : Fin M := ⟨if i = 0 then M - 1 else i - 1, hip_lt⟩
      set jNext : Fin M := ⟨(i + 1) % M, Nat.mod_lt _ hM0⟩
      have hj_box := hbox j
      have hh_eq : hRl[i]'hi = supportFn O (uReal j) := by
        simp only [hRl, List.getElem_ofFn, hFull, hiM, ↓reduceDIte]; rfl
      have htri_j := htri j
      have hrP_pos : (prev2M ⟨i, hi2M⟩).1 % M = jPrev.1 := by
        rw [(evalDualCyclic_hrPN hM2 ⟨i, hi2M⟩).1, Nat.mod_eq_of_lt hiM]
      have hrN_pos : (next2M ⟨i, hi2M⟩).1 % M = jNext.1 := by
        rw [(evalDualCyclic_hrPN hM2 ⟨i, hi2M⟩).2, Nat.mod_eq_of_lt hiM]
      have hrP_neg : (prev2M ⟨i + M, hiM2M⟩).1 % M = jPrev.1 := by
        rw [(evalDualCyclic_hrPN hM2 ⟨i + M, hiM2M⟩).1, Nat.add_mod_right, Nat.mod_eq_of_lt hiM]
      have hrN_neg : (next2M ⟨i + M, hiM2M⟩).1 % M = jNext.1 := by
        rw [(evalDualCyclic_hrPN hM2 ⟨i + M, hiM2M⟩).2, Nat.add_mod_right, Nat.mod_eq_of_lt hiM]
      have hcp_in : inIv (cpR jPrev) ((cp.getLastD cp0 :: cp.dropLast)[i]'(hcpP_len.symm ▸ hiM)) := by
        rw [hcpPrev_at i hiM]; exact (htri jPrev).2.1
      have hcm_in : inIv (cmR jNext) ((cm.tail ++ [cm0])[i]'(hcmN_len.symm ▸ hiM)) := by
        rw [hcmNext_at i hiM]; exact (htri jNext).1
      have hmod_i : i % M = i := Nat.mod_eq_of_lt hiM
      have hmod_iM : (i + M) % M = i := by rw [Nat.add_mod_right, hmod_i]
      have hatyP_in : inIv (atyR ⟨i, hi2M⟩)
          (ivSub (ivSub (ivMulPos (c0r[i]'(hc0_len.symm ▸ hiM)) (if (yL.take M)[i]'(htake_len.symm ▸ hiM) == 0 then ZERO_IV else ivRat (Int.ofNat ((yL.take M)[i]'(htake_len.symm ▸ hiM))) Y_SCALE))
                        (ivMulPos ((cp.getLastD cp0 :: cp.dropLast)[i]'(hcpP_len.symm ▸ hiM)) (if ((yL.drop M).getLastD yN0 :: (yL.take M).dropLast)[i]'(hyPP_len.symm ▸ hiM) == 0 then ZERO_IV else ivRat (Int.ofNat (((yL.drop M).getLastD yN0 :: (yL.take M).dropLast)[i]'(hyPP_len.symm ▸ hiM))) Y_SCALE)))
                 (ivMulPos ((cm.tail ++ [cm0])[i]'(hcmN_len.symm ▸ hiM)) (if ((yL.take M).tail ++ [yN0])[i]'(hyNP_len.symm ▸ hiM) == 0 then ZERO_IV else ivRat (Int.ofNat (((yL.take M).tail ++ [yN0])[i]'(hyNP_len.symm ▸ hiM))) Y_SCALE))) := by
        have h1 : (yL.take M)[i]'(htake_len.symm ▸ hiM) = yL[i]'(hyL_len.symm ▸ hi2M) := List.getElem_take
        have h2 := hshifts.1 i hiM
        have h3 := hshifts.2.1 i hiM
        dsimp only [atyR]
        have hr0 : (⟨i % M, Nat.mod_lt _ hM0⟩ : Fin M) = j := Fin.ext hmod_i
        have hr1 : (⟨(prev2M ⟨i, hi2M⟩).1 % M, Nat.mod_lt _ hM0⟩ : Fin M) = jPrev := Fin.ext hrP_pos
        have hr2 : (⟨(next2M ⟨i, hi2M⟩).1 % M, Nat.mod_lt _ hM0⟩ : Fin M) = jNext := Fin.ext hrN_pos
        rw [hr0, hr1, hr2]
        refine inIv_sub (inIv_sub (inIv_mulPos htri_j.2.2.1 (by rw [h1]; exact hy_in _) (hy_nn_iv _))
                                  (inIv_mulPos hcp_in (by rw [h2]; exact hy_in _) (hy_nn_iv _)))
                        (inIv_mulPos hcm_in (by rw [h3]; exact hy_in _) (hy_nn_iv _))
      have hatyN_in : inIv (atyR ⟨i + M, hiM2M⟩)
          (ivSub (ivSub (ivMulPos (c0r[i]'(hc0_len.symm ▸ hiM)) (if (yL.drop M)[i]'(hdrop_len.symm ▸ hiM) == 0 then ZERO_IV else ivRat (Int.ofNat ((yL.drop M)[i]'(hdrop_len.symm ▸ hiM))) Y_SCALE))
                        (ivMulPos ((cp.getLastD cp0 :: cp.dropLast)[i]'(hcpP_len.symm ▸ hiM)) (if ((yL.take M).getLastD yP0 :: (yL.drop M).dropLast)[i]'(hyPN_len.symm ▸ hiM) == 0 then ZERO_IV else ivRat (Int.ofNat (((yL.take M).getLastD yP0 :: (yL.drop M).dropLast)[i]'(hyPN_len.symm ▸ hiM))) Y_SCALE)))
                 (ivMulPos ((cm.tail ++ [cm0])[i]'(hcmN_len.symm ▸ hiM)) (if ((yL.drop M).tail ++ [yP0])[i]'(hyNN_len.symm ▸ hiM) == 0 then ZERO_IV else ivRat (Int.ofNat (((yL.drop M).tail ++ [yP0])[i]'(hyNN_len.symm ▸ hiM))) Y_SCALE))) := by
        have h1 : (yL.drop M)[i]'(hdrop_len.symm ▸ hiM) = yL[i + M]'(hyL_len.symm ▸ hiM2M) := by
          rw [List.getElem_drop]; congr 1; exact Nat.add_comm M i
        have h2 := hshifts.2.2.1 i hiM
        have h3 := hshifts.2.2.2 i hiM
        dsimp only [atyR]
        have hr0 : (⟨(i + M) % M, Nat.mod_lt _ hM0⟩ : Fin M) = j := Fin.ext hmod_iM
        have hr1 : (⟨(prev2M ⟨i + M, hiM2M⟩).1 % M, Nat.mod_lt _ hM0⟩ : Fin M) = jPrev := Fin.ext hrP_neg
        have hr2 : (⟨(next2M ⟨i + M, hiM2M⟩).1 % M, Nat.mod_lt _ hM0⟩ : Fin M) = jNext := Fin.ext hrN_neg
        rw [hr0, hr1, hr2]
        refine inIv_sub (inIv_sub (inIv_mulPos htri_j.2.2.1 (by rw [h1]; exact hy_in _) (hy_nn_iv _))
                                  (inIv_mulPos hcp_in (by rw [h2]; exact hy_in _) (hy_nn_iv _)))
                        (inIv_mulPos hcm_in (by rw [h3]; exact hy_in _) (hy_nn_iv _))
      refine ⟨by rw [hh_eq]; exact hj_box.1, by rw [hh_eq]; exact hj_box.2, ?_, ?_⟩
      · simpa only [wPRl, List.getElem_ofFn, wPR] using inIv_sub (hcP_in i hiM) hatyP_in
      · simpa only [wNRl, List.getElem_ofFn, wNR] using inIv_sub (hcN_in i hiM) hatyN_in)
    hloop_ok
  have hsum_fn : (∑ j : Fin M, (wNR j + (wPR j - wNR j) * hFull ⟨j.1, by linarith [j.2]⟩)) =
      ∑ i ∈ Finset.range hRl.length,
        (if hi : i < hRl.length then
          wNRl[i]'(by simp [wNRl, hRl] at hi ⊢; exact hi) +
            (wPRl[i]'(by simp [wPRl, hRl] at hi ⊢; exact hi) - wNRl[i]'(by simp [wNRl, hRl] at hi ⊢; exact hi)) * hRl[i]'hi
        else 0) := by
    have hL : ∑ j : Fin M, (wNR j + (wPR j - wNR j) * hFull ⟨j.1, by linarith [j.2]⟩) =
        ∑ i ∈ Finset.range M,
          (if hi : i < M then wNR ⟨i, hi⟩ + (wPR ⟨i, hi⟩ - wNR ⟨i, hi⟩) * hFull ⟨i, by linarith only [hi, hM0]⟩ else 0) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => if hi : i < M then wNR ⟨i, hi⟩ + (wPR ⟨i, hi⟩ - wNR ⟨i, hi⟩) * hFull ⟨i, by linarith only [hi, hM0]⟩ else 0) M]
      refine Finset.sum_congr rfl fun j _ => ?_; simp only [j.2, ↓reduceDIte, Fin.eta]
    have hrg : Finset.range M = Finset.range hRl.length := congrArg Finset.range hhRl_len.symm
    rw [hL, hrg]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hihR : i < hRl.length := Finset.mem_range.mp hi
    have hiM : i < M := hhRl_len ▸ hihR
    simp [hiM, hRl, wPRl, wNRl]
  dsimp only
  rw [hobj_eq]
  have hstep1 : c0Val + ∑ k : Fin (2 * M), cR k * hFull k ≤
      c0Val + ∑ i ∈ Finset.range hRl.length,
        (if hi : i < hRl.length then
          wNRl[i]'(by simp [wNRl, hRl] at hi ⊢; exact hi) +
            (wPRl[i]'(by simp [wPRl, hRl] at hi ⊢; exact hi) - wNRl[i]'(by simp [wNRl, hRl] at hi ⊢; exact hi)) * hRl[i]'hi
        else 0) := by
    rw [← hsum_fn]; exact hweak
  exact le_trans hstep1 hloop_res

theorem evalDualCyclic_sound {O : Set Plane} (hO : IsOrbiform O)
    {M : Nat} (hM2 : 2 ≤ M)
    (uReal : Fin M → Plane) (hunit : ∀ j : Fin M, ‖uReal j‖ = 1)
    {lo hi : List Int} {cm cp c0r : List Iv}
    {cTerms : List (Nat × Iv)} {cVals : List (Nat × ℝ)}
    {c0Iv : Iv} {c0Val : ℝ} {sparseY : List (Nat × Nat)}
    (hlo_len : lo.length = M) (hhi_len : hi.length = M)
    (hcm_len : cm.length = M) (hcp_len : cp.length = M) (hc0_len : c0r.length = M)
    (hc0_in : inIv c0Val c0Iv)
    (hct_len : cTerms.length = cVals.length)
    (hct_match : ∀ i : Nat, (hi_i : i < cTerms.length) →
      (cTerms[i]'hi_i).1 = (cVals[i]'(by omega)).1 ∧
      (cVals[i]'(by omega)).1 < 2 * M ∧
      inIv (cVals[i]'(by omega)).2 (cTerms[i]'hi_i).2)
    (hbox : ∀ j : Fin M,
      ((lo[j.1]'(by omega) : Int) : ℝ) / (ONE : ℝ) ≤ supportFn O (uReal j) ∧
      supportFn O (uReal j) ≤ ((hi[j.1]'(by omega) : Int) : ℝ) / (ONE : ℝ))
    (htri : ∀ j : Fin M,
      let uPrev : Plane := if j.1 = 0 then -uReal ⟨M - 1, by omega⟩ else uReal ⟨j.1 - 1, by omega⟩
      let uCurr : Plane := uReal j
      let uNext : Plane := if h1 : j.1 + 1 < M then uReal ⟨j.1 + 1, h1⟩ else -uReal ⟨0, by omega⟩
      inIv (cross2 uCurr uNext) (cm[j.1]'(by omega)) ∧
      inIv (cross2 uPrev uCurr) (cp[j.1]'(by omega)) ∧
      inIv (cross2 uPrev uNext) (c0r[j.1]'(by omega)) ∧
      0 < (cm[j.1]'(by omega)).1 ∧ 0 < (cp[j.1]'(by omega)).1 ∧ 0 < (c0r[j.1]'(by omega)).1)
    (hok : (evalDualCyclic M lo hi cm cp c0r cTerms c0Iv sparseY).2 = true) :
    let hFull : Fin (2 * M) → ℝ := fun k =>
      if hk : k.1 < M then supportFn O (uReal ⟨k.1, hk⟩) else supportFn O (-uReal ⟨k.1 - M, by omega⟩)
    c0Val + ∑ i ∈ Finset.range cVals.length,
        (if hi_i : i < cVals.length then
          (cVals[i]'hi_i).2 * hFull ⟨(cVals[i]'hi_i).1, by have := (hct_match i (by omega)).2.1; exact this⟩
        else 0)
      ≤ ((evalDualCyclic M lo hi cm cp c0r cTerms c0Iv sparseY).1 : ℝ) / (ONE : ℝ) := by
  have hyExp_ok : (expandSparseNat (2 * M) sparseY).2 = true := by
    by_contra h
    have hbf : (expandSparseNat (2 * M) sparseY).2 = false := Bool.eq_false_iff.mpr h
    unfold evalDualCyclic at hok; simp [hbf] at hok
  have hyL_len : (expandSparseNat (2 * M) sparseY).1.length = 2 * M := expandSparseNat_length hyExp_ok
  have hyPos_len : ((expandSparseNat (2 * M) sparseY).1.take M).length = M := by simp [hyL_len]; omega
  have hyNeg_len : ((expandSparseNat (2 * M) sparseY).1.drop M).length = M := by simp [hyL_len]; omega
  obtain ⟨yP0, yPr, hyP_eq⟩ : ∃ a l, (expandSparseNat (2 * M) sparseY).1.take M = a :: l := by
    cases h : (expandSparseNat (2 * M) sparseY).1.take M with
    | nil => simp [h] at hyPos_len; omega
    | cons a l => exact ⟨a, l, rfl⟩
  obtain ⟨yN0, yNr, hyN_eq⟩ : ∃ a l, (expandSparseNat (2 * M) sparseY).1.drop M = a :: l := by
    cases h : (expandSparseNat (2 * M) sparseY).1.drop M with
    | nil => simp [h] at hyNeg_len; omega
    | cons a l => exact ⟨a, l, rfl⟩
  obtain ⟨cp0, cpr, hcp_eq⟩ : ∃ a l, cp = a :: l := by
    cases h : cp with | nil => simp [h] at hcp_len; omega | cons a l => exact ⟨a, l, rfl⟩
  obtain ⟨cm0, cmr, hcm_eq⟩ : ∃ a l, cm = a :: l := by
    cases h : cm with | nil => simp [h] at hcm_len; omega | cons a l => exact ⟨a, l, rfl⟩
  have heval_eq : evalDualCyclic M lo hi cm cp c0r cTerms c0Iv sparseY =
      evalDualCyclic.loop c0Iv.2 lo hi c0r
        (cp.getLastD cp0 :: cp.dropLast) (cm.tail ++ [cm0])
        (buildDenseC M cTerms).1 (buildDenseC M cTerms).2
        ((expandSparseNat (2 * M) sparseY).1.take M)
        (((expandSparseNat (2 * M) sparseY).1.drop M).getLastD yN0 :: ((expandSparseNat (2 * M) sparseY).1.take M).dropLast)
        (((expandSparseNat (2 * M) sparseY).1.take M).tail ++ [yN0])
        ((expandSparseNat (2 * M) sparseY).1.drop M)
        (((expandSparseNat (2 * M) sparseY).1.take M).getLastD yP0 :: ((expandSparseNat (2 * M) sparseY).1.drop M).dropLast)
        (((expandSparseNat (2 * M) sparseY).1.drop M).tail ++ [yP0]) := by
    unfold evalDualCyclic
    dsimp only
    have h1 : (!(expandSparseNat (2 * M) sparseY).2) = false := by simp [hyExp_ok]
    rw [h1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hyP_eq, hyN_eq, hcp_eq, hcm_eq]
  have hloop_ok : (evalDualCyclic.loop c0Iv.2 lo hi c0r
        (cp.getLastD cp0 :: cp.dropLast) (cm.tail ++ [cm0])
        (buildDenseC M cTerms).1 (buildDenseC M cTerms).2
        ((expandSparseNat (2 * M) sparseY).1.take M)
        (((expandSparseNat (2 * M) sparseY).1.drop M).getLastD yN0 :: ((expandSparseNat (2 * M) sparseY).1.take M).dropLast)
        (((expandSparseNat (2 * M) sparseY).1.take M).tail ++ [yN0])
        ((expandSparseNat (2 * M) sparseY).1.drop M)
        (((expandSparseNat (2 * M) sparseY).1.take M).getLastD yP0 :: ((expandSparseNat (2 * M) sparseY).1.drop M).dropLast)
        (((expandSparseNat (2 * M) sparseY).1.drop M).tail ++ [yP0])).2 = true := by
    rwa [← heval_eq]
  have hcPair_len := buildDenseC_length M cTerms
  have hcPair := buildDenseC_sound M cTerms cVals hct_len (fun i hi => ⟨(hct_match i hi).1, (hct_match i hi).2.2⟩)
  dsimp only
  rw [heval_eq]
  exact evalDualCyclic_loop_main hO hM2 uReal hunit hlo_len hhi_len hcm_len hcp_len hc0_len
    hcPair_len.1 hcPair_len.2 hyL_len hyP_eq hyN_eq hcp_eq hcm_eq hc0_in
    (fun i hi => (hct_match i (by omega)).2.1) hcPair.1 hcPair.2 hbox htri hloop_ok

end C13b
