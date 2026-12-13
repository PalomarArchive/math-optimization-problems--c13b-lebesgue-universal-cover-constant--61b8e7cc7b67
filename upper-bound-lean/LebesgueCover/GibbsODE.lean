module

public import LebesgueCover.GibbsBase
public import LebesgueCover.Data.CoreData
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt


@[expose] public section

open Set Real Complex Metric
open scoped ENNReal

namespace C13b


lemma L_real_on_CD (s : ℝ) : dot2 nCD_R (L_real s) = 1 / 2 := by
  unfold dot2 nCD_R L_real unitVec
  have hc : Real.cos (-Real.pi / 3) = 1 / 2 := by
    rw [show -Real.pi / 3 = -(Real.pi / 3) by ring, Real.cos_neg, Real.cos_pi_div_three]
  have hs : Real.sin (-Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    rw [show -Real.pi / 3 = -(Real.pi / 3) by ring, Real.sin_neg, Real.sin_pi_div_three]
  rw [hc, hs]
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hs3]; ring

lemma L_real_re_eq (s : ℝ) : (L_real s).re = -(1 / 2 : ℝ) + Real.cos (-(Real.pi / 6) - s) := rfl

lemma hasDerivAt_L_real (s : ℝ) :
    HasDerivAt (fun u => (L_real u).re) (Real.sin (-(Real.pi / 6) - s)) s ∧
    HasDerivAt (fun u => (L_real u).im) (Real.sin (-(Real.pi / 6) - s) / Real.sqrt 3) s := by
  have h1 : HasDerivAt (fun u => -(Real.pi / 6) - u) (-1) s := by
    convert (hasDerivAt_const s (-(Real.pi / 6))).sub (hasDerivAt_id s) using 1
    · funext u; rfl
    · ring
  have hcos : HasDerivAt (fun u => Real.cos (-(Real.pi / 6) - u))
      (-Real.sin (-(Real.pi / 6) - s) * (-1)) s := (Real.hasDerivAt_cos _).comp s h1
  have hre : HasDerivAt (fun u => (L_real u).re) (Real.sin (-(Real.pi / 6) - s)) s := by
    convert (hasDerivAt_const s (-(1 / 2 : ℝ))).add hcos using 1
    · funext u; rfl
    · ring
  have him : HasDerivAt (fun u => (L_real u).im) (Real.sin (-(Real.pi / 6) - s) / Real.sqrt 3) s := by
    convert (hre.sub_const (1 : ℝ)).div_const (Real.sqrt 3) using 1
    funext u; rfl
  exact ⟨hre, him⟩

noncomputable def refl60 (p : Plane) : Plane := reflIso (Real.pi / 3) p

lemma refl60_re_im (p : Plane) :
    (refl60 p).re = -(p.re / 2) + (Real.sqrt 3 / 2) * p.im ∧
    (refl60 p).im = (Real.sqrt 3 / 2) * p.re + p.im / 2 := by
  have hc : Real.cos (2 * (Real.pi / 3)) = -(1 / 2 : ℝ) := by
    rw [show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hs : Real.sin (2 * (Real.pi / 3)) = Real.sqrt 3 / 2 := by
    rw [show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  constructor
  · unfold refl60; rw [reflIso_apply]
    simp only [Complex.mul_re, unitVec_re, unitVec_im, Complex.conj_re, Complex.conj_im, hc, hs]; ring
  · unfold refl60; rw [reflIso_apply]
    simp only [Complex.mul_im, unitVec_re, unitVec_im, Complex.conj_re, Complex.conj_im, hc, hs]; ring

lemma refl60_add (a b : Plane) : refl60 (a + b) = refl60 a + refl60 b := by
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, (refl60_re_im _).1, (refl60_re_im _).2] <;> ring

lemma refl60_smul (c : ℝ) (a : Plane) : refl60 (c • a) = c • refl60 a := by
  apply Complex.ext <;> simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, (refl60_re_im _).1, (refl60_re_im _).2] <;> ring

lemma dot2_refl60 (u z : Plane) : dot2 u (refl60 z) = dot2 (refl60 u) z := by
  unfold dot2; rw [(refl60_re_im z).1, (refl60_re_im z).2, (refl60_re_im u).1, (refl60_re_im u).2]; ring

lemma refl60_invol (p : Plane) : refl60 (refl60 p) = p := by
  have hs3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · rw [(refl60_re_im _).1, (refl60_re_im _).1, (refl60_re_im _).2]; ring_nf; rw [hs3sq]; ring
  · rw [(refl60_re_im _).2, (refl60_re_im _).1, (refl60_re_im _).2]; ring_nf; rw [hs3sq]; ring

lemma refl60_isometry (a b : Plane) : ‖refl60 a - refl60 b‖ = ‖a - b‖ := by
  unfold refl60
  simpa [dist_eq_norm] using (reflIso (Real.pi / 3)).isometry.dist_eq a b

lemma inVec2_v2Refl60 {p : Plane} {a : Vec2Iv} (hp : inVec2 p a) :
    inVec2 (refl60 p) (v2Refl60 a) := inVec2_refl60 hp


private lemma monoOn_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hnn : ∀ x ∈ Ioo a b, 0 ≤ f' x) :
    MonotoneOn f (Icc a b) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_refl _
  · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun u hu => (hd u ⟨le_trans hx.1 hu.1, le_trans hu.2 hy.2⟩).continuousAt.continuousWithinAt)
      (fun u hu => hd u ⟨le_trans hx.1 hu.1.le, le_trans hu.2.le hy.2⟩)
    have hnn_c := hnn c ⟨lt_of_le_of_lt hx.1 hc.1, lt_of_lt_of_le hc.2 hy.2⟩
    have hpos : 0 < y - x := sub_pos.mpr hlt
    have hmul : f y - f x = f' c * (y - x) := ((eq_div_iff hpos.ne').mp hsl).symm
    nlinarith only [hmul, hnn_c, hpos]

private lemma antiOn_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hnp : ∀ x ∈ Ioo a b, f' x ≤ 0) :
    AntitoneOn f (Icc a b) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_refl _
  · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun u hu => (hd u ⟨le_trans hx.1 hu.1, le_trans hu.2 hy.2⟩).continuousAt.continuousWithinAt)
      (fun u hu => hd u ⟨le_trans hx.1 hu.1.le, le_trans hu.2.le hy.2⟩)
    have hnp_c := hnp c ⟨lt_of_le_of_lt hx.1 hc.1, lt_of_lt_of_le hc.2 hy.2⟩
    have hpos : 0 < y - x := sub_pos.mpr hlt
    have hmul : f y - f x = f' c * (y - x) := ((eq_div_iff hpos.ne').mp hsl).symm
    nlinarith only [hmul, hnp_c, hpos]

private lemma strictMonoOn_of_hasDerivAt_pos {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hp : ∀ x ∈ Ioo a b, 0 < f' x) :
    StrictMonoOn f (Icc a b) := by
  intro x hx y hy hlt
  obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope f f' hlt
    (fun u hu => (hd u ⟨le_trans hx.1 hu.1, le_trans hu.2 hy.2⟩).continuousAt.continuousWithinAt)
    (fun u hu => hd u ⟨le_trans hx.1 hu.1.le, le_trans hu.2.le hy.2⟩)
  have hp_c := hp c ⟨lt_of_le_of_lt hx.1 hc.1, lt_of_lt_of_le hc.2 hy.2⟩
  have hpos : 0 < y - x := sub_pos.mpr hlt
  have hmul : f y - f x = f' c * (y - x) := ((eq_div_iff hpos.ne').mp hsl).symm
  nlinarith only [hmul, hp_c, hpos]

private lemma strictAntiOn_of_hasDerivAt_neg {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hn : ∀ x ∈ Ioo a b, f' x < 0) :
    StrictAntiOn f (Icc a b) := by
  intro x hx y hy hlt
  obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope f f' hlt
    (fun u hu => (hd u ⟨le_trans hx.1 hu.1, le_trans hu.2 hy.2⟩).continuousAt.continuousWithinAt)
    (fun u hu => hd u ⟨le_trans hx.1 hu.1.le, le_trans hu.2.le hy.2⟩)
  have hn_c := hn c ⟨lt_of_le_of_lt hx.1 hc.1, lt_of_lt_of_le hc.2 hy.2⟩
  have hpos : 0 < y - x := sub_pos.mpr hlt
  have hmul : f y - f x = f' c * (y - x) := ((eq_div_iff hpos.ne').mp hsl).symm
  nlinarith only [hmul, hn_c, hpos]

private lemma hasDerivAt_dot2_const {f : ℝ → Plane} {dx dy t : ℝ} (w : Plane)
    (hx : HasDerivAt (fun u => (f u).re) dx t) (hy : HasDerivAt (fun u => (f u).im) dy t) :
    HasDerivAt (fun u => dot2 w (f u)) (dot2 w ⟨dx, dy⟩) t := by
  convert (hx.const_mul w.re).add (hy.const_mul w.im) using 1
  · funext u; rfl
  · unfold dot2; ring

private lemma hasDerivAt_dot2_right {f : ℝ → Plane} {dx dy t : ℝ} (w : Plane)
    (hx : HasDerivAt (fun u => (f u).re) dx t) (hy : HasDerivAt (fun u => (f u).im) dy t) :
    HasDerivAt (fun u => dot2 (f u) w) (dot2 ⟨dx, dy⟩ w) t := by
  convert (hx.mul_const w.re).add (hy.mul_const w.im) using 1
  · funext u; rfl
  · unfold dot2; ring

private lemma hasDerivAt_cross2_sub_const {f : ℝ → Plane} {dx dy t : ℝ} (w c : Plane)
    (hx : HasDerivAt (fun u => (f u).re) dx t) (hy : HasDerivAt (fun u => (f u).im) dy t) :
    HasDerivAt (fun u => cross2 w (f u - c)) (cross2 w ⟨dx, dy⟩) t := by
  convert ((hy.sub_const c.im).const_mul w.re).sub ((hx.sub_const c.re).const_mul w.im) using 1
  · funext u; unfold cross2; simp only [Complex.sub_re, Complex.sub_im]; rfl
  · unfold cross2; ring

noncomputable def dL_real (s : ℝ) : Plane :=
  ⟨Real.sin (-(Real.pi / 6) - s), Real.sin (-(Real.pi / 6) - s) / Real.sqrt 3⟩

lemma dL_real_eq_smul_uDC (s : ℝ) :
    dL_real s = ((2 / Real.sqrt 3) * Real.sin (-(Real.pi / 6) - s)) • uDC_R := by
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  apply Complex.ext
  · simp only [dL_real, uDC_R, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    field_simp [hs3]; ring
  · simp only [dL_real, uDC_R, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    field_simp [hs3]; ring

lemma refl60_Mmid : refl60 Mmid_R = Mmid_R := by
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · rw [(refl60_re_im _).1]; unfold Mmid_R D1_R E1_R
    simp only [Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_re, Complex.add_im]
    field_simp [hs3]; nlinarith only [hs3sq]
  · rw [(refl60_re_im _).2]; unfold Mmid_R D1_R E1_R
    simp only [Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_re, Complex.add_im]
    field_simp [hs3]; nlinarith only [hs3sq]

lemma refl60_uME : refl60 uME_R = -uME_R := by
  have hs3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · rw [(refl60_re_im _).1]; unfold uME_R; simp only [Complex.neg_re]; nlinarith only [hs3sq]
  · rw [(refl60_re_im _).2]; unfold uME_R; simp only [Complex.neg_im]; nlinarith only [hs3sq]

lemma refl60_N_real (t : ℝ) : refl60 (N_real t) = N_real (-t) := by
  unfold N_real
  rw [refl60_add, refl60_smul, refl60_Mmid, refl60_uME, smul_neg, neg_smul]

lemma refl60_L_dist_one (s : ℝ) : ‖L_real s - refl60 (L_real (-s))‖ = 1 := by
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set xL := -(1 / 2 : ℝ) + Real.cos (-(Real.pi / 6) - s)
  set xR := -(1 / 2 : ℝ) + Real.cos (-(Real.pi / 6) - (-s))
  have hre_ref : (refl60 (L_real (-s))).re = -(1 / 2 : ℝ) := by
    rw [(refl60_re_im _).1]; unfold L_real; dsimp only
    field_simp [hs3]; nlinarith only [hs3sq]
  have him_ref : (refl60 (L_real (-s))).im = (4 * xR - 1) / (2 * Real.sqrt 3) := by
    rw [(refl60_re_im _).2]; unfold L_real; dsimp only [xR]
    field_simp [hs3]; ring_nf; rw [hs3sq]; ring
  have hdx : (L_real s - refl60 (L_real (-s))).re = Real.cos (Real.pi / 6 + s) := by
    rw [Complex.sub_re, hre_ref]; unfold L_real; dsimp only
    have h1 : -(Real.pi / 6) - s = -(Real.pi / 6 + s) := by ring
    rw [h1, Real.cos_neg]; ring
  have hdy : (L_real s - refl60 (L_real (-s))).im = -Real.sin (Real.pi / 6 + s) := by
    rw [Complex.sub_im, him_ref]; unfold L_real; dsimp only
    have h1 : -(Real.pi / 6) - s = -(Real.pi / 6 + s) := by ring
    have h2 : -(Real.pi / 6) - (-s) = -(Real.pi / 6 - s) := by ring
    have hc1 : Real.cos (-(Real.pi / 6) - s) = Real.sqrt 3 / 2 * Real.cos s - 1 / 2 * Real.sin s := by
      rw [h1, Real.cos_neg, Real.cos_add, Real.cos_pi_div_six, Real.sin_pi_div_six]
    have hc2 : Real.cos (-(Real.pi / 6) - (-s)) = Real.sqrt 3 / 2 * Real.cos s + 1 / 2 * Real.sin s := by
      rw [h2, Real.cos_neg, Real.cos_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]
    have hs1 : Real.sin (Real.pi / 6 + s) = 1 / 2 * Real.cos s + Real.sqrt 3 / 2 * Real.sin s := by
      rw [Real.sin_add, Real.sin_pi_div_six, Real.cos_pi_div_six]
    dsimp only [xR]
    rw [hc1, hc2, hs1]
    field_simp [hs3]; ring_nf; rw [hs3sq]; ring
  have hsq : ‖L_real s - refl60 (L_real (-s))‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hdx, hdy]
    have := Real.cos_sq_add_sin_sq (Real.pi / 6 + s)
    nlinarith only [this]
  nlinarith only [hsq, norm_nonneg (L_real s - refl60 (L_real (-s)))]

private lemma stage1_ok_parts :
    ((X_iv ZERO_IV ZERO_IV).2 = true ∧ (X_iv thIv tauIv).2 = true ∧
     (X_iv (ivNeg sQLIv) (ivNeg tQLIv)).2 = true ∧ (X_iv (ivNeg thIv) (ivNeg tTahIv)).2 = true) ∧
    ((L_iv (-thIv.1, -thIv.1)).2 = true ∧ (L_iv (-thIv.2, -thIv.2)).2 = true ∧
     ivLt (L_iv (-thIv.1, -thIv.1)).1.1 GIv.1 = true ∧
     ivGt (L_iv (-thIv.2, -thIv.2)).1.1 GIv.1 = true) ∧
    ((v2Dot (v2Sub X00Iv LthIv) (v2Sub X00Iv LthIv)).1 > ONE ∧
     ivGt (v2Dot NSTAR_IV X00Iv) CSTAR_IV = true ∧
     lamQRIv.1 > 0 ∧ lamQRIv.2 < ONE) ∧
    ((L_iv (sQLIv.1, sQLIv.1)).2 = true ∧ (L_iv (sQLIv.2, sQLIv.2)).2 = true ∧
     (v2Dist2 (v2Add X00Iv (v2Scale lamQLIv vXTIv)) (L_iv (sQLIv.1, sQLIv.1)).1).2 < ONE ∧
     (v2Dist2 (v2Add X00Iv (v2Scale lamQLIv vXTIv)) (L_iv (sQLIv.2, sQLIv.2)).1).1 > ONE ∧
     (v2Dist2 (v2Add X00Iv (v2Scale lamQLIv vXTIv)) (N_iv (tQLIv.1, tQLIv.1))).1 > ONE ∧
     (v2Dist2 (v2Add X00Iv (v2Scale lamQLIv vXTIv)) (N_iv (tQLIv.2, tQLIv.2))).2 < ONE ∧
     (v2Dot NSTAR_IV QLIv).1 ≤ CSTAR_IV.2 ∧ (v2Dot NSTAR_IV QLIv).2 ≥ CSTAR_IV.1 ∧
     (v2Dist2 TahIv (N_iv (tTahIv.1, tTahIv.1))).1 > ONE ∧
     (v2Dist2 TahIv (N_iv (tTahIv.2, tTahIv.2))).2 < ONE) := by
  have h := stage1_ok; unfold checkStage1 at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hi := h.1.1.1.1.1.1.2
  have hth := h.1.1.1.1.1.2
  have htah := h.1.1.1.1.2
  have hql := h.1.1.1.2
  exact ⟨⟨hi.1.1.1.2, hi.1.1.2, hi.1.2, hi.2⟩,
         ⟨hth.1.1.1, hth.1.1.2, hth.1.2, hth.2⟩,
         ⟨htah.1.1, htah.1.2, htah.2.1, htah.2.2⟩,
         ⟨hql.1.1.1.1.1, hql.1.1.1.1.2,
          hql.1.1.1.2.1, hql.1.1.1.2.2,
          hql.1.1.2.1, hql.1.1.2.2,
          hql.1.2.1, hql.1.2.2,
          hql.2.1, hql.2.2⟩⟩

lemma inIv_th : inIv th_R thIv := by
  have hO := one_pos_R
  have hp := stage1_ok_parts.2.1
  set a : ℝ := (thIv.1 : ℝ) / (ONE : ℝ)
  set b : ℝ := (thIv.2 : ℝ) / (ONE : ℝ)
  have ha_in : inIv (-a) (-thIv.1, -thIv.1) := ⟨by simp [a, neg_div], by simp [a, neg_div]⟩
  have hb_in : inIv (-b) (-thIv.2, -thIv.2) := ⟨by simp [b, neg_div], by simp [b, neg_div]⟩
  have hLa := inVec2_L_real ha_in hp.1
  have hLb := inVec2_L_real hb_in hp.2.1
  have hlt1 : (L_real (-a)).re < G_R.re := by
    have h1 : (L_iv (-thIv.1, -thIv.1)).1.1.2 < GIv.1.1 := by simpa [ivLt] using hp.2.2.1
    have hR : ((L_iv (-thIv.1, -thIv.1)).1.1.2 : ℝ) / (ONE : ℝ) < (GIv.1.1 : ℝ) / (ONE : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hO]; exact_mod_cast h1
    linarith only [hLa.1.2, inVec2_G.1.1, hR]
  have hgt1 : G_R.re < (L_real (-b)).re := by
    have h1 : GIv.1.2 < (L_iv (-thIv.2, -thIv.2)).1.1.1 := by simpa [ivGt] using hp.2.2.2
    have hR : (GIv.1.2 : ℝ) / (ONE : ℝ) < ((L_iv (-thIv.2, -thIv.2)).1.1.1 : ℝ) / (ONE : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hO]; exact_mod_cast h1
    linarith only [hLb.1.1, inVec2_G.1.2, hR]
  have hab_bd : 0 < a ∧ a < b ∧ b < Real.pi / 6 := by
    have h1 : 0 < thIv.1 ∧ thIv.1 < thIv.2 ∧ thIv.2 < (ivDivNat PI_IV 6).1 := by decide +kernel
    have hpi := (inIv_divNat pi_in_PI_IV (by decide : 0 < 6)).1
    refine ⟨div_pos (by exact_mod_cast h1.1) hO,
            by rw [div_lt_div_iff_of_pos_right hO]; exact_mod_cast h1.2.1, ?_⟩
    have hR : b < ((ivDivNat PI_IV 6).1 : ℝ) / (ONE : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hO]; exact_mod_cast h1.2.2
    have h6 : Real.pi / ((6 : Nat) : ℝ) = Real.pi / 6 := by push_cast; rfl
    rw [h6] at hpi; linarith only [hR, hpi]
  have hca : Real.cos (Real.pi / 6 - a) < G_R.re + 1 / 2 := by
    have : (L_real (-a)).re = -(1 / 2 : ℝ) + Real.cos (Real.pi / 6 - a) := by
      unfold L_real; dsimp only
      rw [show -(Real.pi / 6) - (-a) = -(Real.pi / 6 - a) by ring, Real.cos_neg]
    linarith only [hlt1, this]
  have hcb : G_R.re + 1 / 2 < Real.cos (Real.pi / 6 - b) := by
    have : (L_real (-b)).re = -(1 / 2 : ℝ) + Real.cos (Real.pi / 6 - b) := by
      unfold L_real; dsimp only
      rw [show -(Real.pi / 6) - (-b) = -(Real.pi / 6 - b) by ring, Real.cos_neg]
    linarith only [hgt1, this]
  have hG_bd : -1 ≤ G_R.re + 1 / 2 ∧ G_R.re + 1 / 2 ≤ 1 := by
    have h1 := Real.neg_one_le_cos (Real.pi / 6 - a)
    have h2 := Real.cos_le_one (Real.pi / 6 - b)
    exact ⟨by linarith only [h1, hca], by linarith only [h2, hcb]⟩
  have harc_lt1 : Real.arccos (G_R.re + 1 / 2) < Real.pi / 6 - a := by
    have hmono := Real.strictAntiOn_arccos
    have hmem1 : Real.cos (Real.pi / 6 - a) ∈ Icc (-1 : ℝ) 1 :=
      ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    have hlt := hmono hmem1 hG_bd hca
    rw [Real.arccos_cos (by linarith only [hab_bd.2.1, hab_bd.2.2]) (by linarith only [hab_bd.1, Real.pi_pos])] at hlt
    exact hlt
  have harc_gt1 : Real.pi / 6 - b < Real.arccos (G_R.re + 1 / 2) := by
    have hmono := Real.strictAntiOn_arccos
    have hmem2 : Real.cos (Real.pi / 6 - b) ∈ Icc (-1 : ℝ) 1 :=
      ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    have hlt := hmono hG_bd hmem2 hcb
    rw [Real.arccos_cos (by linarith only [hab_bd.2.2]) (by linarith only [hab_bd.1, hab_bd.2.1, Real.pi_pos])] at hlt
    exact hlt
  unfold inIv th_R
  exact ⟨by linarith only [harc_lt1], by linarith only [harc_gt1]⟩

lemma th_R_pos : 0 < th_R := by
  have h1 : (0 : Int) < thIv.1 := by decide +kernel
  exact lt_of_lt_of_le (div_pos (by exact_mod_cast h1) one_pos_R) inIv_th.1

lemma tau_R_pos : 0 < tau_R := by
  have h1 : (0 : Int) < tauIv.1 := by decide +kernel
  exact lt_of_lt_of_le (div_pos (by exact_mod_cast h1) one_pos_R) inIv_tau.1

lemma L_real_neg_th_eq_G : L_real (-th_R) = G_R := by
  have hth_in := inIv_th
  have hO := one_pos_R
  have hth_pos : 0 < th_R := th_R_pos
  have hth_lt : th_R < Real.pi / 6 := by
    have h1 : thIv.2 < (ivDivNat PI_IV 6).1 := by decide +kernel
    have hpi := (inIv_divNat pi_in_PI_IV (by decide : 0 < 6)).1
    have hR : (thIv.2 : ℝ) / (ONE : ℝ) < ((ivDivNat PI_IV 6).1 : ℝ) / (ONE : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hO]; exact_mod_cast h1
    have h6 : Real.pi / ((6 : Nat) : ℝ) = Real.pi / 6 := by push_cast; rfl
    rw [h6] at hpi; linarith only [hth_in.2, hR, hpi]
  have hG_bd : -1 ≤ G_R.re + 1 / 2 ∧ G_R.re + 1 / 2 ≤ 1 := by
    have h1 : -(3 : Int) * ONE / 2 ≤ GIv.1.1 ∧ GIv.1.2 ≤ ONE / 2 := by decide +kernel
    have hlo : -(3 / 2 : ℝ) ≤ (GIv.1.1 : ℝ) / (ONE : ℝ) := by
      have : (-(3 : Int) * ONE / 2 : Int) = -26388279066624 := by decide
      have h2 : (-26388279066624 : Int) ≤ GIv.1.1 := by decide +kernel
      rw [show -(3 / 2 : ℝ) = ((-26388279066624 : Int) : ℝ) / (ONE : ℝ) by unfold ONE; norm_num]
      rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast h2
    have hhi : (GIv.1.2 : ℝ) / (ONE : ℝ) ≤ 1 / 2 := by
      have h2 : GIv.1.2 ≤ HALF_IV.2 := by decide +kernel
      have hH := (inIv_half).2
      have : (GIv.1.2 : ℝ) / (ONE : ℝ) ≤ (HALF_IV.2 : ℝ) / (ONE : ℝ) := by
        rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast h2
      have hHeq : (HALF_IV.2 : ℝ) / (ONE : ℝ) = 1 / 2 := by unfold HALF_IV ONE; norm_num
      linarith only [this, hHeq]
    exact ⟨by linarith only [inVec2_G.1.1, hlo], by linarith only [inVec2_G.1.2, hhi]⟩
  have hre : (L_real (-th_R)).re = G_R.re := by
    unfold L_real th_R; dsimp only
    rw [show -(Real.pi / 6) - -(Real.pi / 6 - Real.arccos (G_R.re + 1 / 2)) = -Real.arccos (G_R.re + 1 / 2) by ring,
      Real.cos_neg, Real.cos_arccos hG_bd.1 hG_bd.2]; ring
  have hCD_L := L_real_on_CD (-th_R)
  have hCD_G : dot2 nCD_R G_R = 1 / 2 := by
    unfold G_R; rw [dot2_add_right, dot2_smul_right]
    have hD1 : dot2 nCD_R D1_R = 1 / 2 := by
      unfold dot2 nCD_R D1_R unitVec
      rw [show -Real.pi / 3 = -(Real.pi / 3) by ring, Real.sin_neg, Real.sin_pi_div_three]
      have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hs3]; ring
    have hu : dot2 nCD_R uDC_R = 0 := by
      unfold dot2 nCD_R uDC_R unitVec
      rw [show -Real.pi / 3 = -(Real.pi / 3) by ring, Real.cos_neg, Real.sin_neg,
        Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
    rw [hD1, hu]; ring
  have him : (L_real (-th_R)).im = G_R.im := by
    have hc : Real.cos (-Real.pi / 3) = 1 / 2 := by
      rw [show -Real.pi / 3 = -(Real.pi / 3) by ring, Real.cos_neg, Real.cos_pi_div_three]
    have hs : Real.sin (-Real.pi / 3) = -(Real.sqrt 3 / 2) := by
      rw [show -Real.pi / 3 = -(Real.pi / 3) by ring, Real.sin_neg, Real.sin_pi_div_three]
    unfold dot2 nCD_R unitVec at hCD_L hCD_G
    rw [hc, hs] at hCD_L hCD_G
    dsimp only at hCD_L hCD_G
    have hs3 : Real.sqrt 3 > 0 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith only [hCD_L, hCD_G, hre, hs3]
  exact Complex.ext hre him

lemma inVec2_Lth : inVec2 Lth_R LthIv := by
  have hok : (L_iv thIv).2 = true := by
    have h := stage1_ok_parts.1.2.1; unfold X_iv at h
    by_contra hf; have hbf := Bool.eq_false_iff.mpr hf; simp [hbf] at h
  exact inVec2_L_real inIv_th hok

lemma inVec2_X00 : inVec2 X00_R X00Iv := inVec2_X_real inIv_zero inIv_zero stage1_ok_parts.1.1
lemma inVec2_Xrt : inVec2 Xrt_R XrtIv := inVec2_X_real inIv_th inIv_tau stage1_ok_parts.1.2.1

lemma inVec2_Tah : inVec2 Tah_R TahIv := by
  have hO := one_pos_R
  have hd2_gt := stage1_ok_parts.2.2.1.1
  have hv := inVec2_sub inVec2_X00 inVec2_Lth
  have hd2 := inIv_v2Dot hv hv
  have hd2_pos : (v2Dot (v2Sub X00Iv LthIv) (v2Sub X00Iv LthIv)).1 > 0 := by
    have : (0 : Int) < ONE := by unfold ONE; decide
    omega
  have hk : inIv (1 / dot2 (X00_R - Lth_R) (X00_R - Lth_R))
      (ivInv (v2Dot (v2Sub X00Iv LthIv) (v2Sub X00Iv LthIv))) := by
    simpa [one_div] using inIv_inv hd2 (Or.inl hd2_pos)
  have hsub1 := inIv_sub hd2 inIv_one
  have hsub_nn : 0 ≤ (ivSub (v2Dot (v2Sub X00Iv LthIv) (v2Sub X00Iv LthIv)) ONE_IV).1 := by
    unfold ivSub ONE_IV; dsimp only; exact Int.sub_nonneg.mpr (Int.le_of_lt hd2_gt)
  have hrt := inIv_sqrt hsub1 hsub_nn
  have hs := inIv_div hrt hd2 (Or.inl hd2_pos)
  unfold Tah_R TahIv; dsimp only
  exact ⟨inIv_add inVec2_Lth.1 (inIv_add (inIv_mul hk hv.1) (inIv_mul hs hv.2)),
         inIv_add inVec2_Lth.2 (inIv_sub (inIv_mul hk hv.2) (inIv_mul hs hv.1))⟩

lemma inVec2_nBase : inVec2 nBase_R nBaseIv := inVec2_sub inVec2_Tah inVec2_Lth
lemma inIv_cBase : inIv cBase_R cBaseIv := inIv_v2Dot inVec2_nBase inVec2_X00
lemma inVec2_vXT : inVec2 vXT_R vXTIv := inVec2_sub inVec2_Tah inVec2_X00
lemma inVec2_vLT : inVec2 vLT_R vLTIv := inVec2_sub inVec2_Tah inVec2_Lth

lemma inIv_lamQR : inIv lamQR_R lamQRIv := by
  have hneg : (v2Dot NSTAR_IV vXTIv).2 < 0 := by decide +kernel
  exact inIv_div (inIv_sub inIv_cStar (inIv_v2Dot inVec2_nStar inVec2_X00))
    (inIv_v2Dot inVec2_nStar inVec2_vXT) (Or.inr hneg)

lemma inVec2_QR : inVec2 QR_R QRIv := by
  unfold QR_R QRIv
  simpa [Complex.real_smul] using inVec2_add inVec2_X00 (inVec2_scale inIv_lamQR inVec2_vXT)

lemma Tah_dist_and_perp :
    ‖Tah_R - Lth_R‖ = 1 ∧ dot2 (Tah_R - Lth_R) (X00_R - Tah_R) = 0 := by
  have hO := one_pos_R
  set v := X00_R - Lth_R
  set d2 := dot2 v v
  have hd2_gt1 : 1 < d2 := by
    have h1 := stage1_ok_parts.2.2.1.1
    have hv := inVec2_sub inVec2_X00 inVec2_Lth
    have h2 := (inIv_v2Dot hv hv).1
    have hR : (1 : ℝ) < ((v2Dot (v2Sub X00Iv LthIv) (v2Sub X00Iv LthIv)).1 : ℝ) / (ONE : ℝ) := by
      rw [lt_div_iff₀ hO, one_mul]; exact_mod_cast h1
    linarith only [h2, hR]
  have hd2_ne : d2 ≠ 0 := by linarith only [hd2_gt1]
  have hrt_sq : Real.sqrt (d2 - 1) ^ 2 = d2 - 1 := Real.sq_sqrt (by linarith only [hd2_gt1])
  have hre : (Tah_R - Lth_R).re = (1 / d2) * v.re + (Real.sqrt (d2 - 1) / d2) * v.im := by
    rw [Complex.sub_re]; unfold Tah_R; dsimp only [v, d2]; ring
  have him : (Tah_R - Lth_R).im = (1 / d2) * v.im - (Real.sqrt (d2 - 1) / d2) * v.re := by
    rw [Complex.sub_im]; unfold Tah_R; dsimp only [v, d2]; ring
  have hv_sq : v.re ^ 2 + v.im ^ 2 = d2 := by unfold d2 dot2; ring
  have hnorm_sq : ‖Tah_R - Lth_R‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    field_simp [hd2_ne]
    nlinarith only [hv_sq, hrt_sq]
  have hdot_v : dot2 (Tah_R - Lth_R) v = 1 := by
    unfold dot2; rw [hre, him]; field_simp [hd2_ne]; nlinarith only [hv_sq]
  have hperp : dot2 (Tah_R - Lth_R) (X00_R - Tah_R) = 0 := by
    have hsplit : X00_R - Tah_R = v - (Tah_R - Lth_R) := by dsimp only [v]; ring
    rw [hsplit, dot2_sub_right, hdot_v, dot2_self, hnorm_sq, sub_self]
  exact ⟨by nlinarith only [hnorm_sq, norm_nonneg (Tah_R - Lth_R)], hperp⟩

lemma dot2_nBase_Tah : dot2 nBase_R Tah_R = cBase_R := by
  have h := Tah_dist_and_perp.2
  rw [dot2_sub_right] at h
  unfold cBase_R nBase_R
  linarith only [h]

lemma dot2_nBase_QR : dot2 nBase_R QR_R = cBase_R := by
  unfold QR_R vXT_R
  rw [dot2_add_right, dot2_smul_right, dot2_sub_right, dot2_nBase_Tah]
  unfold cBase_R; ring

lemma dot2_nStar_QR : dot2 nStar_R QR_R = cStar_R := by
  have hneg : (v2Dot NSTAR_IV vXTIv).2 < 0 := by decide +kernel
  have hne : dot2 nStar_R vXT_R ≠ 0 := by
    have hR : ((v2Dot NSTAR_IV vXTIv).2 : ℝ) / (ONE : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hneg) one_pos_R
    linarith only [(inIv_v2Dot inVec2_nStar inVec2_vXT).2, hR]
  unfold QR_R lamQR_R
  rw [dot2_add_right, dot2_smul_right, div_mul_cancel₀ _ hne]; ring


noncomputable def dXs_real (s t : ℝ) : Plane :=
  let p := X_real s t
  let rL := p - L_real s
  let rN := p - N_real t
  let det := cross2 rL rN
  let rs := dot2 rL (dL_real s)
  ⟨(rs * rN.im) / det, -(rs * rN.re) / det⟩

noncomputable def dXt_real (s t : ℝ) : Plane :=
  let p := X_real s t
  let rL := p - L_real s
  let rN := p - N_real t
  let det := cross2 rL rN
  let rt := dot2 rN uME_R
  ⟨-(rt * rL.im) / det, (rt * rL.re) / det⟩

lemma inVec2_X_jac_with_p {s t : ℝ} {sIv tIv : Iv} {pIv : Vec2Iv}
    (hs : inIv s sIv) (ht : inIv t tIv) (hp : inVec2 (X_real s t) pIv)
    (hok : (X_jac_with_p_iv sIv tIv pIv).2 = true) :
    cross2 (X_real s t - L_real s) (X_real s t - N_real t) < 0 ∧
    inVec2 (dXs_real s t) (X_jac_with_p_iv sIv tIv pIv).1.1 ∧
    inVec2 (dXt_real s t) (X_jac_with_p_iv sIv tIv pIv).1.2 := by
  have hO := one_pos_R
  unfold X_jac_with_p_iv at hok ⊢
  dsimp only at hok ⊢
  set l := L_iv sIv
  set phi := ivSub (ivNeg (ivDivNat PI_IV 6)) sIv
  set cs := ivCosSin phi
  have hl_ok : l.2 = true := by
    by_contra hf; have hbf := Bool.eq_false_iff.mpr hf; simp [l, hbf] at hok
  have hcs_ok : cs.2 = true := by
    by_contra hf; have hbf := Bool.eq_false_iff.mpr hf; simp [l, phi, cs, hl_ok, hbf] at hok
  simp only [l, phi, cs, hl_ok, hcs_ok, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  set rL := v2Sub pIv l.1
  set rN := v2Sub pIv (N_iv tIv)
  set det := v2Cross rL rN
  have hdet_neg : det.2 < 0 := by
    by_contra hge
    have hge' : det.2 ≥ 0 := by omega
    simp only [rL, rN, det, hge', ↓reduceIte] at hok
    cases hok
  have hnot_ge : ¬ (det.2 ≥ 0) := by omega
  simp only [rL, rN, det, hnot_ge, ↓reduceIte]
  have hL_in := inVec2_L_real hs hl_ok
  have hN_in := inVec2_N_real ht
  have hrL_in := inVec2_sub hp hL_in
  have hrN_in := inVec2_sub hp hN_in
  have hdet_in := inIv_v2Cross hrL_in hrN_in
  have hdet_lt0 : cross2 (X_real s t - L_real s) (X_real s t - N_real t) < 0 :=
    lt_of_le_of_lt hdet_in.2 (div_neg_of_neg_of_pos (by exact_mod_cast hdet_neg) hO)
  have hidet_in := inIv_inv hdet_in (Or.inr hdet_neg)
  have hphi_in : inIv (-(Real.pi / 6) - s) phi :=
    inIv_sub (inIv_neg (inIv_divNat pi_in_PI_IV (by decide : 0 < 6))) hs
  have hsin_in := (inIv_cosSin hphi_in hcs_ok).2
  have hdL_in : inVec2 (dL_real s) (cs.1.2, ivMul cs.1.2 INV_S3_IV) := by
    refine ⟨hsin_in, ?_⟩
    unfold dL_real; dsimp only; rw [div_eq_mul_one_div]
    exact inIv_mul hsin_in inv_sqrt3_in_INV_S3_IV
  have hrs_in := inIv_v2Dot hrL_in hdL_in
  have hrt_in := inIv_v2Dot hrN_in inVec2_uME
  refine ⟨hdet_lt0, ?_, ?_⟩
  · constructor
    · unfold dXs_real; dsimp only; rw [div_eq_mul_inv]
      exact inIv_mul (inIv_mul hrs_in hrN_in.2) hidet_in
    · unfold dXs_real; dsimp only; rw [div_eq_mul_inv]
      exact inIv_mul (inIv_neg (inIv_mul hrs_in hrN_in.1)) hidet_in
  · constructor
    · unfold dXt_real; dsimp only; rw [div_eq_mul_inv]
      exact inIv_mul (inIv_neg (inIv_mul hrt_in hrL_in.2)) hidet_in
    · unfold dXt_real; dsimp only; rw [div_eq_mul_inv]
      exact inIv_mul (inIv_mul hrt_in hrL_in.1) hidet_in

lemma inVec2_X_jac {s t : ℝ} {sIv tIv : Iv}
    (hs : inIv s sIv) (ht : inIv t tIv) (hok : (X_jac_iv sIv tIv).2 = true) :
    inVec2 (X_real s t) (X_jac_iv sIv tIv).1.1 ∧
    cross2 (X_real s t - L_real s) (X_real s t - N_real t) < 0 ∧
    inVec2 (dXs_real s t) (X_jac_iv sIv tIv).1.2.1 ∧
    inVec2 (dXt_real s t) (X_jac_iv sIv tIv).1.2.2 := by
  unfold X_jac_iv at hok ⊢
  dsimp only at hok ⊢
  have hpx_ok : (X_iv sIv tIv).2 = true := by
    by_contra hf; have hbf := Bool.eq_false_iff.mpr hf; simp [hbf] at hok
  simp only [hpx_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  have hpx := inVec2_X_real hs ht hpx_ok
  have hj := inVec2_X_jac_with_p hs ht hpx hok
  exact ⟨hpx, hj.1, hj.2.1, hj.2.2⟩

lemma differentiableAt_circleCircleReal {α : ℝ → Plane} {β : ℝ → Plane} {x : ℝ}
    (hα_re : DifferentiableAt ℝ (fun u => (α u).re) x)
    (hα_im : DifferentiableAt ℝ (fun u => (α u).im) x)
    (hβ_re : DifferentiableAt ℝ (fun u => (β u).re) x)
    (hβ_im : DifferentiableAt ℝ (fun u => (β u).im) x)
    (hd2_pos : 0 < ‖β x - α x‖ ^ 2) (hd2_lt : ‖β x - α x‖ ^ 2 < 4) :
    DifferentiableAt ℝ (fun u => (circleCircleReal (α u) (β u) true).re) x ∧
    DifferentiableAt ℝ (fun u => (circleCircleReal (α u) (β u) true).im) x := by
  have hdx : DifferentiableAt ℝ (fun u => (β u).re - (α u).re) x := hβ_re.sub hα_re
  have hdy : DifferentiableAt ℝ (fun u => (β u).im - (α u).im) x := hβ_im.sub hα_im
  have hd2_eq : ((β x).re - (α x).re) ^ 2 + ((β x).im - (α x).im) ^ 2 = ‖β x - α x‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
  have hd2_d : DifferentiableAt ℝ (fun u => ((β u).re - (α u).re) ^ 2 + ((β u).im - (α u).im) ^ 2) x := by
    convert (hdx.mul hdx).add (hdy.mul hdy) using 1
    funext u; simp only [Pi.add_apply, Pi.mul_apply]; ring
  have hd2_ne : ((β x).re - (α x).re) ^ 2 + ((β x).im - (α x).im) ^ 2 ≠ 0 := by rw [hd2_eq]; exact hd2_pos.ne'
  have hrad_ne : 1 - (((β x).re - (α x).re) ^ 2 + ((β x).im - (α x).im) ^ 2) / 4 ≠ 0 := by
    rw [hd2_eq]; linarith only [hd2_lt]
  have hd_d : DifferentiableAt ℝ (fun u => Real.sqrt (((β u).re - (α u).re) ^ 2 + ((β u).im - (α u).im) ^ 2)) x :=
    hd2_d.sqrt hd2_ne
  have hrad_d : DifferentiableAt ℝ (fun u => 1 - (((β u).re - (α u).re) ^ 2 + ((β u).im - (α u).im) ^ 2) / 4) x := by
    convert (differentiableAt_const (1 : ℝ)).sub (hd2_d.div_const 4) using 1
  have hh_d : DifferentiableAt ℝ (fun u => Real.sqrt (1 - (((β u).re - (α u).re) ^ 2 + ((β u).im - (α u).im) ^ 2) / 4)) x :=
    hrad_d.sqrt hrad_ne
  have hd_ne : Real.sqrt (((β x).re - (α x).re) ^ 2 + ((β x).im - (α x).im) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by rw [hd2_eq]; exact hd2_pos)).ne'
  have hq_d := hh_d.div hd_d hd_ne
  have hmx : DifferentiableAt ℝ (fun u => ((α u).re + (β u).re) / 2) x := by
    convert (hα_re.add hβ_re).div_const 2 using 1
  have hmy : DifferentiableAt ℝ (fun u => ((α u).im + (β u).im) / 2) x := by
    convert (hα_im.add hβ_im).div_const 2 using 1
  refine ⟨?_, ?_⟩
  · convert hmx.add (hq_d.mul hdy) using 1
    funext u; simp [circleCircleReal]
  · convert hmy.sub (hq_d.mul hdx) using 1
    funext u; simp [circleCircleReal]

lemma hasDerivAt_X_real_s {s t : ℝ}
    (hd2_pos : 0 < ‖N_real t - L_real s‖ ^ 2) (hd2_lt : ‖N_real t - L_real s‖ ^ 2 < 4)
    (hdet : cross2 (X_real s t - L_real s) (X_real s t - N_real t) ≠ 0) :
    HasDerivAt (fun u => (X_real u t).re) (dXs_real s t).re s ∧
    HasDerivAt (fun u => (X_real u t).im) (dXs_real s t).im s := by
  have hL_d := hasDerivAt_L_real s
  have hdiff := differentiableAt_circleCircleReal (α := L_real) (β := fun _ => N_real t)
    hL_d.1.differentiableAt hL_d.2.differentiableAt (differentiableAt_const _) (differentiableAt_const _)
    hd2_pos hd2_lt
  set vx := deriv (fun u => (X_real u t).re) s
  set vy := deriv (fun u => (X_real u t).im) s
  have hvx : HasDerivAt (fun u => (X_real u t).re) vx s := hdiff.1.hasDerivAt
  have hvy : HasDerivAt (fun u => (X_real u t).im) vy s := hdiff.2.hasDerivAt
  have hcont_d2 : Continuous (fun u => ‖N_real t - L_real u‖ ^ 2) := by
    have hL_cont : Continuous L_real := by
      have hre : Continuous (fun u => (L_real u).re) :=
        continuous_const.add (Real.continuous_cos.comp (continuous_const.sub continuous_id))
      have him : Continuous (fun u => (L_real u).im) :=
        (hre.sub continuous_const).div_const _
      have heq : L_real = fun u => (L_real u).re + (L_real u).im * Complex.I := by
        funext u; exact (Complex.re_add_im (L_real u)).symm
      rw [heq]
      exact (Complex.continuous_ofReal.comp hre).add ((Complex.continuous_ofReal.comp him).mul continuous_const)
    exact (continuous_const.sub hL_cont).norm.pow 2
  have hnhds : ∀ᶠ u in nhds s, 0 < ‖N_real t - L_real u‖ ^ 2 ∧ ‖N_real t - L_real u‖ ^ 2 ≤ 4 := by
    have h1 := hcont_d2.continuousAt.eventually (Ioi_mem_nhds hd2_pos)
    have h2 := hcont_d2.continuousAt.eventually (Iio_mem_nhds hd2_lt)
    filter_upwards [h1, h2] with u hu1 hu2 using ⟨hu1, hu2.le⟩
  have hEq1 : (fun u => ((X_real u t).re - (L_real u).re) ^ 2 + ((X_real u t).im - (L_real u).im) ^ 2) =ᶠ[nhds s] fun _ => (1 : ℝ) := by
    filter_upwards [hnhds] with u hu
    have hcc := (circleCircleReal_dist_and_branch (flipSign := true) hu.1 hu.2).1
    have hsq : ‖X_real u t - L_real u‖ ^ 2 = 1 := by unfold X_real; rw [hcc, one_pow]
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hsq
    simpa only [sq] using hsq
  have hEq2 : (fun u => ((X_real u t).re - (N_real t).re) ^ 2 + ((X_real u t).im - (N_real t).im) ^ 2) =ᶠ[nhds s] fun _ => (1 : ℝ) := by
    filter_upwards [hnhds] with u hu
    have hcc := (circleCircleReal_dist_and_branch (flipSign := true) hu.1 hu.2).2.1
    have hsq : ‖X_real u t - N_real t‖ ^ 2 = 1 := by unfold X_real; rw [hcc, one_pow]
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hsq
    simpa only [sq] using hsq
  have hd1 : HasDerivAt (fun u => ((X_real u t).re - (L_real u).re) ^ 2 + ((X_real u t).im - (L_real u).im) ^ 2)
      (2 * ((X_real s t).re - (L_real s).re) ^ 1 * (vx - (dL_real s).re) +
       2 * ((X_real s t).im - (L_real s).im) ^ 1 * (vy - (dL_real s).im)) s := by
    convert (HasDerivAt.pow (hvx.sub hL_d.1) 2).add (HasDerivAt.pow (hvy.sub hL_d.2) 2) using 1
    unfold dL_real; simp only [Pi.sub_apply]; norm_num
  have hd2 : HasDerivAt (fun u => ((X_real u t).re - (N_real t).re) ^ 2 + ((X_real u t).im - (N_real t).im) ^ 2)
      (2 * ((X_real s t).re - (N_real t).re) ^ 1 * vx +
       2 * ((X_real s t).im - (N_real t).im) ^ 1 * vy) s := by
    convert (HasDerivAt.pow (hvx.sub_const _) 2).add (HasDerivAt.pow (hvy.sub_const _) 2) using 1
  have h01 : 2 * ((X_real s t).re - (L_real s).re) ^ 1 * (vx - (dL_real s).re) +
      2 * ((X_real s t).im - (L_real s).im) ^ 1 * (vy - (dL_real s).im) = 0 :=
    hd1.unique ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hEq1)
  have h02 : 2 * ((X_real s t).re - (N_real t).re) ^ 1 * vx +
      2 * ((X_real s t).im - (N_real t).im) ^ 1 * vy = 0 :=
    hd2.unique ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hEq2)
  have hvx_eq : vx = (dXs_real s t).re := by
    unfold cross2 at hdet; unfold dXs_real dot2 cross2; simp only [Complex.sub_re, Complex.sub_im] at hdet ⊢
    field_simp [hdet]
    linear_combination ((X_real s t).im - (N_real t).im) * h01 / 2 - ((X_real s t).im - (L_real s).im) * h02 / 2
  have hvy_eq : vy = (dXs_real s t).im := by
    unfold cross2 at hdet; unfold dXs_real dot2 cross2; simp only [Complex.sub_re, Complex.sub_im] at hdet ⊢
    field_simp [hdet]
    linear_combination -((X_real s t).re - (N_real t).re) * h01 / 2 + ((X_real s t).re - (L_real s).re) * h02 / 2
  exact ⟨hvx_eq ▸ hvx, hvy_eq ▸ hvy⟩

lemma hasDerivAt_X_real_t {s t : ℝ}
    (hd2_pos : 0 < ‖N_real t - L_real s‖ ^ 2) (hd2_lt : ‖N_real t - L_real s‖ ^ 2 < 4)
    (hdet : cross2 (X_real s t - L_real s) (X_real s t - N_real t) ≠ 0) :
    HasDerivAt (fun v => (X_real s v).re) (dXt_real s t).re t ∧
    HasDerivAt (fun v => (X_real s v).im) (dXt_real s t).im t := by
  have hN_re : HasDerivAt (fun v => (N_real v).re) uME_R.re t := by
    convert (hasDerivAt_const t Mmid_R.re).add ((hasDerivAt_id t).mul_const uME_R.re) using 1
    · funext v; simp [N_real, Complex.real_smul]
    · ring
  have hN_im : HasDerivAt (fun v => (N_real v).im) uME_R.im t := by
    convert (hasDerivAt_const t Mmid_R.im).add ((hasDerivAt_id t).mul_const uME_R.im) using 1
    · funext v; simp [N_real, Complex.real_smul]
    · ring
  have hdiff := differentiableAt_circleCircleReal (α := fun _ => L_real s) (β := N_real)
    (differentiableAt_const _) (differentiableAt_const _) hN_re.differentiableAt hN_im.differentiableAt
    hd2_pos hd2_lt
  set vx := deriv (fun v => (X_real s v).re) t
  set vy := deriv (fun v => (X_real s v).im) t
  have hvx : HasDerivAt (fun v => (X_real s v).re) vx t := hdiff.1.hasDerivAt
  have hvy : HasDerivAt (fun v => (X_real s v).im) vy t := hdiff.2.hasDerivAt
  have hcont_d2 : Continuous (fun v => ‖N_real v - L_real s‖ ^ 2) := by
    have hN_cont : Continuous N_real := by
      unfold N_real; exact continuous_const.add (continuous_id.smul continuous_const)
    exact (hN_cont.sub continuous_const).norm.pow 2
  have hnhds : ∀ᶠ v in nhds t, 0 < ‖N_real v - L_real s‖ ^ 2 ∧ ‖N_real v - L_real s‖ ^ 2 ≤ 4 := by
    have h1 := hcont_d2.continuousAt.eventually (Ioi_mem_nhds hd2_pos)
    have h2 := hcont_d2.continuousAt.eventually (Iio_mem_nhds hd2_lt)
    filter_upwards [h1, h2] with v hv1 hv2 using ⟨hv1, hv2.le⟩
  have hEq1 : (fun v => ((X_real s v).re - (L_real s).re) ^ 2 + ((X_real s v).im - (L_real s).im) ^ 2) =ᶠ[nhds t] fun _ => (1 : ℝ) := by
    filter_upwards [hnhds] with v hv
    have hcc := (circleCircleReal_dist_and_branch (flipSign := true) hv.1 hv.2).1
    have hsq : ‖X_real s v - L_real s‖ ^ 2 = 1 := by unfold X_real; rw [hcc, one_pow]
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hsq
    simpa only [sq] using hsq
  have hEq2 : (fun v => ((X_real s v).re - (N_real v).re) ^ 2 + ((X_real s v).im - (N_real v).im) ^ 2) =ᶠ[nhds t] fun _ => (1 : ℝ) := by
    filter_upwards [hnhds] with v hv
    have hcc := (circleCircleReal_dist_and_branch (flipSign := true) hv.1 hv.2).2.1
    have hsq : ‖X_real s v - N_real v‖ ^ 2 = 1 := by unfold X_real; rw [hcc, one_pow]
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hsq
    simpa only [sq] using hsq
  have hd1 : HasDerivAt (fun v => ((X_real s v).re - (L_real s).re) ^ 2 + ((X_real s v).im - (L_real s).im) ^ 2)
      (2 * ((X_real s t).re - (L_real s).re) ^ 1 * vx +
       2 * ((X_real s t).im - (L_real s).im) ^ 1 * vy) t := by
    convert (HasDerivAt.pow (hvx.sub_const _) 2).add (HasDerivAt.pow (hvy.sub_const _) 2) using 1
  have hd2 : HasDerivAt (fun v => ((X_real s v).re - (N_real v).re) ^ 2 + ((X_real s v).im - (N_real v).im) ^ 2)
      (2 * ((X_real s t).re - (N_real t).re) ^ 1 * (vx - uME_R.re) +
       2 * ((X_real s t).im - (N_real t).im) ^ 1 * (vy - uME_R.im)) t := by
    convert (HasDerivAt.pow (hvx.sub hN_re) 2).add (HasDerivAt.pow (hvy.sub hN_im) 2) using 1
  have h01 : 2 * ((X_real s t).re - (L_real s).re) ^ 1 * vx +
      2 * ((X_real s t).im - (L_real s).im) ^ 1 * vy = 0 :=
    hd1.unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hEq1)
  have h02 : 2 * ((X_real s t).re - (N_real t).re) ^ 1 * (vx - uME_R.re) +
      2 * ((X_real s t).im - (N_real t).im) ^ 1 * (vy - uME_R.im) = 0 :=
    hd2.unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hEq2)
  have hvx_eq : vx = (dXt_real s t).re := by
    unfold cross2 at hdet; unfold dXt_real dot2 cross2; simp only [Complex.sub_re, Complex.sub_im] at hdet ⊢
    rw [eq_div_iff hdet]
    linear_combination ((X_real s t).im - (N_real t).im) * h01 / 2 - ((X_real s t).im - (L_real s).im) * h02 / 2
  have hvy_eq : vy = (dXt_real s t).im := by
    unfold cross2 at hdet; unfold dXt_real dot2 cross2; simp only [Complex.sub_re, Complex.sub_im] at hdet ⊢
    rw [eq_div_iff hdet]
    linear_combination -((X_real s t).re - (N_real t).re) * h01 / 2 + ((X_real s t).re - (L_real s).re) * h02 / 2
  exact ⟨hvx_eq ▸ hvx, hvy_eq ▸ hvy⟩


lemma checkAllRange_sound {n : Nat} {f : Nat → Bool} (h : checkAllRange n f = true) :
    ∀ k < n, f k = true := by
  have hgo : ∀ m, checkAllRange.go f m = true → ∀ k < m, f k = true := by
    intro m
    induction m with
    | zero => intro _ k hk; omega
    | succ m' ih =>
      intro hr k hk
      unfold checkAllRange.go at hr
      cases hfm : f m' with
      | false => simp [hfm] at hr
      | true =>
        simp only [hfm, ↓reduceIte] at hr
        by_cases hkm : k = m'
        · subst hkm; exact hfm
        · exact ih hr k (by omega)
  exact hgo n h

lemma X_jac_iv_nondeg {s t : ℝ} {sIv tIv : Iv}
    (hs : inIv s sIv) (ht : inIv t tIv) (hok : (X_jac_iv sIv tIv).2 = true) :
    0 < ‖N_real t - L_real s‖ ^ 2 ∧ ‖N_real t - L_real s‖ ^ 2 < 4 ∧
    cross2 (X_real s t - L_real s) (X_real s t - N_real t) < 0 := by
  have hO := one_pos_R
  have hJ := inVec2_X_jac hs ht hok
  have hxok : (X_iv sIv tIv).2 = true := by
    have h := hok; unfold X_jac_iv at h
    by_contra hf; have hbf := Bool.eq_false_iff.mpr hf; simp [hbf] at h
  have hlok : (L_iv sIv).2 = true := by
    have h := hxok; unfold X_iv at h
    by_contra hf; have hbf := Bool.eq_false_iff.mpr hf; simp [hbf] at h
  have hL_in := inVec2_L_real hs hlok
  have hN_in := inVec2_N_real ht
  unfold X_iv at hxok; simp only [hlok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hxok
  unfold circleCircleUpperIv at hxok; dsimp only at hxok
  set dxIv := ivSub (N_iv tIv).1 (L_iv sIv).1.1
  set dyIv := ivSub (N_iv tIv).2 (L_iv sIv).1.2
  set d2Iv := ivAdd (ivSq dxIv) (ivSq dyIv)
  set rad2Iv := ivSub ONE_IV (ivDivNat d2Iv 4)
  have hguard : d2Iv.1 > 0 ∧ rad2Iv.1 ≥ 0 := by
    by_contra hbad
    have hcond : (d2Iv.1 ≤ 0 || rad2Iv.1 < 0 || (ivSqrt d2Iv).1 ≤ 0) = true := by
      by_cases h1 : d2Iv.1 ≤ 0
      · simp [h1]
      · have h2 : rad2Iv.1 < 0 := by
          have : ¬ (rad2Iv.1 ≥ 0) := fun h => hbad ⟨by omega, h⟩
          omega
        simp [h1, h2]
    simp only [dxIv, dyIv, d2Iv, rad2Iv, hcond, ↓reduceIte] at hxok; cases hxok
  have hd2_in : inIv (‖N_real t - L_real s‖ ^ 2) d2Iv := by
    have : ‖N_real t - L_real s‖ ^ 2 = ((N_real t).re - (L_real s).re) ^ 2 + ((N_real t).im - (L_real s).im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
    rw [this]; exact inIv_add (inIv_sq (inIv_sub hN_in.1 hL_in.1)) (inIv_sq (inIv_sub hN_in.2 hL_in.2))
  have hrad_in : inIv (1 - ‖N_real t - L_real s‖ ^ 2 / ((4 : Nat) : ℝ)) rad2Iv :=
    inIv_sub inIv_one (inIv_divNat hd2_in (by decide : 0 < 4))
  have hlt4 : ‖N_real t - L_real s‖ ^ 2 < 4 := by
    have hle4 : ‖N_real t - L_real s‖ ^ 2 ≤ 4 := by
      have h0 : (0 : ℝ) ≤ 1 - ‖N_real t - L_real s‖ ^ 2 / ((4 : Nat) : ℝ) :=
        le_trans (div_nonneg (by exact_mod_cast hguard.2) hO.le) hrad_in.1
      push_cast at h0; linarith only [h0]
    refine lt_of_le_of_ne hle4 fun heq => ?_
    have hX_mid : X_real s t = (L_real s + N_real t) / 2 := by
      unfold X_real circleCircleReal; dsimp only
      have hd2e : ((N_real t).re - (L_real s).re) ^ 2 + ((N_real t).im - (L_real s).im) ^ 2 = 4 := by
        rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at heq
        simpa only [sq] using heq
      rw [hd2e, show (1 : ℝ) - 4 / 4 = 0 by norm_num, Real.sqrt_zero, zero_div, zero_mul, zero_mul, add_zero, sub_zero]
      apply Complex.ext <;> simp
    have hcr0 : cross2 (X_real s t - L_real s) (X_real s t - N_real t) = 0 := by
      rw [hX_mid]; unfold cross2; simp only [Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re,
        Complex.div_ofNat_im, Complex.add_re, Complex.add_im]; ring
    linarith only [hJ.2.1, hcr0]
  exact ⟨lt_of_lt_of_le (div_pos (by exact_mod_cast hguard.1) hO) hd2_in.1, hlt4, hJ.2.1⟩

theorem stage2_global_props {s t : ℝ} (hs : s ∈ Icc (-th_R) th_R) (ht : t ∈ Icc (-tau_R) tau_R) :
    (0 < ‖N_real t - L_real s‖ ^ 2 ∧ ‖N_real t - L_real s‖ ^ 2 < 4) ∧
    Real.sin (-(Real.pi / 6) - s) < 0 ∧
    dot2 (dL_real s) uDC_R < 0 ∧
    (∀ v ∈ Icc (-tau_R) tau_R, 0 < dot2 (X_real s t - N_real v) uME_R) ∧
    cross2 (X_real s t - L_real s) (X_real s t - N_real t) < 0 ∧
    0 < dot2 (dXt_real s t) uDC_R ∧
    0 < cross2 uDC_R (X_real s t - N_real t) ∧
    cross2 nStar_R (X_real s t - N_real t) < 0 ∧
    cross2 nBase_R (X_real s t - N_real t) < 0 := by
  have hO := one_pos_R
  have hth_in := inIv_th
  have htau_in := inIv_tau
  have hth_pos : 0 < th_R := th_R_pos
  have htau_pos : 0 < tau_R := tau_R_pos
  have hex_cell : ∀ (x R : ℝ) (RIv : Iv), 0 < R → inIv R RIv → x ∈ Icc (-R) R →
      ∃ k < 16, inIv x ((ivDivNat (ivScaleInt RIv (Int.ofNat k - 8)) 8).1,
                        (ivDivNat (ivScaleInt RIv (Int.ofNat k - 8 + 1)) 8).2) := by
    intro x R RIv hRp hR hx
    have hidx : ∃ k < 16, (((Int.ofNat k - 8 : Int) : ℝ) / 8) * R ≤ x ∧
        x ≤ (((Int.ofNat k - 8 + 1 : Int) : ℝ) / 8) * R := by
      set u : ℝ := (x / R + 1) * 8
      have hu0 : 0 ≤ u := by
        have : -1 ≤ x / R := by rw [le_div_iff₀ hRp]; linarith only [hx.1]
        dsimp only [u]; linarith only [this]
      have hu16 : u ≤ 16 := by
        have : x / R ≤ 1 := by rw [div_le_iff₀ hRp]; linarith only [hx.2]
        dsimp only [u]; linarith only [this]
      by_cases htop : u = 16
      · refine ⟨15, by decide, ?_, ?_⟩
        · have hxR : x = R := by
            have : x / R = 1 := by dsimp only [u] at htop; linarith only [htop]
            simpa using (div_eq_iff hRp.ne').mp this
          simp only [Int.ofNat_eq_natCast]; push_cast; linarith only [hxR, hRp]
        · simp only [Int.ofNat_eq_natCast]; push_cast; linarith only [hx.2]
      · have hult : u < 16 := lt_of_le_of_ne hu16 htop
        set k : Nat := Nat.floor u
        have hk_lt : k < 16 := (Nat.floor_lt hu0).mpr hult
        have hk_le : (k : ℝ) ≤ u := Nat.floor_le hu0
        have hk_gt : u < (k : ℝ) + 1 := Nat.lt_floor_add_one u
        refine ⟨k, hk_lt, ?_, ?_⟩
        · have h1 : ((k : ℝ) - 8) / 8 ≤ x / R := by dsimp only [u] at hk_le; linarith only [hk_le]
          have h2 := (le_div_iff₀ hRp).mp h1
          simp only [Int.ofNat_eq_natCast]; push_cast; linarith only [h2]
        · have h1 : x / R ≤ ((k : ℝ) - 8 + 1) / 8 := by dsimp only [u] at hk_gt; linarith only [hk_gt]
          have h2 := (div_le_iff₀ hRp).mp h1
          simp only [Int.ofNat_eq_natCast]; push_cast; linarith only [h2]
    obtain ⟨k, hk, hlo, hhi⟩ := hidx
    refine ⟨k, hk, ?_, ?_⟩
    · have hsc := inIv_divNat (inIv_scaleInt hR (Int.ofNat k - 8)) (by decide : 0 < 8)
      have h1 : (R * ((Int.ofNat k - 8 : Int) : ℝ)) / ((8 : Nat) : ℝ) =
          (((Int.ofNat k - 8 : Int) : ℝ) / 8) * R := by push_cast; ring
      rw [h1] at hsc; exact le_trans hsc.1 hlo
    · have hsc := inIv_divNat (inIv_scaleInt hR (Int.ofNat k - 8 + 1)) (by decide : 0 < 8)
      have h1 : (R * ((Int.ofNat k - 8 + 1 : Int) : ℝ)) / ((8 : Nat) : ℝ) =
          (((Int.ofNat k - 8 + 1 : Int) : ℝ) / 8) * R := by push_cast; ring
      rw [h1] at hsc; exact le_trans hhi hsc.2
  obtain ⟨ks, hks, hs_in⟩ := hex_cell s th_R thIv hth_pos hth_in hs
  obtain ⟨kt, hkt, ht_in⟩ := hex_cell t tau_R tauIv htau_pos htau_in ht
  have hs2 := stage2_ok; unfold checkStage2 at hs2; simp only [Bool.and_eq_true] at hs2
  have hcell_s := checkAllRange_sound hs2.1.1.1 ks hks
  set sB : Iv := ((ivDivNat (ivScaleInt thIv (Int.ofNat ks - 8)) 8).1,
                  (ivDivNat (ivScaleInt thIv (Int.ofNat ks - 8 + 1)) 8).2)
  set phiB := ivSub (ivNeg (ivDivNat PI_IV 6)) sB
  set cs := ivCosSin phiB
  have hcs_ok : cs.2 = true ∧ cs.1.2.2 < 0 := by
    by_contra hbad
    have hcond : (!cs.2 || cs.1.2.2 ≥ 0) = true := by
      by_cases h1 : cs.2 = true
      · have h2 : cs.1.2.2 ≥ 0 := by
          have : ¬ (cs.1.2.2 < 0) := fun hlt => hbad ⟨h1, hlt⟩
          omega
        simp [h1, h2]
      · have hbf := Bool.eq_false_iff.mpr h1; simp [hbf]
    simp only [sB, phiB, cs, hcond, ↓reduceIte] at hcell_s; cases hcell_s
  have hbf1 : (!cs.2 || decide (cs.1.2.2 ≥ 0)) = false := by simp [hcs_ok.1]; omega
  simp only [sB, phiB, cs, hbf1, Bool.false_eq_true, ↓reduceIte] at hcell_s
  set dLB : Vec2Iv := (cs.1.2, ivMul cs.1.2 INV_S3_IV)
  have hdL_neg : (v2Dot dLB uDCIv).2 < 0 := by
    by_contra hge
    have hge' : (v2Dot dLB uDCIv).2 ≥ 0 := by omega
    simp only [dLB, hge', ↓reduceIte] at hcell_s; cases hcell_s
  have hnot2 : ¬ ((v2Dot dLB uDCIv).2 ≥ 0) := by omega
  simp only [dLB, hnot2, ↓reduceIte] at hcell_s
  have hcell_t := checkAllRange_sound hcell_s kt hkt
  set tB : Iv := ((ivDivNat (ivScaleInt tauIv (Int.ofNat kt - 8)) 8).1,
                  (ivDivNat (ivScaleInt tauIv (Int.ofNat kt - 8 + 1)) 8).2)
  set jac := X_jac_iv sB tB
  set lb := L_iv sB
  have hj_ok : jac.2 = true ∧ lb.2 = true := by
    by_contra hbad
    have hcond : (!jac.2 || !lb.2) = true := by
      by_cases h1 : jac.2 = true
      · have h2 : lb.2 = false := Bool.eq_false_iff.mpr (fun h => hbad ⟨h1, h⟩)
        simp [h1, h2]
      · have hbf := Bool.eq_false_iff.mpr h1; simp [hbf]
    simp only [tB, jac, lb, hcond, ↓reduceIte] at hcell_t; cases hcell_t
  have hbf3 : (!jac.2 || !lb.2) = false := by simp [hj_ok.1, hj_ok.2]
  simp only [tB, jac, lb, hbf3, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hcell_t
  have hJ := inVec2_X_jac hs_in ht_in hj_ok.1
  have hN_in := inVec2_N_real ht_in
  have hnd := X_jac_iv_nondeg hs_in ht_in hj_ok.1
  have hd2_bounds : 0 < ‖N_real t - L_real s‖ ^ 2 ∧ ‖N_real t - L_real s‖ ^ 2 < 4 := ⟨hnd.1, hnd.2.1⟩
  have hphi_in : inIv (-(Real.pi / 6) - s) phiB :=
    inIv_sub (inIv_neg (inIv_divNat pi_in_PI_IV (by decide : 0 < 6))) hs_in
  have hsin_in := (inIv_cosSin hphi_in hcs_ok.1).2
  have hsin_lt0 : Real.sin (-(Real.pi / 6) - s) < 0 :=
    lt_of_le_of_lt hsin_in.2 (div_neg_of_neg_of_pos (by exact_mod_cast hcs_ok.2) hO)
  have hdL_in : inVec2 (dL_real s) dLB := by
    refine ⟨hsin_in, ?_⟩
    unfold dL_real; dsimp only; rw [div_eq_mul_one_div]
    exact inIv_mul hsin_in inv_sqrt3_in_INV_S3_IV
  have hdL_lt0 : dot2 (dL_real s) uDC_R < 0 :=
    lt_of_le_of_lt (inIv_v2Dot hdL_in inVec2_uDC).2 (div_neg_of_neg_of_pos (by exact_mod_cast hdL_neg) hO)
  have hv_all : ∀ v ∈ Icc (-tau_R) tau_R, 0 < dot2 (X_real s t - N_real v) uME_R := by
    intro v hv
    have hv_in : inIv v (-tauIv.2, tauIv.2) := by
      exact ⟨by rw [Int.cast_neg, neg_div]; linarith only [hv.1, htau_in.2],
             le_trans hv.2 htau_in.2⟩
    have hdot := inIv_v2Dot (inVec2_sub hJ.1 (inVec2_N_real hv_in)) inVec2_uME
    exact lt_of_lt_of_le (div_pos (by exact_mod_cast hcell_t.1.1.1.1.1) hO) hdot.1
  have hrN_in := inVec2_sub hJ.1 hN_in
  refine ⟨hd2_bounds, hsin_lt0, hdL_lt0, hv_all, hJ.2.1,
    lt_of_lt_of_le (div_pos (by exact_mod_cast hcell_t.1.1.1.2) hO) (inIv_v2Dot hJ.2.2.2 inVec2_uDC).1,
    lt_of_lt_of_le (div_pos (by exact_mod_cast hcell_t.1.1.2) hO) (inIv_v2Cross inVec2_uDC hrN_in).1,
    lt_of_le_of_lt (inIv_v2Cross inVec2_nStar hrN_in).2 (div_neg_of_neg_of_pos (by exact_mod_cast hcell_t.1.2) hO),
    lt_of_le_of_lt (inIv_v2Cross inVec2_nBase hrN_in).2 (div_neg_of_neg_of_pos (by exact_mod_cast hcell_t.2) hO)⟩

noncomputable def refl30 (z : Plane) : Plane := z - (2 * dot2 nFA_R z) • nFA_R

lemma refl30_isometry (a b : Plane) : ‖refl30 a - refl30 b‖ = ‖a - b‖ := by
  have hn : ‖nFA_R‖ = 1 := norm_unitVec _
  have hsub : refl30 a - refl30 b = (a - b) - (2 * dot2 nFA_R (a - b)) • nFA_R := by
    unfold refl30; rw [dot2_sub_right]; simp only [mul_sub, sub_smul]; abel
  have hsq : ‖refl30 a - refl30 b‖ ^ 2 = ‖a - b‖ ^ 2 := by
    rw [hsub, norm_sub_sq_dot2, dot2_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hn, one_pow, mul_one]
    rw [dot2_comm (a - b) nFA_R]; ring
  nlinarith only [hsq, norm_nonneg (refl30 a - refl30 b), norm_nonneg (a - b)]

lemma refl30_G_eq_P : refl30 G_R = P_R := by
  have hCD_G : dot2 nCD_R G_R = 1 / 2 := by
    unfold G_R; rw [dot2_add_right, dot2_smul_right]
    have hD1 : dot2 nCD_R D1_R = 1 / 2 := by
      unfold dot2 nCD_R D1_R unitVec
      rw [show -Real.pi / 3 = -(Real.pi / 3) by ring, Real.sin_neg, Real.sin_pi_div_three]
      have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hs3]; ring
    have hu : dot2 nCD_R uDC_R = 0 := by
      unfold dot2 nCD_R uDC_R unitVec
      rw [show -Real.pi / 3 = -(Real.pi / 3) by ring, Real.cos_neg, Real.sin_neg,
        Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
    rw [hD1, hu]; ring
  have hnFA_eq : nFA_R = -nCD_R := by
    unfold nFA_R nCD_R
    rw [← unitVec_add_pi (-Real.pi / 3), show -Real.pi / 3 + Real.pi = 2 * Real.pi / 3 by ring]
  have hdot : dot2 nFA_R G_R = -(1 / 2) := by rw [hnFA_eq, dot2_neg_left, hCD_G]
  unfold refl30 P_R; rw [hdot]; simp only [show (2 : ℝ) * -(1 / 2) = -1 by norm_num, neg_smul, one_smul, sub_neg_eq_add]

lemma refl30_dot2 (u z : Plane) : dot2 u (refl30 z) = dot2 (refl30 u) z := by
  unfold refl30
  rw [dot2_sub_right, dot2_smul_right, dot2_sub_left, dot2_smul_left, dot2_comm nFA_R z, dot2_comm u nFA_R]; ring

lemma N_real_tau_eq_E3 : N_real tau_R = E3_R := by
  have hE3_DE : dot2 nDE_R E3_R = 1 / 2 := (lineInterReal_eq (by
    have hneg : (v2Cross nDEIv nEIv).2 < 0 := by decide +kernel
    have hR : ((v2Cross nDEIv nEIv).2 : ℝ) / (ONE : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hneg) one_pos_R
    linarith only [(inIv_v2Cross inVec2_nDE inVec2_nE).2, hR])).1
  have hM_DE : dot2 nDE_R Mmid_R = 1 / 2 := by
    have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hc : Real.cos (-2 * Real.pi / 3) = -(1 / 2) := by
      rw [show -2 * Real.pi / 3 = -(Real.pi - Real.pi / 3) by ring, Real.cos_neg, Real.cos_pi_sub, Real.cos_pi_div_three]
    have hs : Real.sin (-2 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
      rw [show -2 * Real.pi / 3 = -(Real.pi - Real.pi / 3) by ring, Real.sin_neg, Real.sin_pi_sub, Real.sin_pi_div_three]
    unfold dot2 nDE_R Mmid_R D1_R E1_R unitVec
    simp only [Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_re, Complex.add_im]
    rw [hc, hs]; field_simp [hs3]; ring
  have hperp : dot2 nDE_R (E3_R - Mmid_R) = 0 := by rw [dot2_sub_right, hE3_DE, hM_DE, sub_self]
  have hs3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hc : Real.cos (-2 * Real.pi / 3) = -(1 / 2) := by
    rw [show -2 * Real.pi / 3 = -(Real.pi - Real.pi / 3) by ring, Real.cos_neg, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hs : Real.sin (-2 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    rw [show -2 * Real.pi / 3 = -(Real.pi - Real.pi / 3) by ring, Real.sin_neg, Real.sin_pi_sub, Real.sin_pi_div_three]
  unfold dot2 nDE_R unitVec at hperp; rw [hc, hs] at hperp
  simp only [Complex.sub_re, Complex.sub_im] at hperp
  apply Complex.ext
  · unfold N_real tau_R dot2 uME_R
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, Complex.sub_re, Complex.sub_im]
    linear_combination (1 / 2) * hperp + ((E3_R.re - Mmid_R.re) / 4) * hs3sq
  · unfold N_real tau_R dot2 uME_R
    simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, Complex.sub_re, Complex.sub_im]
    linear_combination (Real.sqrt 3 / 2) * hperp + ((E3_R.im - Mmid_R.im) / 4) * hs3sq

private lemma unitVec_add_two_pi (θ : ℝ) : unitVec (θ + 2 * Real.pi) = unitVec θ := by
  apply Complex.ext <;> simp [unitVec, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma refl30_F3_eq_N_neg_tau : refl30 F3_R = N_real (-tau_R) := by
  have hN_eq : N_real (-tau_R) = refl60 E3_R := by rw [← N_real_tau_eq_E3, refl60_N_real]
  have hF3 : dot2 nEF_R F3_R = 1 / 2 ∧ dot2 nF_R F3_R = 1 / 2 := lineInterReal_eq (by
    have hp : (v2Cross nEFIv nFIv).2 < 0 := by decide +kernel
    have hR : ((v2Cross nEFIv nFIv).2 : ℝ) / (ONE : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hp) one_pos_R
    linarith only [(inIv_v2Cross inVec2_nEF inVec2_nF).2, hR])
  have hE3 : dot2 nDE_R E3_R = 1 / 2 ∧ dot2 nE_R E3_R = 1 / 2 := lineInterReal_eq (by
    have hp : (v2Cross nDEIv nEIv).2 < 0 := by decide +kernel
    have hR : ((v2Cross nDEIv nEIv).2 : ℝ) / (ONE : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hp) one_pos_R
    linarith only [(inIv_v2Cross inVec2_nDE inVec2_nE).2, hR])
  have href30_unit : ∀ θ : ℝ, refl30 (unitVec θ) = unitVec (Real.pi / 3 - θ) := by
    intro θ
    have hs3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hc : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
    apply Complex.ext
    · unfold refl30 nFA_R dot2 unitVec
      simp only [Complex.sub_re, Complex.smul_re, smul_eq_mul]
      rw [hc, hs, Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
    · unfold refl30 nFA_R dot2 unitVec
      simp only [Complex.sub_im, Complex.smul_im, smul_eq_mul]
      rw [hc, hs, Real.sin_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
      linear_combination -(Real.sin θ / 2) * hs3sq
  have href60_unit : ∀ θ : ℝ, refl60 (unitVec θ) = unitVec (2 * Real.pi / 3 - θ) := by
    intro θ
    have hc : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
    apply Complex.ext
    · rw [(refl60_re_im _).1]; unfold unitVec; dsimp only; rw [Real.cos_sub, hc, hs]; ring
    · rw [(refl60_re_im _).2]; unfold unitVec; dsimp only; rw [Real.sin_sub, hc, hs]; ring
  have hDE_1 : dot2 nDE_R (refl30 F3_R) = 1 / 2 := by
    rw [refl30_dot2]; unfold nDE_R; rw [href30_unit]
    have : Real.pi / 3 - (-2 * Real.pi / 3) = Real.pi := by ring
    rw [this]; exact hF3.1
  have hDE_2 : dot2 nDE_R (refl60 E3_R) = 1 / 2 := by
    rw [dot2_refl60]; unfold nDE_R; rw [href60_unit]
    have : 2 * Real.pi / 3 - (-2 * Real.pi / 3) = -2 * Real.pi / 3 + 2 * Real.pi := by ring
    rw [this, unitVec_add_two_pi]; exact hE3.1
  have hDp_1 : dot2 nDp_R (refl30 F3_R) = 1 / 2 := by
    rw [refl30_dot2]; unfold nDp_R; rw [href30_unit]
    have : Real.pi / 3 - degToRad (-457747) 5000 = degToRad 757747 5000 := by unfold degToRad; ring
    rw [this]; exact hF3.2
  have hDp_2 : dot2 nDp_R (refl60 E3_R) = 1 / 2 := by
    rw [dot2_refl60]; unfold nDp_R; rw [href60_unit]
    have : 2 * Real.pi / 3 - degToRad (-457747) 5000 = degToRad (-742253) 5000 + 2 * Real.pi := by unfold degToRad; ring
    rw [this, unitVec_add_two_pi]; exact hE3.2
  rw [hN_eq]
  have hdet_ne : cross2 nDE_R nDp_R ≠ 0 := by
    have hp : (v2Cross nDEIv nDpIv).1 > 0 := by decide +kernel
    have hR : (0 : ℝ) < ((v2Cross nDEIv nDpIv).1 : ℝ) / (ONE : ℝ) := div_pos (by exact_mod_cast hp) one_pos_R
    linarith only [(inIv_v2Cross inVec2_nDE inVec2_nDp).1, hR]
  set d := refl30 F3_R - refl60 E3_R
  have hz1 : dot2 nDE_R d = 0 := by rw [dot2_sub_right, hDE_1, hDE_2, sub_self]
  have hz2 : dot2 nDp_R d = 0 := by rw [dot2_sub_right, hDp_1, hDp_2, sub_self]
  have hdx : cross2 nDE_R nDp_R * d.re = 0 := by unfold dot2 at hz1 hz2; unfold cross2; linear_combination nDp_R.im * hz1 - nDE_R.im * hz2
  have hdy : cross2 nDE_R nDp_R * d.im = 0 := by unfold dot2 at hz1 hz2; unfold cross2; linear_combination -nDp_R.re * hz1 + nDE_R.re * hz2
  have hd0 : d = 0 := Complex.ext ((mul_eq_zero.mp hdx).resolve_left hdet_ne) ((mul_eq_zero.mp hdy).resolve_left hdet_ne)
  linear_combination hd0

lemma eq_circleCircleReal_true {c1 c2 p : Plane}
    (hd2_pos : 0 < ‖c2 - c1‖ ^ 2) (hd2_le : ‖c2 - c1‖ ^ 2 ≤ 4)
    (h1 : ‖p - c1‖ = 1) (h2 : ‖p - c2‖ = 1)
    (hside : cross2 (c2 - c1) (p - (c1 + c2) / 2) ≤ 0) :
    p = circleCircleReal c1 c2 true := by
  set dx := c2.re - c1.re; set dy := c2.im - c1.im
  set d2 := dx ^ 2 + dy ^ 2
  have hd2_eq : ‖c2 - c1‖ ^ 2 = d2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; dsimp only [d2, dx, dy]; ring
  rw [hd2_eq] at hd2_pos hd2_le
  set mx := (c1.re + c2.re) / 2; set my := (c1.im + c2.im) / 2
  set wx := p.re - mx; set wy := p.im - my
  have hp1 : (wx + dx / 2) ^ 2 + (wy + dy / 2) ^ 2 = 1 := by
    have : ‖p - c1‖ ^ 2 = 1 := by rw [h1, one_pow]
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at this
    dsimp only [wx, wy, mx, my, dx, dy]; nlinarith only [this]
  have hp2 : (wx - dx / 2) ^ 2 + (wy - dy / 2) ^ 2 = 1 := by
    have : ‖p - c2‖ ^ 2 = 1 := by rw [h2, one_pow]
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at this
    dsimp only [wx, wy, mx, my, dx, dy]; nlinarith only [this]
  have horth : dx * wx + dy * wy = 0 := by linarith only [hp1, hp2]
  have hwsq : wx ^ 2 + wy ^ 2 = 1 - d2 / 4 := by dsimp only [d2]; linarith only [hp1, hp2]
  have hcr : dx * wy - dy * wx ≤ 0 := by
    unfold cross2 at hside
    simp only [Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.add_re, Complex.add_im] at hside
    exact hside
  have hcr_sq : (dx * wy - dy * wx) ^ 2 = d2 * (1 - d2 / 4) := by
    have hid : (dx * wy - dy * wx) ^ 2 + (dx * wx + dy * wy) ^ 2 = (dx ^ 2 + dy ^ 2) * (wx ^ 2 + wy ^ 2) := by ring
    rw [horth, hwsq] at hid; dsimp only [d2]; linarith only [hid]
  set d := Real.sqrt d2; set h := Real.sqrt (1 - d2 / 4)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hd2_pos
  have hh_nn : 0 ≤ h := Real.sqrt_nonneg _
  have hcr_eq : dx * wy - dy * wx = -(h * d) := by
    have hsq2 : (h * d) ^ 2 = d2 * (1 - d2 / 4) := by
      rw [mul_pow, Real.sq_sqrt (by linarith only [hd2_le]), Real.sq_sqrt hd2_pos.le]; ring
    have hprod : (dx * wy - dy * wx + h * d) * (dx * wy - dy * wx - h * d) = 0 := by linarith only [hcr_sq, hsq2]
    rcases mul_eq_zero.mp hprod with hA | hB
    · linarith only [hA]
    · have : h * d = 0 := by nlinarith only [hcr, hB, hd_pos, hh_nn]
      linarith only [hB, this]
  have hwx : wx = (h / d) * dy := by
    have h1 : d2 * wx = -(dx * wy - dy * wx) * dy := by dsimp only [d2]; linear_combination dx * horth
    rw [hcr_eq] at h1
    have hdsq : d ^ 2 = d2 := Real.sq_sqrt hd2_pos.le
    rw [← hdsq] at h1
    have hmul : wx * d = h * dy := mul_left_cancel₀ hd_pos.ne' <| by linear_combination h1
    field_simp [hd_pos.ne']; linarith only [hmul]
  have hwy : wy = -(h / d) * dx := by
    have h1 : d2 * wy = (dx * wy - dy * wx) * dx := by dsimp only [d2]; linear_combination dy * horth
    rw [hcr_eq] at h1
    have hdsq : d ^ 2 = d2 := Real.sq_sqrt hd2_pos.le
    rw [← hdsq] at h1
    have hmul : wy * d = -(h * dx) := mul_left_cancel₀ hd_pos.ne' <| by linear_combination h1
    field_simp [hd_pos.ne']; linarith only [hmul]
  apply Complex.ext
  · unfold circleCircleReal; simp only [↓reduceIte]; dsimp only [wx, mx, dy, d, h] at hwx ⊢; linarith only [hwx]
  · unfold circleCircleReal; simp only [↓reduceIte]; dsimp only [wy, my, dx, d, h] at hwy ⊢; linarith only [hwy]

lemma X_real_neg_th_neg_tau_eq_P : X_real (-th_R) (-tau_R) = P_R := by
  have hth_nn : 0 ≤ th_R := th_R_pos.le
  have htau_nn : 0 ≤ tau_R := tau_R_pos.le
  have hg := stage2_global_props (s := -th_R) (t := -tau_R)
    ⟨le_refl _, by linarith only [hth_nn]⟩ ⟨le_refl _, by linarith only [htau_nn]⟩
  have hP_G : ‖P_R - L_real (-th_R)‖ = 1 := by
    rw [L_real_neg_th_eq_G]; unfold P_R nFA_R; simpa using norm_unitVec (2 * Real.pi / 3)
  have hP_N : ‖P_R - N_real (-tau_R)‖ = 1 := by
    rw [← refl30_G_eq_P, ← refl30_F3_eq_N_neg_tau, refl30_isometry, G_dist_F3]
  have hside : cross2 (N_real (-tau_R) - L_real (-th_R)) (P_R - (L_real (-th_R) + N_real (-tau_R)) / 2) ≤ 0 := by
    have hN := inVec2_N_real (inIv_neg inIv_tau)
    have hmid_in : inVec2 ((G_R + N_real (-tau_R)) / 2)
        (ivDivNat (ivAdd GIv.1 (N_iv (ivNeg tauIv)).1) 2,
         ivDivNat (ivAdd GIv.2 (N_iv (ivNeg tauIv)).2) 2) := by
      refine ⟨?_, ?_⟩
      · simpa [Complex.div_ofNat_re, Complex.add_re] using inIv_divNat (inIv_add inVec2_G.1 hN.1) (by decide : 0 < 2)
      · simpa [Complex.div_ofNat_im, Complex.add_im] using inIv_divNat (inIv_add inVec2_G.2 hN.2) (by decide : 0 < 2)
    have hcr := inIv_v2Cross (inVec2_sub hN inVec2_G) (inVec2_sub inVec2_P hmid_in)
    have hneg : (v2Cross (v2Sub (N_iv (ivNeg tauIv)) GIv)
        (v2Sub PIv (ivDivNat (ivAdd GIv.1 (N_iv (ivNeg tauIv)).1) 2,
                    ivDivNat (ivAdd GIv.2 (N_iv (ivNeg tauIv)).2) 2))).2 < 0 := by decide +kernel
    rw [L_real_neg_th_eq_G]
    exact le_trans hcr.2 (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast Int.le_of_lt hneg) one_pos_R.le)
  exact (eq_circleCircleReal_true hg.1.1 hg.1.2.le hP_G hP_N hside).symm

theorem stage2_f_nonneg {s t : ℝ} (hs : s ∈ Icc (-th_R) th_R) (ht : t ∈ Icc (-tau_R) tau_R) :
    0 ≤ dot2 (X_real s t - L_real s) uDC_R := by
  let f : ℝ → ℝ → ℝ := fun u v => dot2 (X_real u v - L_real u) uDC_R
  have hf00 : f (-th_R) (-tau_R) = 0 := by
    dsimp only [f]; rw [X_real_neg_th_neg_tau_eq_P, L_real_neg_th_eq_G]
    unfold P_R; rw [add_sub_cancel_left]
    unfold dot2 nFA_R uDC_R unitVec
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  have hft0 : 0 ≤ f (-th_R) t := by
    have hth_nn : 0 ≤ th_R := th_R_pos.le
    have hmono : MonotoneOn (fun v => f (-th_R) v) (Icc (-tau_R) tau_R) := by
      refine monoOn_of_hasDerivAt_nonneg (f' := fun v => dot2 (dXt_real (-th_R) v) uDC_R) ?_ ?_
      · intro v hv
        have hg := stage2_global_props ⟨le_refl _, by linarith only [hth_nn]⟩ hv
        have hd := hasDerivAt_X_real_t hg.1.1 hg.1.2 (ne_of_lt hg.2.2.2.2.1)
        have h1 := hasDerivAt_dot2_right (f := fun w => X_real (-th_R) w - L_real (-th_R)) uDC_R
          (hd.1.sub_const _) (hd.2.sub_const _)
        exact h1
      · intro v hv
        exact (stage2_global_props ⟨le_refl _, by linarith only [hth_nn]⟩ (Ioo_subset_Icc_self hv)).2.2.2.2.2.1.le
    rw [← hf00]
    exact hmono ⟨le_refl _, by linarith only [ht.1, ht.2]⟩ ht ht.1
  by_contra hneg
  push Not at hneg
  have hderiv_f : ∀ u ∈ Icc (-th_R) th_R,
      HasDerivAt (fun w => f w t) (dot2 (dXs_real u t - dL_real u) uDC_R) u := by
    intro u hu
    have hg := stage2_global_props hu ht
    have hX := hasDerivAt_X_real_s hg.1.1 hg.1.2 (ne_of_lt hg.2.2.2.2.1)
    have hL := hasDerivAt_L_real u
    have hdx : HasDerivAt (fun w => (X_real w t - L_real w).re) (dXs_real u t - dL_real u).re u := by
      convert hX.1.sub hL.1 using 1; simp [dL_real]
    have hdy : HasDerivAt (fun w => (X_real w t - L_real w).im) (dXs_real u t - dL_real u).im u := by
      convert hX.2.sub hL.2 using 1; simp [dL_real]
    exact hasDerivAt_dot2_right (f := fun w => X_real w t - L_real w) uDC_R hdx hdy
  have hcont_f : ContinuousOn (fun w => f w t) (Icc (-th_R) s) :=
    fun u hu => (hderiv_f u ⟨hu.1, le_trans hu.2 hs.2⟩).continuousAt.continuousWithinAt
  set S : Set ℝ := {u ∈ Icc (-th_R) s | 0 ≤ f u t}
  have hS_ne : S.Nonempty := ⟨-th_R, ⟨le_refl _, hs.1⟩, hft0⟩
  have hS_bdd : BddAbove S := ⟨s, fun _ hu => hu.1.2⟩
  set u0 : ℝ := sSup S
  have hu0_mem : u0 ∈ Icc (-th_R) s := ⟨le_csSup hS_bdd ⟨⟨le_refl _, hs.1⟩, hft0⟩, csSup_le hS_ne fun _ hu => hu.1.2⟩
  have hu0_cl : IsClosed S := by
    have h1 : S = Icc (-th_R) s ∩ (fun w => f w t) ⁻¹' Ici 0 := rfl
    rw [h1]
    exact hcont_f.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hu0_in : u0 ∈ S := hu0_cl.csSup_mem hS_ne hS_bdd
  have hu0_lt_s : u0 < s := lt_of_le_of_ne hu0_mem.2 fun heq => by linarith only [hu0_in.2, heq ▸ hneg]
  have hgt_neg : ∀ u ∈ Ioc u0 s, f u t < 0 := by
    intro u hu
    by_contra hnn; push Not at hnn
    have hmem : u ∈ S := ⟨⟨le_trans hu0_mem.1 hu.1.le, hu.2⟩, hnn⟩
    linarith only [le_csSup hS_bdd hmem, hu.1]
  have hfu0_eq0 : f u0 t = 0 := by
    refine le_antisymm ?_ hu0_in.2
    have htend : Filter.Tendsto (fun w => f w t) (nhdsWithin u0 (Ioi u0)) (nhds (f u0 t)) :=
      (hderiv_f u0 ⟨hu0_mem.1, le_trans hu0_mem.2 hs.2⟩).continuousAt.continuousWithinAt
    have hev : ∀ᶠ w in nhdsWithin u0 (Ioi u0), f w t ≤ 0 := by
      filter_upwards [Ioo_mem_nhdsGT hu0_lt_s] with w hw using (hgt_neg w ⟨hw.1, hw.2.le⟩).le
    exact le_of_tendsto htend hev
  have hd_u0 := hderiv_f u0 ⟨hu0_mem.1, le_trans hu0_mem.2 hs.2⟩
  have hg_u0 := stage2_global_props ⟨hu0_mem.1, le_trans hu0_mem.2 hs.2⟩ ht
  have hdXs_zero : dXs_real u0 t = 0 := by
    have hrs : dot2 (X_real u0 t - L_real u0) (dL_real u0) = 0 := by
      rw [dL_real_eq_smul_uDC, dot2_smul_right]; change _ * f u0 t = 0; rw [hfu0_eq0, mul_zero]
    apply Complex.ext <;> (unfold dXs_real; dsimp only; rw [hrs]; simp)
  have hderiv_pos : 0 < dot2 (dXs_real u0 t - dL_real u0) uDC_R := by
    rw [hdXs_zero, zero_sub, dot2_neg_left]; linarith only [hg_u0.2.2.1]
  have hslope := hd_u0.tendsto_slope_zero_right
  have hev_pos := hslope.eventually (Ioi_mem_nhds (show (0 : ℝ) < dot2 (dXs_real u0 t - dL_real u0) uDC_R from hderiv_pos))
  have hev_lt : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0), δ < s - u0 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hu0_lt_s))
  have hev_gt0 : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0), (0 : ℝ) < δ := self_mem_nhdsWithin
  obtain ⟨δ, ⟨hδ_pos, hδ_lt⟩, hδ_sl⟩ := ((hev_gt0.and hev_lt).and hev_pos).exists
  have hmem_u : u0 + δ ∈ Ioc u0 s := ⟨by linarith only [hδ_pos], by linarith only [hδ_lt]⟩
  have hneg_u := hgt_neg (u0 + δ) hmem_u
  have hpos_u : 0 < f (u0 + δ) t := by
    have h1 : 0 < δ⁻¹ * (f (u0 + δ) t - f u0 t) := by simpa [smul_eq_mul] using hδ_sl
    rw [hfu0_eq0, sub_zero] at h1
    have hinv : 0 < δ⁻¹ := inv_pos.mpr hδ_pos
    nlinarith only [h1, hinv]
  linarith only [hneg_u, hpos_u]

theorem dist_L_le_one_imp_le {s1 t1 u : ℝ}
    (hs1 : s1 ∈ Icc (-th_R) th_R) (ht1 : t1 ∈ Icc (-tau_R) tau_R)
    (hu : u ∈ Icc (-th_R) th_R) (hdist : ‖X_real s1 t1 - L_real u‖ ≤ 1) :
    u ≤ s1 := by
  by_contra hgt; push Not at hgt
  have hth_in := inIv_th
  have hg_s1 := stage2_global_props hs1 ht1
  have hX_L1 : ‖X_real s1 t1 - L_real s1‖ = 1 :=
    (circleCircleReal_dist_and_branch (flipSign := true) hg_s1.1.1 hg_s1.1.2.le).1
  have hf_nn := stage2_f_nonneg hs1 ht1
  let g : ℝ → ℝ := fun w => ‖X_real s1 t1 - L_real w‖ ^ 2
  have hg_deriv : ∀ w ∈ Icc s1 u,
      HasDerivAt g (-2 * dot2 (X_real s1 t1 - L_real w) (dL_real w)) w := by
    intro w _
    have hL := hasDerivAt_L_real w
    have hre := HasDerivAt.pow ((hasDerivAt_const w (X_real s1 t1).re).sub hL.1) 2
    have him := HasDerivAt.pow ((hasDerivAt_const w (X_real s1 t1).im).sub hL.2) 2
    convert hre.add him using 1
    · funext x; unfold g; rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      simp only [Pi.add_apply, Pi.pow_apply, Pi.sub_apply]; ring
    · unfold dot2 dL_real; simp only [Complex.sub_re, Complex.sub_im, Pi.sub_apply]; norm_num; ring
  have hg_strict : StrictMonoOn g (Icc s1 u) := by
    refine strictMonoOn_of_hasDerivAt_pos hg_deriv fun w hw => ?_
    have hwI : w ∈ Icc (-th_R) th_R := ⟨le_trans hs1.1 hw.1.le, le_trans hw.2.le hu.2⟩
    have hgw := stage2_global_props hwI ht1
    have hL_anti : StrictAntiOn (fun x => dot2 (L_real x) uDC_R) (Icc s1 w) := by
      refine strictAntiOn_of_hasDerivAt_neg (f' := fun x => dot2 (dL_real x) uDC_R)
        (fun x _ => hasDerivAt_dot2_right (f := L_real) uDC_R (hasDerivAt_L_real x).1 (hasDerivAt_L_real x).2) ?_
      intro x hx
      have hxI : x ∈ Icc (-th_R) th_R := ⟨le_trans hs1.1 hx.1.le, le_trans hx.2.le hwI.2⟩
      exact (stage2_global_props hxI ht1).2.2.1
    have hL_lt : dot2 (L_real w) uDC_R < dot2 (L_real s1) uDC_R :=
      hL_anti ⟨le_refl _, hw.1.le⟩ ⟨hw.1.le, le_refl _⟩ hw.1
    have hdot_pos : 0 < dot2 (X_real s1 t1 - L_real w) uDC_R := by
      have : X_real s1 t1 - L_real w = (X_real s1 t1 - L_real s1) + (L_real s1 - L_real w) := by ring
      have h2 : dot2 (L_real s1 - L_real w) uDC_R = dot2 (L_real s1) uDC_R - dot2 (L_real w) uDC_R := dot2_sub_left _ _ _
      rw [this, dot2_add_left, h2]; linarith only [hf_nn, hL_lt]
    rw [dL_real_eq_smul_uDC, dot2_smul_right]
    have hcoef : 0 < -2 * ((2 / Real.sqrt 3) * Real.sin (-(Real.pi / 6) - w)) := by
      have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have h2s : 0 < 2 / Real.sqrt 3 := div_pos (by norm_num) hs3
      nlinarith only [h2s, hgw.2.1]
    nlinarith only [hcoef, hdot_pos]
  have hlt := hg_strict ⟨le_refl _, hgt.le⟩ ⟨hgt.le, le_refl _⟩ hgt
  dsimp only [g] at hlt
  rw [hX_L1, one_pow] at hlt
  have hsq_le : ‖X_real s1 t1 - L_real u‖ ^ 2 ≤ 1 := by nlinarith only [hdist, norm_nonneg (X_real s1 t1 - L_real u)]
  linarith only [hlt, hsq_le]

theorem dist_N_le_one_imp_ge {s1 t1 v : ℝ}
    (hs1 : s1 ∈ Icc (-th_R) th_R) (ht1 : t1 ∈ Icc (-tau_R) tau_R)
    (hv : v ∈ Icc (-tau_R) tau_R) (hdist : ‖X_real s1 t1 - N_real v‖ ≤ 1) :
    t1 ≤ v := by
  by_contra hlt; push Not at hlt
  have hg_s1 := stage2_global_props hs1 ht1
  have hX_N1 : ‖X_real s1 t1 - N_real t1‖ = 1 :=
    (circleCircleReal_dist_and_branch (flipSign := true) hg_s1.1.1 hg_s1.1.2.le).2.1
  let g : ℝ → ℝ := fun w => ‖X_real s1 t1 - N_real w‖ ^ 2
  have hg_deriv : ∀ w : ℝ, HasDerivAt g (-2 * dot2 (X_real s1 t1 - N_real w) uME_R) w := by
    intro w
    have hN_re : HasDerivAt (fun x => (N_real x).re) uME_R.re w := by
      convert (hasDerivAt_const w Mmid_R.re).add ((hasDerivAt_id w).mul_const uME_R.re) using 1
      · funext x; simp [N_real, Complex.real_smul]
      · ring
    have hN_im : HasDerivAt (fun x => (N_real x).im) uME_R.im w := by
      convert (hasDerivAt_const w Mmid_R.im).add ((hasDerivAt_id w).mul_const uME_R.im) using 1
      · funext x; simp [N_real, Complex.real_smul]
      · ring
    have hsum := (HasDerivAt.pow ((hasDerivAt_const w (X_real s1 t1).re).sub hN_re) 2).add
                 (HasDerivAt.pow ((hasDerivAt_const w (X_real s1 t1).im).sub hN_im) 2)
    convert hsum using 1
    · funext x; unfold g; rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      simp only [Pi.add_apply, Pi.pow_apply, Pi.sub_apply]; ring
    · unfold dot2; simp only [Complex.sub_re, Complex.sub_im, Pi.sub_apply]; norm_num; ring
  have hg_anti : StrictAntiOn g (Icc v t1) := by
    refine strictAntiOn_of_hasDerivAt_neg (fun w _ => hg_deriv w) fun w hw => ?_
    have hwI : w ∈ Icc (-tau_R) tau_R := ⟨le_trans hv.1 hw.1.le, le_trans hw.2.le ht1.2⟩
    linarith only [hg_s1.2.2.2.1 w hwI]
  have hgt := hg_anti ⟨le_refl _, hlt.le⟩ ⟨hlt.le, le_refl _⟩ hlt
  dsimp only [g] at hgt
  rw [hX_N1, one_pow] at hgt
  have hsq_le : ‖X_real s1 t1 - N_real v‖ ^ 2 ≤ 1 := by nlinarith only [hdist, norm_nonneg (X_real s1 t1 - N_real v)]
  linarith only [hgt, hsq_le]

theorem dist_LK_le_one_imp_le {s u : ℝ}
    (hs : s ∈ Icc (-th_R) th_R) (hu : u ∈ Icc (-th_R) th_R)
    (hdist : ‖L_real s - refl60 (L_real (-u))‖ ≤ 1) :
    u ≤ s := by
  by_contra hgt; push Not at hgt
  have hO := one_pos_R
  have hth_in := inIv_th
  have hth_pos : 0 < th_R := th_R_pos
  have hex_cell8 : ∀ x ∈ Icc (-th_R) th_R,
      ∃ k < 8, inIv x ((ivDivNat (ivScaleInt thIv (Int.ofNat k - 4)) 4).1,
                       (ivDivNat (ivScaleInt thIv (Int.ofNat k - 4 + 1)) 4).2) := by
    intro x hx
    have hidx : ∃ k < 8, (((Int.ofNat k - 4 : Int) : ℝ) / 4) * th_R ≤ x ∧
        x ≤ (((Int.ofNat k - 4 + 1 : Int) : ℝ) / 4) * th_R := by
      set z : ℝ := (x / th_R + 1) * 4
      have hz0 : 0 ≤ z := by
        have : -1 ≤ x / th_R := by rw [le_div_iff₀ hth_pos]; linarith only [hx.1]
        dsimp only [z]; linarith only [this]
      have hz8 : z ≤ 8 := by
        have : x / th_R ≤ 1 := by rw [div_le_iff₀ hth_pos]; linarith only [hx.2]
        dsimp only [z]; linarith only [this]
      by_cases htop : z = 8
      · refine ⟨7, by decide, ?_, ?_⟩
        · have hxR : x = th_R := by
            have h1 : x / th_R = 1 := by dsimp only [z] at htop; linarith only [htop]
            simpa using (div_eq_iff hth_pos.ne').mp h1
          simp only [Int.ofNat_eq_natCast]; push_cast; linarith only [hxR, hth_pos]
        · simp only [Int.ofNat_eq_natCast]; push_cast; linarith only [hx.2]
      · set k : Nat := Nat.floor z
        have hk_lt : k < 8 := (Nat.floor_lt hz0).mpr (lt_of_le_of_ne hz8 htop)
        refine ⟨k, hk_lt, ?_, ?_⟩
        · have h1 : ((k : ℝ) - 4) / 4 ≤ x / th_R := by have := Nat.floor_le hz0; dsimp only [z] at this; linarith only [this]
          have h2 := (le_div_iff₀ hth_pos).mp h1; simp only [Int.ofNat_eq_natCast]; push_cast; linarith only [h2]
        · have h1 : x / th_R ≤ ((k : ℝ) - 4 + 1) / 4 := by have := Nat.lt_floor_add_one z; dsimp only [z] at this; linarith only [this]
          have h2 := (div_le_iff₀ hth_pos).mp h1; simp only [Int.ofNat_eq_natCast]; push_cast; linarith only [h2]
    obtain ⟨k, hk, hlo, hhi⟩ := hidx
    refine ⟨k, hk, ?_, ?_⟩
    · have hsc := inIv_divNat (inIv_scaleInt hth_in (Int.ofNat k - 4)) (by decide : 0 < 4)
      have h1 : (th_R * ((Int.ofNat k - 4 : Int) : ℝ)) / ((4 : Nat) : ℝ) = (((Int.ofNat k - 4 : Int) : ℝ) / 4) * th_R := by push_cast; ring
      rw [h1] at hsc; exact le_trans hsc.1 hlo
    · have hsc := inIv_divNat (inIv_scaleInt hth_in (Int.ofNat k - 4 + 1)) (by decide : 0 < 4)
      have h1 : (th_R * ((Int.ofNat k - 4 + 1 : Int) : ℝ)) / ((4 : Nat) : ℝ) = (((Int.ofNat k - 4 + 1 : Int) : ℝ) / 4) * th_R := by push_cast; ring
      rw [h1] at hsc; exact le_trans hhi hsc.2
  have hs2 := stage2_ok; unfold checkStage2 at hs2; simp only [Bool.and_eq_true] at hs2
  have hokLK := hs2.1.1.2
  let g : ℝ → ℝ := fun w => ‖L_real s - refl60 (L_real (-w))‖ ^ 2
  have hg_deriv : ∀ w : ℝ, HasDerivAt g (-2 * dot2 (L_real s - refl60 (L_real (-w))) (refl60 (-dL_real (-w)))) w := by
    intro w
    have hL := hasDerivAt_L_real (-w)
    have hneg : HasDerivAt (fun x : ℝ => -x) (-1) w := (hasDerivAt_id w).neg
    have hLm_re : HasDerivAt (fun x => (L_real (-x)).re) (-(dL_real (-w)).re) w := by
      convert hL.1.comp w hneg using 1
      · funext x; rfl
      · unfold dL_real; ring
    have hLm_im : HasDerivAt (fun x => (L_real (-x)).im) (-(dL_real (-w)).im) w := by
      convert hL.2.comp w hneg using 1
      · funext x; rfl
      · unfold dL_real; ring
    have hK_re : HasDerivAt (fun x => (refl60 (L_real (-x))).re) (refl60 (-dL_real (-w))).re w := by
      have h1 := ((hasDerivAt_const w (-(1 / 2 : ℝ))).mul hLm_re).add ((hasDerivAt_const w (Real.sqrt 3 / 2)).mul hLm_im)
      convert h1 using 1
      · funext x; rw [(refl60_re_im _).1]; simp only [Pi.add_apply, Pi.mul_apply]; ring
      · rw [(refl60_re_im _).1]; simp only [Complex.neg_re, Complex.neg_im]; ring
    have hK_im : HasDerivAt (fun x => (refl60 (L_real (-x))).im) (refl60 (-dL_real (-w))).im w := by
      have h1 := ((hasDerivAt_const w (Real.sqrt 3 / 2)).mul hLm_re).add ((hasDerivAt_const w (1 / 2 : ℝ)).mul hLm_im)
      convert h1 using 1
      · funext x; rw [(refl60_re_im _).2]; simp only [Pi.add_apply, Pi.mul_apply]; ring
      · rw [(refl60_re_im _).2]; simp only [Complex.neg_re, Complex.neg_im]; ring
    have hsum := (HasDerivAt.pow ((hasDerivAt_const w (L_real s).re).sub hK_re) 2).add
                 (HasDerivAt.pow ((hasDerivAt_const w (L_real s).im).sub hK_im) 2)
    convert hsum using 1
    · funext x; unfold g; rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      simp only [Pi.add_apply, Pi.pow_apply, Pi.sub_apply]; ring
    · unfold dot2; simp only [Complex.sub_re, Complex.sub_im, Pi.sub_apply]; norm_num; ring
  have hg_strict : StrictMonoOn g (Icc s u) := by
    refine strictMonoOn_of_hasDerivAt_pos (fun w _ => hg_deriv w) fun w hw => ?_
    have hwI : w ∈ Icc (-th_R) th_R := ⟨le_trans hs.1 hw.1.le, le_trans hw.2.le hu.2⟩
    obtain ⟨ks, hks, hs_in⟩ := hex_cell8 s hs
    obtain ⟨ku, hku, hu_in⟩ := hex_cell8 w hwI
    have hc_s := checkAllRange_sound hokLK ks hks
    set sB : Iv := ((ivDivNat (ivScaleInt thIv (Int.ofNat ks - 4)) 4).1,
                    (ivDivNat (ivScaleInt thIv (Int.ofNat ks - 4 + 1)) 4).2)
    set ls := L_iv sB
    have hls_ok : ls.2 = true := by
      by_contra hf; have hbf := Bool.eq_false_iff.mpr hf
      change (if !ls.2 = true then false else _) = true at hc_s
      rw [hbf] at hc_s; simp at hc_s
    have hls_f : (!ls.2) = false := by simp [hls_ok]
    simp only [sB, ls, hls_f, Bool.false_eq_true, ↓reduceIte] at hc_s
    have hc_u := checkAllRange_sound hc_s ku hku
    set uB : Iv := ((ivDivNat (ivScaleInt thIv (Int.ofNat ku - 4)) 4).1,
                    (ivDivNat (ivScaleInt thIv (Int.ofNat ku - 4 + 1)) 4).2)
    set phiMu := ivAdd (ivNeg (ivDivNat PI_IV 6)) uB
    set cs := ivCosSin phiMu
    set lmu := L_iv (ivNeg uB)
    have hok2 : cs.2 = true ∧ lmu.2 = true := by
      by_contra hbad
      have hcond : (!cs.2 || !lmu.2) = true := by
        by_cases h1 : cs.2 = true
        · have h2 : lmu.2 = false := Bool.eq_false_iff.mpr (fun h => hbad ⟨h1, h⟩)
          simp [h1, h2]
        · have hbf := Bool.eq_false_iff.mpr h1; simp [hbf]
      simp only [uB, phiMu, cs, lmu, hcond, ↓reduceIte] at hc_u; cases hc_u
    have hbf2 : (!cs.2 || !lmu.2) = false := by simp [hok2.1, hok2.2]
    simp only [uB, phiMu, cs, lmu, hbf2, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hc_u
    have hLs_in := inVec2_L_real hs_in hls_ok
    have hLmu_in := inVec2_L_real (inIv_neg hu_in) hok2.2
    have hphi_in : inIv (-(Real.pi / 6) - (-w)) phiMu := by
      rw [sub_neg_eq_add]; exact inIv_add (inIv_neg (inIv_divNat pi_in_PI_IV (by decide : 0 < 6))) hu_in
    have hsin_in := (inIv_cosSin hphi_in hok2.1).2
    have hdLmu_in : inVec2 (-dL_real (-w)) (ivNeg cs.1.2, ivNeg (ivMul cs.1.2 INV_S3_IV)) := by
      refine ⟨inIv_neg hsin_in, ?_⟩
      unfold dL_real; simp only [Complex.neg_im]; rw [div_eq_mul_one_div]
      exact inIv_neg (inIv_mul hsin_in inv_sqrt3_in_INV_S3_IV)
    have hdK_in := inVec2_v2Refl60 hdLmu_in
    have hK_in := inVec2_v2Refl60 hLmu_in
    have hder_in := inIv_scaleInt (inIv_v2Dot (inVec2_sub hLs_in hK_in) hdK_in) (-2)
    have hR : (0 : ℝ) < ((ivScaleInt (v2Dot (v2Sub ls.1 (v2Refl60 lmu.1))
        (v2Refl60 (ivNeg cs.1.2, ivNeg (ivMul cs.1.2 INV_S3_IV)))) (-2)).1 : ℝ) / (ONE : ℝ) :=
      div_pos (by exact_mod_cast hc_u) hO
    have hcast : ((-2 : Int) : ℝ) = -2 := by norm_num
    rw [hcast] at hder_in
    linarith only [hder_in.1, hR]
  have hlt := hg_strict ⟨le_refl _, hgt.le⟩ ⟨hgt.le, le_refl _⟩ hgt
  dsimp only [g] at hlt
  rw [refl60_L_dist_one s, one_pow] at hlt
  have hsq_le : ‖L_real s - refl60 (L_real (-u))‖ ^ 2 ≤ 1 := by
    nlinarith only [hdist, norm_nonneg (L_real s - refl60 (L_real (-u)))]
  linarith only [hlt, hsq_le]


def inAH_right (p : Plane) : Prop :=
  cross2 vLT_R (p - Lth_R) < 0 ∨ cBase_R < dot2 nBase_R p

def below_GammaR (p : Plane) : Prop :=
  0 < cross2 vLT_R (p - Lth_R) ∧ dot2 nBase_R p < cBase_R

def inAH_st (s t : ℝ) : Prop :=
  if 0 < s then inAH_right (X_real s t)
  else if s < 0 then below_GammaR (X_real (-s) (-t))
  else 0 < t

def inAHstar_st (s t : ℝ) : Prop :=
  inAH_st s t ∨ cStar_R < dot2 nStar_R (X_real s t)

lemma inAH_st_mutual_exclusion (s t : ℝ) : ¬ (inAH_st s t ∧ inAH_st (-s) (-t)) := by
  intro ⟨h1, h2⟩
  unfold inAH_st at h1 h2
  rcases lt_trichotomy s 0 with hlt | rfl | hgt
  · have hns : ¬ (0 < s) := by linarith only [hlt]
    have hpos : 0 < -s := by linarith only [hlt]
    simp only [hns, hlt, hpos, ↓reduceIte] at h1 h2
    rcases h2 with h | h <;> linarith only [h1.1, h1.2, h]
  · simp only [lt_irrefl, neg_zero, ↓reduceIte] at h1 h2
    linarith only [h1, h2]
  · have hns : ¬ (0 < -s) := by linarith only [hgt]
    have hneg : -s < 0 := by linarith only [hgt]
    simp only [hgt, hns, hneg, neg_neg, ↓reduceIte] at h1 h2
    rcases h1 with h | h <;> linarith only [h2.1, h2.2, h]

private def gridSub (lo hi : Int) (n k : Nat) : Iv :=
  (divFloorNat (lo * Int.ofNat n + Int.ofNat k * (hi - lo)) n,
   divCeilNat (lo * Int.ofNat n + Int.ofNat (k + 1) * (hi - lo)) n)

private lemma gridSub_cover {x : ℝ} {lo hi : Int} {n : Nat} (hn : 0 < n) (hlt : lo < hi) (hx : inIv x (lo, hi)) :
    ∃ k < n, inIv x (gridSub lo hi n k) := by
  have hO := one_pos_R
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlo : (lo : ℝ) < (hi : ℝ) := by exact_mod_cast hlt
  have hlen : 0 < ((hi : ℝ) - (lo : ℝ)) / (ONE : ℝ) := div_pos (by linarith only [hlo]) hO
  set u : ℝ := (x - (lo : ℝ) / (ONE : ℝ)) / (((hi : ℝ) - (lo : ℝ)) / (ONE : ℝ)) * (n : ℝ)
  have hu0 : 0 ≤ u := by
    dsimp only [u]; exact mul_nonneg (div_nonneg (by linarith only [hx.1]) hlen.le) hnR.le
  have hun : u ≤ (n : ℝ) := by
    have h1 : (x - (lo : ℝ) / (ONE : ℝ)) / (((hi : ℝ) - (lo : ℝ)) / (ONE : ℝ)) ≤ 1 := by
      rw [div_le_one hlen, sub_div]; linarith only [hx.2]
    dsimp only [u]; nlinarith only [h1, hnR]
  have hbound : ∀ k < n,
      (k : ℝ) ≤ u → u ≤ (k : ℝ) + 1 → inIv x (gridSub lo hi n k) := by
    intro k hk hku1 hku2
    have hlo_eq : ((lo : ℝ) * (n : ℝ) + (k : ℝ) * ((hi : ℝ) - (lo : ℝ))) / ((n : ℝ) * (ONE : ℝ)) ≤ x := by
      have h1 : (k : ℝ) / (n : ℝ) ≤ (x - (lo : ℝ) / (ONE : ℝ)) / (((hi : ℝ) - (lo : ℝ)) / (ONE : ℝ)) := by
        rw [div_le_iff₀ hnR]; dsimp only [u] at hku1; linarith only [hku1]
      have h2 := (le_div_iff₀ hlen).mp h1
      have h3 : ((lo : ℝ) * (n : ℝ) + (k : ℝ) * ((hi : ℝ) - (lo : ℝ))) / ((n : ℝ) * (ONE : ℝ)) =
          (lo : ℝ) / (ONE : ℝ) + (k : ℝ) / (n : ℝ) * (((hi : ℝ) - (lo : ℝ)) / (ONE : ℝ)) := by
        field_simp [hnR.ne', hO.ne']
      linarith only [h2, h3]
    have hhi_eq : x ≤ ((lo : ℝ) * (n : ℝ) + ((k : ℝ) + 1) * ((hi : ℝ) - (lo : ℝ))) / ((n : ℝ) * (ONE : ℝ)) := by
      have h1 : (x - (lo : ℝ) / (ONE : ℝ)) / (((hi : ℝ) - (lo : ℝ)) / (ONE : ℝ)) ≤ ((k : ℝ) + 1) / (n : ℝ) := by
        rw [le_div_iff₀ hnR]; dsimp only [u] at hku2; linarith only [hku2]
      have h2 := (div_le_iff₀ hlen).mp h1
      have h3 : ((lo : ℝ) * (n : ℝ) + ((k : ℝ) + 1) * ((hi : ℝ) - (lo : ℝ))) / ((n : ℝ) * (ONE : ℝ)) =
          (lo : ℝ) / (ONE : ℝ) + ((k : ℝ) + 1) / (n : ℝ) * (((hi : ℝ) - (lo : ℝ)) / (ONE : ℝ)) := by
        field_simp [hnR.ne', hO.ne']
      linarith only [h2, h3]
    refine ⟨?_, ?_⟩
    · have hfl := divFloorNat_le (lo * Int.ofNat n + Int.ofNat k * (hi - lo)) hn
      have h1 : ((divFloorNat (lo * Int.ofNat n + Int.ofNat k * (hi - lo)) n : Int) : ℝ) / (ONE : ℝ) ≤
          ((lo : ℝ) * (n : ℝ) + (k : ℝ) * ((hi : ℝ) - (lo : ℝ))) / ((n : ℝ) * (ONE : ℝ)) := by
        rw [div_le_div_iff₀ hO (mul_pos hnR hO)]
        simp only [Int.ofNat_eq_natCast] at hfl ⊢
        push_cast at hfl; nlinarith only [hfl, hO]
      exact le_trans h1 hlo_eq
    · have hcl := le_divCeilNat (lo * Int.ofNat n + Int.ofNat (k + 1) * (hi - lo)) hn
      have h1 : ((lo : ℝ) * (n : ℝ) + ((k : ℝ) + 1) * ((hi : ℝ) - (lo : ℝ))) / ((n : ℝ) * (ONE : ℝ)) ≤
          ((divCeilNat (lo * Int.ofNat n + Int.ofNat (k + 1) * (hi - lo)) n : Int) : ℝ) / (ONE : ℝ) := by
        rw [div_le_div_iff₀ (mul_pos hnR hO) hO]
        simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one] at hcl ⊢
        push_cast at hcl; nlinarith only [hcl, hO]
      exact le_trans hhi_eq h1
  by_cases htop : u = (n : ℝ)
  · refine ⟨n - 1, by omega, hbound (n - 1) (by omega) ?_ ?_⟩
    · have : ((n - 1 : Nat) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
      linarith only [htop, this]
    · have : ((n - 1 : Nat) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
      linarith only [htop, this]
  · set k : Nat := Nat.floor u
    exact ⟨k, (Nat.floor_lt hu0).mpr (lt_of_le_of_ne hun htop), hbound k ((Nat.floor_lt hu0).mpr (lt_of_le_of_ne hun htop)) (Nat.floor_le hu0) (Nat.lt_floor_add_one u).le⟩

private theorem stage2_extra_pts :
    decide ((v2Dot nBaseIv UALONG_IV).1 > 0 &&
            (v2Dot UALONG_IV QRIv).2 < (v2Dot UALONG_IV LthIv).1 &&
            (v2Dot UALONG_IV X00Iv).2 < (v2Dot UALONG_IV LthIv).1 &&
            (v2Cross vLTIv (v2Sub X00Iv LthIv)).1 > 0) = true := by decide +kernel

private theorem stage2_extra_grid_all :
    checkAllRange 4 (fun ks =>
      let sB := gridSub (-thIv.2) thIv.2 4 ks
      checkAllRange 4 (fun kt =>
        let tB := gridSub (-tauIv.2) tauIv.2 4 kt
        let px := X_iv sB tB
        px.2 && decide ((v2Dot nBaseIv (v2Sub px.1 LthIv)).1 > 0 &&
                        (v2Dot NSTAR_IV (v2Sub px.1 (N_iv tB))).1 > 0))) = true := by decide +kernel

private theorem stage2_extra_grid_s0 :
    checkAllRange 4 (fun kt =>
      let tB := gridSub (-tauIv.2) tauIv.2 4 kt
      let px := X_iv ZERO_IV tB
      let l0 := L_iv ZERO_IV
      px.2 && l0.2 && decide ((v2Dot NSTAR_IV (v2Sub px.1 l0.1)).1 > 0)) = true := by decide +kernel

private theorem stage2_extra_grid_quad4 :
    checkAllRange 4 (fun ks =>
      let sB := gridSub 0 thIv.2 4 ks
      checkAllRange 4 (fun kt =>
        let tB := gridSub (-tauIv.2) 0 4 kt
        let px := X_iv sB tB
        px.2 && decide ((v2Cross vLTIv (v2Sub px.1 LthIv)).1 > 0))) = true := by decide +kernel

private lemma stage2_nBase_sub_Lth_pos {s t : ℝ} (hs : s ∈ Icc (-th_R) th_R) (ht : t ∈ Icc (-tau_R) tau_R) :
    0 < dot2 nBase_R (X_real s t - Lth_R) ∧ 0 < dot2 nStar_R (X_real s t - N_real t) := by
  have hO := one_pos_R
  have hltS : -thIv.2 < thIv.2 := by decide +kernel
  have hltT : -tauIv.2 < tauIv.2 := by decide +kernel
  have hs_in : inIv s (-thIv.2, thIv.2) := ⟨by rw [Int.cast_neg, neg_div]; linarith only [hs.1, inIv_th.2], le_trans hs.2 inIv_th.2⟩
  have ht_in : inIv t (-tauIv.2, tauIv.2) := ⟨by rw [Int.cast_neg, neg_div]; linarith only [ht.1, inIv_tau.2], le_trans ht.2 inIv_tau.2⟩
  obtain ⟨ks, hks, hsB⟩ := gridSub_cover (by decide : 0 < 4) hltS hs_in
  obtain ⟨kt, hkt, htB⟩ := gridSub_cover (by decide : 0 < 4) hltT ht_in
  have hc := checkAllRange_sound (checkAllRange_sound stage2_extra_grid_all ks hks) kt hkt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have hX := inVec2_X_real hsB htB hc.1
  exact ⟨lt_of_lt_of_le (div_pos (by exact_mod_cast hc.2.1) hO) (inIv_v2Dot inVec2_nBase (inVec2_sub hX inVec2_Lth)).1,
         lt_of_lt_of_le (div_pos (by exact_mod_cast hc.2.2) hO) (inIv_v2Dot inVec2_nStar (inVec2_sub hX (inVec2_N_real htB))).1⟩

private lemma stage2_nStar_sub_L0_pos {t : ℝ} (ht : t ∈ Icc (-tau_R) tau_R) :
    0 < dot2 nStar_R (X_real 0 t - L_real 0) := by
  have hO := one_pos_R
  have hltT : -tauIv.2 < tauIv.2 := by decide +kernel
  have ht_in : inIv t (-tauIv.2, tauIv.2) := ⟨by rw [Int.cast_neg, neg_div]; linarith only [ht.1, inIv_tau.2], le_trans ht.2 inIv_tau.2⟩
  obtain ⟨kt, hkt, htB⟩ := gridSub_cover (by decide : 0 < 4) hltT ht_in
  have hc := checkAllRange_sound stage2_extra_grid_s0 kt hkt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have hX := inVec2_X_real inIv_zero htB hc.1.1
  have hL := inVec2_L_real inIv_zero hc.1.2
  exact lt_of_lt_of_le (div_pos (by exact_mod_cast hc.2) hO) (inIv_v2Dot inVec2_nStar (inVec2_sub hX hL)).1

private lemma stage2_cross2_vLT_pos_quad4 {s t : ℝ} (hs : s ∈ Icc 0 th_R) (ht : t ∈ Icc (-tau_R) 0) :
    0 < cross2 vLT_R (X_real s t - Lth_R) := by
  have hO := one_pos_R
  have hltS : (0 : Int) < thIv.2 := by decide +kernel
  have hltT : -tauIv.2 < (0 : Int) := by decide +kernel
  have hs_in : inIv s (0, thIv.2) := ⟨by simp; exact hs.1, le_trans hs.2 inIv_th.2⟩
  have ht_in : inIv t (-tauIv.2, 0) := ⟨by rw [Int.cast_neg, neg_div]; linarith only [ht.1, inIv_tau.2], by simp; exact ht.2⟩
  obtain ⟨ks, hks, hsB⟩ := gridSub_cover (by decide : 0 < 4) hltS hs_in
  obtain ⟨kt, hkt, htB⟩ := gridSub_cover (by decide : 0 < 4) hltT ht_in
  have hc := checkAllRange_sound (checkAllRange_sound stage2_extra_grid_quad4 ks hks) kt hkt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have hX := inVec2_X_real hsB htB hc.1
  exact lt_of_lt_of_le (div_pos (by exact_mod_cast hc.2) hO) (inIv_v2Cross inVec2_vLT (inVec2_sub hX inVec2_Lth)).1

lemma dot2_nBase_X_anti_s {t : ℝ} (ht : t ∈ Icc (-tau_R) tau_R) :
    AntitoneOn (fun s => dot2 nBase_R (X_real s t)) (Icc (-th_R) th_R) := by
  refine antiOn_of_hasDerivAt_nonpos (f' := fun s => dot2 nBase_R (dXs_real s t)) ?_ ?_
  · intro s hs
    have hg := stage2_global_props hs ht
    have hX := hasDerivAt_X_real_s hg.1.1 hg.1.2 (ne_of_lt hg.2.2.2.2.1)
    exact hasDerivAt_dot2_const (f := fun u => X_real u t) nBase_R hX.1 hX.2
  · intro s hs
    have hsI := Ioo_subset_Icc_self hs
    have hg := stage2_global_props hsI ht
    have hdot_eq : dot2 nBase_R (dXs_real s t) =
        (dot2 (X_real s t - L_real s) (dL_real s) / cross2 (X_real s t - L_real s) (X_real s t - N_real t)) *
        cross2 nBase_R (X_real s t - N_real t) := by
      unfold dXs_real dot2 cross2; dsimp only; ring
    rw [hdot_eq]
    have hrs_le : dot2 (X_real s t - L_real s) (dL_real s) ≤ 0 := by
      rw [dL_real_eq_smul_uDC, dot2_smul_right]
      have hcoef : (2 / Real.sqrt 3) * Real.sin (-(Real.pi / 6) - s) ≤ 0 := by
        have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        nlinarith only [div_pos (by norm_num : (0 : ℝ) < 2) hs3, hg.2.1]
      exact mul_nonpos_of_nonpos_of_nonneg hcoef (stage2_f_nonneg hsI ht)
    have hq_nn : 0 ≤ dot2 (X_real s t - L_real s) (dL_real s) / cross2 (X_real s t - L_real s) (X_real s t - N_real t) :=
      div_nonneg_of_nonpos hrs_le hg.2.2.2.2.1.le
    exact mul_nonpos_of_nonneg_of_nonpos hq_nn hg.2.2.2.2.2.2.2.2.le

lemma dot2_nStar_X_anti_s {t : ℝ} (ht : t ∈ Icc (-tau_R) tau_R) :
    AntitoneOn (fun s => dot2 nStar_R (X_real s t)) (Icc (-th_R) th_R) := by
  refine antiOn_of_hasDerivAt_nonpos (f' := fun s => dot2 nStar_R (dXs_real s t)) ?_ ?_
  · intro s hs
    have hg := stage2_global_props hs ht
    have hX := hasDerivAt_X_real_s hg.1.1 hg.1.2 (ne_of_lt hg.2.2.2.2.1)
    exact hasDerivAt_dot2_const (f := fun u => X_real u t) nStar_R hX.1 hX.2
  · intro s hs
    have hsI := Ioo_subset_Icc_self hs
    have hg := stage2_global_props hsI ht
    have hdot_eq : dot2 nStar_R (dXs_real s t) =
        (dot2 (X_real s t - L_real s) (dL_real s) / cross2 (X_real s t - L_real s) (X_real s t - N_real t)) *
        cross2 nStar_R (X_real s t - N_real t) := by
      unfold dXs_real dot2 cross2; dsimp only; ring
    rw [hdot_eq]
    have hrs_le : dot2 (X_real s t - L_real s) (dL_real s) ≤ 0 := by
      rw [dL_real_eq_smul_uDC, dot2_smul_right]
      have hcoef : (2 / Real.sqrt 3) * Real.sin (-(Real.pi / 6) - s) ≤ 0 := by
        have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        nlinarith only [div_pos (by norm_num : (0 : ℝ) < 2) hs3, hg.2.1]
      exact mul_nonpos_of_nonpos_of_nonneg hcoef (stage2_f_nonneg hsI ht)
    have hq_nn : 0 ≤ dot2 (X_real s t - L_real s) (dL_real s) / cross2 (X_real s t - L_real s) (X_real s t - N_real t) :=
      div_nonneg_of_nonpos hrs_le hg.2.2.2.2.1.le
    exact mul_nonpos_of_nonneg_of_nonpos hq_nn hg.2.2.2.2.2.2.2.1.le

lemma dot2_nBase_ge_of_cross2_zero {s t : ℝ} (hs : s ∈ Icc (-th_R) th_R) (ht : t ∈ Icc (-tau_R) tau_R)
    (hcr : cross2 vLT_R (X_real s t - Lth_R) = 0) :
    cBase_R ≤ dot2 nBase_R (X_real s t) ∧ (s < th_R → cBase_R < dot2 nBase_R (X_real s t)) := by
  have hO := one_pos_R
  have hth_in := inIv_th; have htau_in := inIv_tau
  have hdist_ge : 1 ≤ ‖X_real s t - Lth_R‖ := by
    by_contra hlt; push Not at hlt
    have hle := dist_L_le_one_imp_le hs ht ⟨by linarith only [hs.1, hs.2], le_refl _⟩ hlt.le
    have hseq : s = th_R := le_antisymm hs.2 hle
    subst hseq
    have hg := stage2_global_props hs ht
    have heq1 := (circleCircleReal_dist_and_branch (flipSign := true) hg.1.1 hg.1.2.le).1
    unfold X_real Lth_R at hlt; linarith only [hlt, heq1]
  have hdist_gt : s < th_R → 1 < ‖X_real s t - Lth_R‖ := by
    intro hlt_s
    by_contra hle; push Not at hle
    have := dist_L_le_one_imp_le hs ht ⟨by linarith only [hs.1, hs.2], le_refl _⟩ hle
    linarith only [hlt_s, this]
  have hdot_pos : 0 < dot2 nBase_R (X_real s t - Lth_R) := (stage2_nBase_sub_Lth_pos hs ht).1
  have hnB_norm : ‖nBase_R‖ = 1 := Tah_dist_and_perp.1
  have hpyth : (dot2 nBase_R (X_real s t - Lth_R)) ^ 2 + (cross2 nBase_R (X_real s t - Lth_R)) ^ 2 =
      ‖nBase_R‖ ^ 2 * ‖X_real s t - Lth_R‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    unfold dot2 cross2; ring
  have hcr' : cross2 nBase_R (X_real s t - Lth_R) = 0 := hcr
  rw [hcr', hnB_norm, one_pow, one_mul] at hpyth
  have hdot_eq : dot2 nBase_R (X_real s t - Lth_R) = ‖X_real s t - Lth_R‖ := by
    nlinarith only [hpyth, hdot_pos, norm_nonneg (X_real s t - Lth_R)]
  have hcBase_eq : cBase_R = dot2 nBase_R Lth_R + 1 := by
    have h1 := dot2_nBase_Tah
    have h2 : dot2 nBase_R (Tah_R - Lth_R) = 1 := by
      unfold nBase_R; rw [dot2_self, Tah_dist_and_perp.1, one_pow]
    rw [dot2_sub_right] at h2; linarith only [h1, h2]
  have hsplit : dot2 nBase_R (X_real s t) = dot2 nBase_R Lth_R + ‖X_real s t - Lth_R‖ := by
    rw [← hdot_eq, dot2_sub_right]; ring
  exact ⟨by linarith only [hsplit, hcBase_eq, hdist_ge], fun h => by linarith only [hsplit, hcBase_eq, hdist_gt h]⟩

lemma deriv_t_dot2_nBase_pos_on_seg {s t : ℝ} (hs : s ∈ Icc (-th_R) th_R) (ht : t ∈ Icc (-tau_R) tau_R)
    (hs_lt : s < th_R) (_hnb : dot2 nBase_R (X_real s t) = cBase_R) (hcr : 0 ≤ cross2 vLT_R (X_real s t - Lth_R)) :
    0 < dot2 nBase_R (dXt_real s t) := by
  have hO := one_pos_R
  have hg := stage2_global_props hs ht
  have hdot_eq : dot2 nBase_R (dXt_real s t) =
      (dot2 (X_real s t - N_real t) uME_R / (-cross2 (X_real s t - L_real s) (X_real s t - N_real t))) *
      cross2 nBase_R (X_real s t - L_real s) := by
    have hdet_ne : cross2 (X_real s t - L_real s) (X_real s t - N_real t) ≠ 0 := ne_of_lt hg.2.2.2.2.1
    unfold cross2 at hdet_ne; unfold dXt_real dot2 cross2; dsimp only; field_simp [hdet_ne]; ring
  rw [hdot_eq]
  have hfac : 0 < dot2 (X_real s t - N_real t) uME_R / (-cross2 (X_real s t - L_real s) (X_real s t - N_real t)) :=
    div_pos (hg.2.2.2.1 t ht) (by linarith only [hg.2.2.2.2.1])
  have hcr_L : 0 < cross2 nBase_R (Lth_R - L_real s) := by
    have hs2 := stage2_ok; unfold checkStage2 at hs2; simp only [Bool.and_eq_true, decide_eq_true_eq] at hs2
    have hneg_uDC : inVec2 (-uDC_R) (v2Neg uDCIv) := ⟨inIv_neg inVec2_uDC.1, inIv_neg inVec2_uDC.2⟩
    have hcr_neg_uDC : 0 < cross2 nBase_R (-uDC_R) :=
      lt_of_lt_of_le (div_pos (by exact_mod_cast hs2.1.2.2) hO) (inIv_v2Cross inVec2_nBase hneg_uDC).1
    have hCD_diff : dot2 nCD_R (Lth_R - L_real s) = 0 := by
      unfold Lth_R; rw [dot2_sub_right, L_real_on_CD, L_real_on_CD, sub_self]
    have hc_pos : 0 < dot2 (L_real s - Lth_R) uDC_R := by
      have hL_anti : StrictAntiOn (fun x => dot2 (L_real x) uDC_R) (Icc s th_R) := by
        refine strictAntiOn_of_hasDerivAt_neg (f' := fun x => dot2 (dL_real x) uDC_R)
          (fun x _ => hasDerivAt_dot2_right (f := L_real) uDC_R (hasDerivAt_L_real x).1 (hasDerivAt_L_real x).2) ?_
        intro x hx
        have hxI : x ∈ Icc (-th_R) th_R := ⟨le_trans hs.1 hx.1.le, hx.2.le⟩
        exact (stage2_global_props hxI ht).2.2.1
      have := hL_anti ⟨le_refl _, hs_lt.le⟩ ⟨hs_lt.le, le_refl _⟩ hs_lt
      unfold Lth_R; rw [dot2_sub_left]; dsimp only at this; linarith only [this]
    have hvec : Lth_R - L_real s = (dot2 (L_real s - Lth_R) uDC_R) • (-uDC_R) := by
      have hs3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hc : Real.cos (-Real.pi / 3) = 1 / 2 := by rw [show -Real.pi / 3 = -(Real.pi / 3) by ring, Real.cos_neg, Real.cos_pi_div_three]
      have hsi : Real.sin (-Real.pi / 3) = -(Real.sqrt 3 / 2) := by rw [show -Real.pi / 3 = -(Real.pi / 3) by ring, Real.sin_neg, Real.sin_pi_div_three]
      unfold dot2 nCD_R unitVec at hCD_diff; rw [hc, hsi] at hCD_diff
      simp only [Complex.sub_re, Complex.sub_im] at hCD_diff
      apply Complex.ext
      · simp only [Complex.smul_re, smul_eq_mul, Complex.neg_re, dot2, uDC_R, Complex.sub_re, Complex.sub_im]
        linear_combination (1 / 2) * hCD_diff - ((Lth_R.re - (L_real s).re) / 4) * hs3sq
      · simp only [Complex.smul_im, smul_eq_mul, Complex.neg_im, dot2, uDC_R, Complex.sub_re, Complex.sub_im]
        linear_combination -(Real.sqrt 3 / 2) * hCD_diff - ((Lth_R.im - (L_real s).im) / 4) * hs3sq
    rw [hvec, cross2_smul_right]
    exact mul_pos hc_pos hcr_neg_uDC
  have hcr_tot : 0 < cross2 nBase_R (X_real s t - L_real s) := by
    have hsplit : cross2 nBase_R (X_real s t - L_real s) =
        cross2 nBase_R (X_real s t - Lth_R) + cross2 nBase_R (Lth_R - L_real s) := by
      unfold cross2; simp only [Complex.sub_re, Complex.sub_im]; ring
    have hcr' : 0 ≤ cross2 nBase_R (X_real s t - Lth_R) := hcr
    linarith only [hsplit, hcr', hcr_L]
  exact mul_pos hfac hcr_tot

theorem inAH_right_upward_closed {s s' t t' : ℝ}
    (hs : s ∈ Icc (-th_R) th_R) (hs' : s' ∈ Icc (-th_R) th_R)
    (ht : t ∈ Icc (-tau_R) tau_R) (ht' : t' ∈ Icc (-tau_R) tau_R)
    (hle_s : s' ≤ s) (hle_t : t ≤ t')
    (h_in : inAH_right (X_real s t)) :
    inAH_right (X_real s' t') := by
  have hstep_s : inAH_right (X_real s' t) := by
    by_contra hnot
    unfold inAH_right at hnot; push Not at hnot
    have hanti := dot2_nBase_X_anti_s ht hs' hs hle_s
    rcases h_in with hcr_neg | hnb_gt
    ·
      have hcont : ContinuousOn (fun u => cross2 vLT_R (X_real u t - Lth_R)) (Icc s' s) := by
        intro u hu
        have huI : u ∈ Icc (-th_R) th_R := ⟨le_trans hs'.1 hu.1, le_trans hu.2 hs.2⟩
        have hg := stage2_global_props huI ht
        have hX := hasDerivAt_X_real_s hg.1.1 hg.1.2 (ne_of_lt hg.2.2.2.2.1)
        exact (hasDerivAt_cross2_sub_const (f := fun w => X_real w t) vLT_R Lth_R hX.1 hX.2).continuousAt.continuousWithinAt
      have h0_mem : (0 : ℝ) ∈ Icc (cross2 vLT_R (X_real s t - Lth_R)) (cross2 vLT_R (X_real s' t - Lth_R)) :=
        ⟨hcr_neg.le, hnot.1⟩
      obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc' hle_s hcont h0_mem
      have huI : u ∈ Icc (-th_R) th_R := ⟨le_trans hs'.1 hu_mem.1, le_trans hu_mem.2 hs.2⟩
      have hu_lt : u < th_R := lt_of_lt_of_le (lt_of_le_of_ne hu_mem.2 fun heq => by linarith only [heq ▸ hu_eq, hcr_neg]) hs.2
      have hgt_c := (dot2_nBase_ge_of_cross2_zero huI ht hu_eq).2 hu_lt
      have hle_s' := dot2_nBase_X_anti_s ht hs' huI hu_mem.1
      linarith only [hgt_c, hle_s', hnot.2]
    · linarith only [hnb_gt, hanti, hnot.2]
  by_contra hnot
  unfold inAH_right at hnot; push Not at hnot
  have hderiv_nb : ∀ v ∈ Icc (-tau_R) tau_R,
      HasDerivAt (fun w => dot2 nBase_R (X_real s' w)) (dot2 nBase_R (dXt_real s' v)) v := by
    intro v hv
    have hg := stage2_global_props hs' hv
    have hX := hasDerivAt_X_real_t hg.1.1 hg.1.2 (ne_of_lt hg.2.2.2.2.1)
    exact hasDerivAt_dot2_const (f := fun w => X_real s' w) nBase_R hX.1 hX.2
  have hderiv_cr : ∀ v ∈ Icc (-tau_R) tau_R,
      HasDerivAt (fun w => cross2 vLT_R (X_real s' w - Lth_R)) (cross2 vLT_R (dXt_real s' v)) v := by
    intro v hv
    have hg := stage2_global_props hs' hv
    have hX := hasDerivAt_X_real_t hg.1.1 hg.1.2 (ne_of_lt hg.2.2.2.2.1)
    exact hasDerivAt_cross2_sub_const (f := fun w => X_real s' w) vLT_R Lth_R hX.1 hX.2
  by_cases hsth : s' = th_R
  · subst hsth
    have hnb_le : ∀ v ∈ Icc (-tau_R) tau_R, dot2 nBase_R (X_real th_R v) ≤ cBase_R := by
      intro v hv
      have hg := stage2_global_props hs' hv
      have h1 : ‖X_real th_R v - Lth_R‖ = 1 :=
        (circleCircleReal_dist_and_branch (flipSign := true) hg.1.1 hg.1.2.le).1
      have hcs := dot2_le_norm_of_unit Tah_dist_and_perp.1 (X_real th_R v - Lth_R)
      have hcBase_eq : cBase_R = dot2 nBase_R Lth_R + 1 := by
        have h2 : dot2 nBase_R (Tah_R - Lth_R) = 1 := by unfold nBase_R; rw [dot2_self, Tah_dist_and_perp.1, one_pow]
        rw [dot2_sub_right] at h2; linarith only [dot2_nBase_Tah, h2]
      unfold nBase_R at hcBase_eq ⊢; rw [dot2_sub_right] at hcs; linarith only [hcs, h1, hcBase_eq]
    have hcr_t : cross2 vLT_R (X_real th_R t - Lth_R) < 0 := by
      rcases hstep_s with hc | hb
      · exact hc
      · linarith only [hb, hnb_le t ht]
    have hcont : ContinuousOn (fun w => cross2 vLT_R (X_real th_R w - Lth_R)) (Icc t t') :=
      fun v hv => (hderiv_cr v ⟨le_trans ht.1 hv.1, le_trans hv.2 ht'.2⟩).continuousAt.continuousWithinAt
    set S : Set ℝ := {v ∈ Icc t t' | 0 ≤ cross2 vLT_R (X_real th_R v - Lth_R)}
    have hS_ne : S.Nonempty := ⟨t', ⟨hle_t, le_refl _⟩, hnot.1⟩
    have hS_bdd : BddBelow S := ⟨t, fun _ hv => hv.1.1⟩
    have hS_cl : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    set v0 : ℝ := sInf S
    have hv0_in : v0 ∈ S := hS_cl.csInf_mem hS_ne hS_bdd
    have ht_lt_v0 : t < v0 := lt_of_le_of_ne hv0_in.1.1 fun heq => by linarith only [heq ▸ hv0_in.2, hcr_t]
    have hv0I : v0 ∈ Icc (-tau_R) tau_R := ⟨le_trans ht.1 hv0_in.1.1, le_trans hv0_in.1.2 ht'.2⟩
    have hlt_neg : ∀ v ∈ Ico t v0, cross2 vLT_R (X_real th_R v - Lth_R) < 0 := by
      intro v hv; by_contra hnn; push Not at hnn
      linarith only [csInf_le hS_bdd ⟨⟨hv.1, le_trans hv.2.le hv0_in.1.2⟩, hnn⟩, hv.2]
    have hcr0 : cross2 vLT_R (X_real th_R v0 - Lth_R) = 0 := by
      refine le_antisymm ?_ hv0_in.2
      have htend : Filter.Tendsto (fun w => cross2 vLT_R (X_real th_R w - Lth_R)) (nhdsWithin v0 (Iio v0)) _ :=
        (hderiv_cr v0 hv0I).continuousAt.continuousWithinAt
      have hev : ∀ᶠ w in nhdsWithin v0 (Iio v0), cross2 vLT_R (X_real th_R w - Lth_R) ≤ 0 := by
        filter_upwards [Ioo_mem_nhdsLT ht_lt_v0] with w hw using (hlt_neg w ⟨hw.1.le, hw.2⟩).le
      exact le_of_tendsto htend hev
    have hg0 := stage2_global_props hs' hv0I
    have h1 := (circleCircleReal_dist_and_branch (flipSign := true) hg0.1.1 hg0.1.2.le).1
    have hnb_eq0 : dot2 nBase_R (X_real th_R v0 - Lth_R) = 1 := by
      have hnb_ge := (dot2_nBase_ge_of_cross2_zero hs' hv0I hcr0).1
      have hnb_le0 := hnb_le v0 hv0I
      have hcBase_eq : cBase_R = dot2 nBase_R Lth_R + 1 := by
        have h2 : dot2 nBase_R (Tah_R - Lth_R) = 1 := by unfold nBase_R; rw [dot2_self, Tah_dist_and_perp.1, one_pow]
        rw [dot2_sub_right] at h2; linarith only [dot2_nBase_Tah, h2]
      rw [dot2_sub_right]; linarith only [hnb_ge, hnb_le0, hcBase_eq]
    have hcr_der_neg : cross2 vLT_R (dXt_real th_R v0) < 0 := by
      have hident : cross2 vLT_R (dXt_real th_R v0) =
          (dot2 (X_real th_R v0 - N_real v0) uME_R / cross2 (X_real th_R v0 - L_real th_R) (X_real th_R v0 - N_real v0)) *
          dot2 vLT_R (X_real th_R v0 - L_real th_R) := by
        unfold dXt_real dot2 cross2; dsimp only; ring
      rw [hident]
      have hq_neg : dot2 (X_real th_R v0 - N_real v0) uME_R / cross2 (X_real th_R v0 - L_real th_R) (X_real th_R v0 - N_real v0) < 0 :=
        div_neg_of_pos_of_neg (hg0.2.2.2.1 v0 hv0I) hg0.2.2.2.2.1
      have hdot_eq1 : dot2 vLT_R (X_real th_R v0 - L_real th_R) = 1 := hnb_eq0
      rw [hdot_eq1, mul_one]; exact hq_neg
    have hslope := (hderiv_cr v0 hv0I).tendsto_slope_zero_left
    have hev_neg := hslope.eventually (Iio_mem_nhds hcr_der_neg)
    have hev_gt : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Iio 0), t - v0 < δ :=
      nhdsWithin_le_nhds (Ioi_mem_nhds (sub_neg.mpr ht_lt_v0))
    have hev_lt0 : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Iio 0), δ < (0 : ℝ) := self_mem_nhdsWithin
    obtain ⟨δ, ⟨hδ_neg, hδ_gt⟩, hδ_sl⟩ := ((hev_lt0.and hev_gt).and hev_neg).exists
    have hmem_v : v0 + δ ∈ Ico t v0 := ⟨by linarith only [hδ_gt], by linarith only [hδ_neg]⟩
    have hneg_v := hlt_neg (v0 + δ) hmem_v
    have h1 : δ⁻¹ * (cross2 vLT_R (X_real th_R (v0 + δ) - Lth_R) - cross2 vLT_R (X_real th_R v0 - Lth_R)) < 0 := by
      simpa [smul_eq_mul] using hδ_sl
    rw [hcr0, sub_zero] at h1
    have hinv_neg : δ⁻¹ < 0 := inv_lt_zero.mpr hδ_neg
    nlinarith only [h1, hinv_neg, hneg_v]
  ·
    have hs'_lt : s' < th_R := lt_of_le_of_ne hs'.2 hsth
    have hcont_nb : ContinuousOn (fun w => dot2 nBase_R (X_real s' w)) (Icc t t') :=
      fun v hv => (hderiv_nb v ⟨le_trans ht.1 hv.1, le_trans hv.2 ht'.2⟩).continuousAt.continuousWithinAt
    have hcont_cr : ContinuousOn (fun w => cross2 vLT_R (X_real s' w - Lth_R)) (Icc t t') :=
      fun v hv => (hderiv_cr v ⟨le_trans ht.1 hv.1, le_trans hv.2 ht'.2⟩).continuousAt.continuousWithinAt
    set S : Set ℝ := {v ∈ Icc t t' | 0 ≤ cross2 vLT_R (X_real s' v - Lth_R) ∧ dot2 nBase_R (X_real s' v) ≤ cBase_R}
    have hS_ne : S.Nonempty := ⟨t', ⟨hle_t, le_refl _⟩, hnot⟩
    have hS_bdd : BddBelow S := ⟨t, fun _ hv => hv.1.1⟩
    have hS_cl : IsClosed S := by
      have h1 : S = (Icc t t' ∩ (fun w => cross2 vLT_R (X_real s' w - Lth_R)) ⁻¹' Ici 0) ∩
                    (Icc t t' ∩ (fun w => dot2 nBase_R (X_real s' w)) ⁻¹' Iic cBase_R) := by
        ext v; simp [S]
      rw [h1]
      exact (hcont_cr.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).inter
            (hcont_nb.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
    set v0 : ℝ := sInf S
    have hv0_in : v0 ∈ S := hS_cl.csInf_mem hS_ne hS_bdd
    have ht_lt_v0 : t < v0 := lt_of_le_of_ne hv0_in.1.1 fun heq => by
      rw [← heq] at hv0_in; rcases hstep_s with h | h <;> linarith only [hv0_in.2.1, hv0_in.2.2, h]
    have hv0I : v0 ∈ Icc (-tau_R) tau_R := ⟨le_trans ht.1 hv0_in.1.1, le_trans hv0_in.1.2 ht'.2⟩
    have hcr_pos : 0 < cross2 vLT_R (X_real s' v0 - Lth_R) := by
      refine lt_of_le_of_ne hv0_in.2.1 fun heq => ?_
      have hgt_c := (dot2_nBase_ge_of_cross2_zero hs' hv0I heq.symm).2 hs'_lt
      linarith only [hgt_c, hv0_in.2.2]
    have hnb_eq : dot2 nBase_R (X_real s' v0) = cBase_R := by
      refine le_antisymm hv0_in.2.2 ?_
      have htend : Filter.Tendsto (fun w => dot2 nBase_R (X_real s' w)) (nhdsWithin v0 (Iio v0)) _ :=
        (hderiv_nb v0 hv0I).continuousAt.continuousWithinAt
      have hev_cr : ∀ᶠ w in nhdsWithin v0 (Iio v0), 0 < cross2 vLT_R (X_real s' w - Lth_R) :=
        (hderiv_cr v0 hv0I).continuousAt.continuousWithinAt.eventually (Ioi_mem_nhds hcr_pos)
      have hev_in : ∀ᶠ w in nhdsWithin v0 (Iio v0), w ∈ Ico t v0 := by
        filter_upwards [Ioo_mem_nhdsLT ht_lt_v0] with w hw using ⟨hw.1.le, hw.2⟩
      have hev_ge : ∀ᶠ w in nhdsWithin v0 (Iio v0), cBase_R ≤ dot2 nBase_R (X_real s' w) := by
        filter_upwards [hev_cr, hev_in] with w hwcr hwin
        by_contra hlt; push Not at hlt
        have hmemS : w ∈ S := ⟨⟨hwin.1, le_trans hwin.2.le hv0_in.1.2⟩, hwcr.le, hlt.le⟩
        linarith only [csInf_le hS_bdd hmemS, hwin.2]
      exact ge_of_tendsto htend hev_ge
    have hder_pos := deriv_t_dot2_nBase_pos_on_seg hs' hv0I hs'_lt hnb_eq hv0_in.2.1
    have hslope := (hderiv_nb v0 hv0I).tendsto_slope_zero_left
    have hev_pos := hslope.eventually (Ioi_mem_nhds (show (0 : ℝ) < dot2 nBase_R (dXt_real s' v0) from hder_pos))
    have hev_cr : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Iio 0), 0 < cross2 vLT_R (X_real s' (v0 + δ) - Lth_R) := by
      have hfa : ContinuousAt (fun w => cross2 vLT_R (X_real s' w - Lth_R)) (v0 + 0) := by
        simpa [add_zero] using (hderiv_cr v0 hv0I).continuousAt
      have hcont0 : ContinuousAt (fun δ => cross2 vLT_R (X_real s' (v0 + δ) - Lth_R)) 0 :=
        hfa.comp (continuous_const.add continuous_id).continuousAt
      have h0 : 0 < cross2 vLT_R (X_real s' (v0 + 0) - Lth_R) := by simpa using hcr_pos
      exact hcont0.continuousWithinAt.eventually (Ioi_mem_nhds h0)
    have hev_gt : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Iio 0), t - v0 < δ :=
      nhdsWithin_le_nhds (Ioi_mem_nhds (sub_neg.mpr ht_lt_v0))
    have hev_lt0 : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Iio 0), δ < (0 : ℝ) := self_mem_nhdsWithin
    obtain ⟨δ, ⟨⟨⟨hδ_neg, hδ_gt⟩, hδ_cr⟩, hδ_sl⟩⟩ := (((hev_lt0.and hev_gt).and hev_cr).and hev_pos).exists
    have h1 : 0 < δ⁻¹ * (dot2 nBase_R (X_real s' (v0 + δ)) - dot2 nBase_R (X_real s' v0)) := by
      simpa [smul_eq_mul] using hδ_sl
    rw [hnb_eq] at h1
    have hinv_neg : δ⁻¹ < 0 := inv_lt_zero.mpr hδ_neg
    have hnb_lt : dot2 nBase_R (X_real s' (v0 + δ)) < cBase_R := by nlinarith only [h1, hinv_neg]
    have hmemS : v0 + δ ∈ S := ⟨⟨by linarith only [hδ_gt], by linarith only [hδ_neg, hv0_in.1.2]⟩, hδ_cr.le, hnb_lt.le⟩
    linarith only [csInf_le hS_bdd hmemS, hδ_neg]

lemma inAH_right_at_zero_iff {t : ℝ} (ht : t ∈ Icc (-tau_R) tau_R) :
    inAH_right (X_real 0 t) ↔ 0 < t := by
  have hO := one_pos_R
  have hth_nn : 0 ≤ th_R := th_R_pos.le
  have h0s : (0 : ℝ) ∈ Icc (-th_R) th_R := ⟨by linarith only [hth_nn], hth_nn⟩
  have h0t : (0 : ℝ) ∈ Icc (-tau_R) tau_R := ⟨by linarith only [tau_R_pos], tau_R_pos.le⟩
  have hth_pos : 0 < th_R := th_R_pos
  have he := stage2_extra_pts; simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  have hcr0 : 0 < cross2 vLT_R (X_real 0 0 - Lth_R) :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast he.2) hO)
      (inIv_v2Cross inVec2_vLT (inVec2_sub inVec2_X00 inVec2_Lth)).1
  have hnb0 : dot2 nBase_R (X_real 0 0) = cBase_R := rfl
  have hder0 := deriv_t_dot2_nBase_pos_on_seg h0s h0t hth_pos hnb0 hcr0.le
  constructor
  · intro hin
    by_contra hle; push Not at hle
    have hnot0 : ¬ inAH_right (X_real 0 0) := by
      unfold inAH_right; push Not; exact ⟨hcr0.le, hnb0.le⟩
    exact hnot0 (inAH_right_upward_closed h0s h0s ht h0t (le_refl 0) hle hin)
  · intro hpos
    have hg0 := stage2_global_props h0s h0t
    have hX0 := hasDerivAt_X_real_t hg0.1.1 hg0.1.2 (ne_of_lt hg0.2.2.2.2.1)
    have hnb_d0 : HasDerivAt (fun w => dot2 nBase_R (X_real 0 w)) (dot2 nBase_R (dXt_real 0 0)) 0 :=
      hasDerivAt_dot2_const (f := fun w => X_real 0 w) nBase_R hX0.1 hX0.2
    have hev_pos := hnb_d0.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hder0)
    have hev_lt : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0), δ < t := nhdsWithin_le_nhds (Iio_mem_nhds hpos)
    have hev_gt0 : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0), (0 : ℝ) < δ := self_mem_nhdsWithin
    obtain ⟨δ, ⟨hδ_pos, hδ_lt⟩, hδ_sl⟩ := ((hev_gt0.and hev_lt).and hev_pos).exists
    have h1 : 0 < δ⁻¹ * (dot2 nBase_R (X_real 0 (0 + δ)) - dot2 nBase_R (X_real 0 0)) := by
      simpa [smul_eq_mul] using hδ_sl
    rw [zero_add, hnb0] at h1
    have hnb_gt : cBase_R < dot2 nBase_R (X_real 0 δ) := by
      have hinv := inv_pos.mpr hδ_pos; nlinarith only [h1, hinv]
    have hδI : δ ∈ Icc (-tau_R) tau_R := ⟨by linarith only [hδ_pos, h0t.1], le_trans hδ_lt.le ht.2⟩
    exact inAH_right_upward_closed h0s h0s hδI ht (le_refl 0) hδ_lt.le (Or.inr hnb_gt)

lemma below_GammaR_at_zero_iff {t : ℝ} (ht : t ∈ Icc (-tau_R) tau_R) :
    below_GammaR (X_real 0 t) ↔ t < 0 := by
  have hO := one_pos_R
  have hth_nn : 0 ≤ th_R := th_R_pos.le
  have h0s : (0 : ℝ) ∈ Icc (-th_R) th_R := ⟨by linarith only [hth_nn], hth_nn⟩
  have h0t : (0 : ℝ) ∈ Icc (-tau_R) tau_R := ⟨by linarith only [tau_R_pos], tau_R_pos.le⟩
  have hth_pos : 0 < th_R := th_R_pos
  have hnb0 : dot2 nBase_R (X_real 0 0) = cBase_R := rfl
  constructor
  · intro hbel
    by_contra hge; push Not at hge
    rcases lt_or_eq_of_le hge with hpos | rfl
    · have hin := (inAH_right_at_zero_iff ht).mpr hpos
      rcases hin with h | h <;> linarith only [hbel.1, hbel.2, h]
    · linarith only [hbel.2, hnb0]
  · intro hneg
    have hcr_pos : 0 < cross2 vLT_R (X_real 0 t - Lth_R) :=
      stage2_cross2_vLT_pos_quad4 ⟨le_refl _, th_R_pos.le⟩ ⟨ht.1, hneg.le⟩
    have hnb_lt : dot2 nBase_R (X_real 0 t) < cBase_R := by
      by_contra hge; push Not at hge
      rcases lt_or_eq_of_le hge with hgt | heq
      · have hin := inAH_right_upward_closed h0s h0s ht h0t (le_refl 0) hneg.le (Or.inr hgt)
        have h0 := (inAH_right_at_zero_iff h0t).mp hin
        linarith only [h0]
      · have hder := deriv_t_dot2_nBase_pos_on_seg h0s ht hth_pos heq.symm hcr_pos.le
        have hg := stage2_global_props h0s ht
        have hXt := hasDerivAt_X_real_t hg.1.1 hg.1.2 (ne_of_lt hg.2.2.2.2.1)
        have hnb_d : HasDerivAt (fun w => dot2 nBase_R (X_real 0 w)) (dot2 nBase_R (dXt_real 0 t)) t :=
          hasDerivAt_dot2_const (f := fun w => X_real 0 w) nBase_R hXt.1 hXt.2
        have hev_pos := hnb_d.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hder)
        have hev_lt : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0), δ < -t := nhdsWithin_le_nhds (Iio_mem_nhds (neg_pos.mpr hneg))
        have hev_gt0 : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0), (0 : ℝ) < δ := self_mem_nhdsWithin
        obtain ⟨δ, ⟨hδ_pos, hδ_lt⟩, hδ_sl⟩ := ((hev_gt0.and hev_lt).and hev_pos).exists
        have h1 : 0 < δ⁻¹ * (dot2 nBase_R (X_real 0 (t + δ)) - dot2 nBase_R (X_real 0 t)) := by simpa [smul_eq_mul] using hδ_sl
        rw [← heq] at h1
        have hnb_gt : cBase_R < dot2 nBase_R (X_real 0 (t + δ)) := by
          have hinv := inv_pos.mpr hδ_pos; nlinarith only [h1, hinv]
        have htdI : t + δ ∈ Icc (-tau_R) tau_R := ⟨by linarith only [ht.1, hδ_pos], by linarith only [hδ_lt, h0t.2]⟩
        have hin := inAH_right_upward_closed h0s h0s htdI h0t (le_refl 0) (by linarith only [hδ_lt]) (Or.inr hnb_gt)
        have h0 := (inAH_right_at_zero_iff h0t).mp hin
        linarith only [h0]
    exact ⟨hcr_pos, hnb_lt⟩

theorem below_GammaR_downward_closed {s s' t t' : ℝ}
    (hs : s ∈ Icc (-th_R) th_R) (hs' : s' ∈ Icc (-th_R) th_R)
    (ht : t ∈ Icc (-tau_R) tau_R) (ht' : t' ∈ Icc (-tau_R) tau_R)
    (hle_s : s ≤ s') (hle_t : t' ≤ t)
    (h_in : below_GammaR (X_real s t)) :
    below_GammaR (X_real s' t') := by
  by_contra hnot
  unfold below_GammaR at hnot; push Not at hnot
  rcases (show cross2 vLT_R (X_real s' t' - Lth_R) ≤ 0 ∨ cBase_R ≤ dot2 nBase_R (X_real s' t') by
      by_cases hc : 0 < cross2 vLT_R (X_real s' t' - Lth_R)
      · exact Or.inr (hnot hc)
      · exact Or.inl (not_lt.mp hc)) with hcase_cr | hcase_nb
  · by_cases hstrict : inAH_right (X_real s' t')
    · have hin := inAH_right_upward_closed hs' hs ht' ht hle_s hle_t hstrict
      rcases hin with h | h <;> linarith only [h_in.1, h_in.2, h]
    · unfold inAH_right at hstrict; push Not at hstrict
      have hcr_eq : cross2 vLT_R (X_real s' t' - Lth_R) = 0 := le_antisymm hcase_cr hstrict.1
      have hge_c := (dot2_nBase_ge_of_cross2_zero hs' ht' hcr_eq).1
      have hnb_eq : dot2 nBase_R (X_real s' t') = cBase_R := le_antisymm hstrict.2 hge_c
      have hanti := dot2_nBase_X_anti_s ht' hs hs' hle_s
      have hnb_st' : cBase_R ≤ dot2 nBase_R (X_real s t') := by linarith only [hanti, hnb_eq]
      by_cases htt : t' = t
      · subst htt; linarith only [hnb_st', h_in.2]
      · have hlt_t : t' < t := lt_of_le_of_ne hle_t htt
        by_cases hst : s = th_R
        · subst hst; have hs'eq : s' = th_R := le_antisymm hs'.2 hle_s; subst hs'eq
          have hg0 := stage2_global_props hs ht'
          have hX0 := hasDerivAt_X_real_t hg0.1.1 hg0.1.2 (ne_of_lt hg0.2.2.2.2.1)
          have hcr_d : HasDerivAt (fun w => cross2 vLT_R (X_real th_R w - Lth_R)) (cross2 vLT_R (dXt_real th_R t')) t' :=
            hasDerivAt_cross2_sub_const (f := fun w => X_real th_R w) vLT_R Lth_R hX0.1 hX0.2
          have hnb_sub : dot2 nBase_R (X_real th_R t' - Lth_R) = 1 := by
            have hcBase_eq : cBase_R = dot2 nBase_R Lth_R + 1 := by
              have h2 : dot2 nBase_R (Tah_R - Lth_R) = 1 := by unfold nBase_R; rw [dot2_self, Tah_dist_and_perp.1, one_pow]
              rw [dot2_sub_right] at h2; linarith only [dot2_nBase_Tah, h2]
            rw [dot2_sub_right]; linarith only [hnb_eq, hcBase_eq]
          have hcr_der_neg : cross2 vLT_R (dXt_real th_R t') < 0 := by
            have hident : cross2 vLT_R (dXt_real th_R t') =
                (dot2 (X_real th_R t' - N_real t') uME_R / cross2 (X_real th_R t' - L_real th_R) (X_real th_R t' - N_real t')) *
                dot2 vLT_R (X_real th_R t' - L_real th_R) := by unfold dXt_real dot2 cross2; dsimp only; ring
            rw [hident, show dot2 vLT_R (X_real th_R t' - L_real th_R) = 1 from hnb_sub, mul_one]
            exact div_neg_of_pos_of_neg (hg0.2.2.2.1 t' ht') hg0.2.2.2.2.1
          have hev_neg := hcr_d.tendsto_slope_zero_right.eventually (Iio_mem_nhds hcr_der_neg)
          have hev_lt : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0), δ < t - t' := nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hlt_t))
          have hev_gt0 : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0), (0 : ℝ) < δ := self_mem_nhdsWithin
          obtain ⟨δ, ⟨hδ_pos, hδ_lt⟩, hδ_sl⟩ := ((hev_gt0.and hev_lt).and hev_neg).exists
          have h1 : δ⁻¹ * (cross2 vLT_R (X_real th_R (t' + δ) - Lth_R) - cross2 vLT_R (X_real th_R t' - Lth_R)) < 0 := by simpa [smul_eq_mul] using hδ_sl
          rw [hcr_eq, sub_zero] at h1
          have hcr_neg' : cross2 vLT_R (X_real th_R (t' + δ) - Lth_R) < 0 := by
            have hinv := inv_pos.mpr hδ_pos; nlinarith only [h1, hinv]
          have hin := inAH_right_upward_closed hs hs ⟨by linarith only [ht'.1, hδ_pos], by linarith only [hδ_lt, ht.2]⟩ ht (le_refl _) (by linarith only [hδ_lt]) (Or.inl hcr_neg')
          rcases hin with h | h <;> linarith only [h_in.1, h_in.2, h]
        · have hs_lt : s < th_R := lt_of_le_of_ne hs.2 hst
          by_cases hin_st' : inAH_right (X_real s t')
          · have hin := inAH_right_upward_closed hs hs ht' ht (le_refl _) hle_t hin_st'
            rcases hin with h | h <;> linarith only [h_in.1, h_in.2, h]
          · unfold inAH_right at hin_st'; push Not at hin_st'
            have hnb_eq' : dot2 nBase_R (X_real s t') = cBase_R := le_antisymm hin_st'.2 hnb_st'
            have hder := deriv_t_dot2_nBase_pos_on_seg hs ht' hs_lt hnb_eq' hin_st'.1
            have hg := stage2_global_props hs ht'
            have hXt := hasDerivAt_X_real_t hg.1.1 hg.1.2 (ne_of_lt hg.2.2.2.2.1)
            have hnb_d : HasDerivAt (fun w => dot2 nBase_R (X_real s w)) (dot2 nBase_R (dXt_real s t')) t' :=
              hasDerivAt_dot2_const (f := fun w => X_real s w) nBase_R hXt.1 hXt.2
            have hev_pos := hnb_d.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hder)
            have hev_lt : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0), δ < t - t' := nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hlt_t))
            have hev_gt0 : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0), (0 : ℝ) < δ := self_mem_nhdsWithin
            obtain ⟨δ, ⟨hδ_pos, hδ_lt⟩, hδ_sl⟩ := ((hev_gt0.and hev_lt).and hev_pos).exists
            have h1 : 0 < δ⁻¹ * (dot2 nBase_R (X_real s (t' + δ)) - dot2 nBase_R (X_real s t')) := by simpa [smul_eq_mul] using hδ_sl
            rw [hnb_eq'] at h1
            have hnb_gt : cBase_R < dot2 nBase_R (X_real s (t' + δ)) := by
              have hinv := inv_pos.mpr hδ_pos; nlinarith only [h1, hinv]
            have hin := inAH_right_upward_closed hs hs ⟨by linarith only [ht'.1, hδ_pos], by linarith only [hδ_lt, ht.2]⟩ ht (le_refl _) (by linarith only [hδ_lt]) (Or.inr hnb_gt)
            rcases hin with h | h <;> linarith only [h_in.1, h_in.2, h]
  · have hanti := dot2_nBase_X_anti_s ht' hs hs' hle_s
    have hnb_st' : cBase_R ≤ dot2 nBase_R (X_real s t') := le_trans hcase_nb hanti
    by_cases htt : t' = t
    · subst htt; linarith only [hnb_st', h_in.2]
    · have hlt_t : t' < t := lt_of_le_of_ne hle_t htt
      by_cases hin_st' : inAH_right (X_real s t')
      · have hin := inAH_right_upward_closed hs hs ht' ht (le_refl _) hle_t hin_st'
        rcases hin with h | h <;> linarith only [h_in.1, h_in.2, h]
      · unfold inAH_right at hin_st'; push Not at hin_st'
        have hnb_eq' : dot2 nBase_R (X_real s t') = cBase_R := le_antisymm hin_st'.2 hnb_st'
        by_cases hst : s = th_R
        · subst hst
          have hg0 := stage2_global_props hs ht'
          have h1 := (circleCircleReal_dist_and_branch (flipSign := true) hg0.1.1 hg0.1.2.le).1
          have hcBase_eq : cBase_R = dot2 nBase_R Lth_R + 1 := by
            have h2 : dot2 nBase_R (Tah_R - Lth_R) = 1 := by unfold nBase_R; rw [dot2_self, Tah_dist_and_perp.1, one_pow]
            rw [dot2_sub_right] at h2; linarith only [dot2_nBase_Tah, h2]
          have hnb_sub : dot2 nBase_R (X_real th_R t' - Lth_R) = 1 := by rw [dot2_sub_right]; linarith only [hnb_eq', hcBase_eq]
          have hpyth : (dot2 nBase_R (X_real th_R t' - Lth_R)) ^ 2 + (cross2 nBase_R (X_real th_R t' - Lth_R)) ^ 2 =
              ‖nBase_R‖ ^ 2 * ‖X_real th_R t' - Lth_R‖ ^ 2 := by
            rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]; unfold dot2 cross2; ring
          have hnB : ‖nBase_R‖ = 1 := Tah_dist_and_perp.1
          rw [hnb_sub, hnB, show ‖X_real th_R t' - Lth_R‖ = 1 from h1] at hpyth
          have hcr_eq : cross2 vLT_R (X_real th_R t' - Lth_R) = 0 := by
            have : (cross2 nBase_R (X_real th_R t' - Lth_R)) ^ 2 = 0 := by linarith only [hpyth]
            exact sq_eq_zero_iff.mp this
          have hX0 := hasDerivAt_X_real_t hg0.1.1 hg0.1.2 (ne_of_lt hg0.2.2.2.2.1)
          have hcr_d : HasDerivAt (fun w => cross2 vLT_R (X_real th_R w - Lth_R)) (cross2 vLT_R (dXt_real th_R t')) t' :=
            hasDerivAt_cross2_sub_const (f := fun w => X_real th_R w) vLT_R Lth_R hX0.1 hX0.2
          have hcr_der_neg : cross2 vLT_R (dXt_real th_R t') < 0 := by
            have hident : cross2 vLT_R (dXt_real th_R t') =
                (dot2 (X_real th_R t' - N_real t') uME_R / cross2 (X_real th_R t' - L_real th_R) (X_real th_R t' - N_real t')) *
                dot2 vLT_R (X_real th_R t' - L_real th_R) := by unfold dXt_real dot2 cross2; dsimp only; ring
            rw [hident, show dot2 vLT_R (X_real th_R t' - L_real th_R) = 1 from hnb_sub, mul_one]
            exact div_neg_of_pos_of_neg (hg0.2.2.2.1 t' ht') hg0.2.2.2.2.1
          have hev_neg := hcr_d.tendsto_slope_zero_right.eventually (Iio_mem_nhds hcr_der_neg)
          have hev_lt : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0), δ < t - t' := nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hlt_t))
          have hev_gt0 : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0), (0 : ℝ) < δ := self_mem_nhdsWithin
          obtain ⟨δ, ⟨hδ_pos, hδ_lt⟩, hδ_sl⟩ := ((hev_gt0.and hev_lt).and hev_neg).exists
          have h1 : δ⁻¹ * (cross2 vLT_R (X_real th_R (t' + δ) - Lth_R) - cross2 vLT_R (X_real th_R t' - Lth_R)) < 0 := by simpa [smul_eq_mul] using hδ_sl
          rw [hcr_eq, sub_zero] at h1
          have hcr_neg' : cross2 vLT_R (X_real th_R (t' + δ) - Lth_R) < 0 := by
            have hinv := inv_pos.mpr hδ_pos; nlinarith only [h1, hinv]
          have hin := inAH_right_upward_closed hs hs ⟨by linarith only [ht'.1, hδ_pos], by linarith only [hδ_lt, ht.2]⟩ ht (le_refl _) (by linarith only [hδ_lt]) (Or.inl hcr_neg')
          rcases hin with h | h <;> linarith only [h_in.1, h_in.2, h]
        · have hs_lt : s < th_R := lt_of_le_of_ne hs.2 hst
          have hder := deriv_t_dot2_nBase_pos_on_seg hs ht' hs_lt hnb_eq' hin_st'.1
          have hg := stage2_global_props hs ht'
          have hXt := hasDerivAt_X_real_t hg.1.1 hg.1.2 (ne_of_lt hg.2.2.2.2.1)
          have hnb_d : HasDerivAt (fun w => dot2 nBase_R (X_real s w)) (dot2 nBase_R (dXt_real s t')) t' :=
            hasDerivAt_dot2_const (f := fun w => X_real s w) nBase_R hXt.1 hXt.2
          have hev_pos := hnb_d.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hder)
          have hev_lt : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0), δ < t - t' := nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hlt_t))
          have hev_gt0 : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0), (0 : ℝ) < δ := self_mem_nhdsWithin
          obtain ⟨δ, ⟨hδ_pos, hδ_lt⟩, hδ_sl⟩ := ((hev_gt0.and hev_lt).and hev_pos).exists
          have h1 : 0 < δ⁻¹ * (dot2 nBase_R (X_real s (t' + δ)) - dot2 nBase_R (X_real s t')) := by simpa [smul_eq_mul] using hδ_sl
          rw [hnb_eq'] at h1
          have hnb_gt : cBase_R < dot2 nBase_R (X_real s (t' + δ)) := by
            have hinv := inv_pos.mpr hδ_pos; nlinarith only [h1, hinv]
          have hin := inAH_right_upward_closed hs hs ⟨by linarith only [ht'.1, hδ_pos], by linarith only [hδ_lt, ht.2]⟩ ht (le_refl _) (by linarith only [hδ_lt]) (Or.inr hnb_gt)
          rcases hin with h | h <;> linarith only [h_in.1, h_in.2, h]

theorem inAH_st_upward_closed {s s' t t' : ℝ}
    (hs : s ∈ Icc (-th_R) th_R) (hs' : s' ∈ Icc (-th_R) th_R)
    (ht : t ∈ Icc (-tau_R) tau_R) (ht' : t' ∈ Icc (-tau_R) tau_R)
    (hle_s : s' ≤ s) (hle_t : t ≤ t') (h_in : inAH_st s t) :
    inAH_st s' t' := by
  have h0s : (0 : ℝ) ∈ Icc (-th_R) th_R := ⟨by linarith only [hs.1, hs.2], by linarith only [hs.1, hs.2]⟩
  unfold inAH_st at h_in ⊢
  rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
  · have hs'_neg : s' < 0 := lt_of_le_of_lt hle_s hs_neg
    simp only [not_lt.mpr hs_neg.le, hs_neg, not_lt.mpr hs'_neg.le, hs'_neg, ↓reduceIte] at h_in ⊢
    exact below_GammaR_downward_closed ⟨by linarith only [hs.2], by linarith only [hs.1]⟩
      ⟨by linarith only [hs'.2], by linarith only [hs'.1]⟩
      ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
      ⟨by linarith only [ht'.2], by linarith only [ht'.1]⟩
      (by linarith only [hle_s]) (by linarith only [hle_t]) h_in
  · simp only [lt_irrefl, ↓reduceIte] at h_in
    rcases lt_or_eq_of_le hle_s with hs'_neg | rfl
    · simp only [not_lt.mpr hs'_neg.le, hs'_neg, ↓reduceIte]
      have hbel0 : below_GammaR (X_real 0 (-t)) := (below_GammaR_at_zero_iff ⟨by linarith only [ht.2], by linarith only [ht.1]⟩).mpr (by linarith only [h_in])
      exact below_GammaR_downward_closed h0s ⟨by linarith only [hs'.2], by linarith only [hs'.1]⟩
        ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
        ⟨by linarith only [ht'.2], by linarith only [ht'.1]⟩
        (by linarith only [hs'_neg]) (by linarith only [hle_t]) hbel0
    · simp only [lt_irrefl, ↓reduceIte]; linarith only [h_in, hle_t]
  · simp only [hs_pos, ↓reduceIte] at h_in
    rcases lt_trichotomy s' 0 with hs'_neg | rfl | hs'_pos
    · simp only [not_lt.mpr hs'_neg.le, hs'_neg, ↓reduceIte]
      have h0_in : inAH_right (X_real 0 t) := inAH_right_upward_closed hs h0s ht ht hs_pos.le (le_refl t) h_in
      have ht_pos : 0 < t := (inAH_right_at_zero_iff ht).mp h0_in
      have hbel0 : below_GammaR (X_real 0 (-t)) := (below_GammaR_at_zero_iff ⟨by linarith only [ht.2], by linarith only [ht.1]⟩).mpr (by linarith only [ht_pos])
      exact below_GammaR_downward_closed h0s ⟨by linarith only [hs'.2], by linarith only [hs'.1]⟩
        ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
        ⟨by linarith only [ht'.2], by linarith only [ht'.1]⟩
        (by linarith only [hs'_neg]) (by linarith only [hle_t]) hbel0
    · simp only [lt_irrefl, ↓reduceIte]
      have h0_in : inAH_right (X_real 0 t') := inAH_right_upward_closed hs h0s ht ht' hs_pos.le hle_t h_in
      exact (inAH_right_at_zero_iff ht').mp h0_in
    · simp only [hs'_pos, ↓reduceIte]
      exact inAH_right_upward_closed hs hs' ht ht' hle_s hle_t h_in

theorem inAHstar_st_upward_closed {s s' t t' : ℝ}
    (hs : s ∈ Icc (-th_R) th_R) (hs' : s' ∈ Icc (-th_R) th_R)
    (ht : t ∈ Icc (-tau_R) tau_R) (ht' : t' ∈ Icc (-tau_R) tau_R)
    (hle_s : s' ≤ s) (hle_t : t ≤ t') (h_in : inAHstar_st s t) :
    inAHstar_st s' t' := by
  rcases h_in with hAH | hns
  · exact Or.inl (inAH_st_upward_closed hs hs' ht ht' hle_s hle_t hAH)
  ·
    have hns_s' : cStar_R < dot2 nStar_R (X_real s' t) :=
      lt_of_lt_of_le hns (dot2_nStar_X_anti_s ht hs' hs hle_s)
    by_contra hnot
    unfold inAHstar_st at hnot; push Not at hnot
    have hO := one_pos_R
    have he := stage2_extra_pts; simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    have hderiv_ns : ∀ v ∈ Icc (-tau_R) tau_R,
        HasDerivAt (fun w => dot2 nStar_R (X_real s' w)) (dot2 nStar_R (dXt_real s' v)) v := by
      intro v hv
      have hg := stage2_global_props hs' hv
      have hX := hasDerivAt_X_real_t hg.1.1 hg.1.2 (ne_of_lt hg.2.2.2.2.1)
      exact hasDerivAt_dot2_const (f := fun w => X_real s' w) nStar_R hX.1 hX.2
    have hcont_ns : ContinuousOn (fun w => dot2 nStar_R (X_real s' w)) (Icc t t') :=
      fun v hv => (hderiv_ns v ⟨le_trans ht.1 hv.1, le_trans hv.2 ht'.2⟩).continuousAt.continuousWithinAt
    set S : Set ℝ := {v ∈ Icc t t' | dot2 nStar_R (X_real s' v) ≤ cStar_R}
    have hS_ne : S.Nonempty := ⟨t', ⟨hle_t, le_refl _⟩, hnot.2⟩
    have hS_bdd : BddBelow S := ⟨t, fun _ hv => hv.1.1⟩
    have hS_cl : IsClosed S := hcont_ns.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    set v0 : ℝ := sInf S
    have hv0_in : v0 ∈ S := hS_cl.csInf_mem hS_ne hS_bdd
    have ht_lt_v0 : t < v0 := lt_of_le_of_ne hv0_in.1.1 fun heq => by linarith only [heq ▸ hv0_in.2, hns_s']
    have hv0I : v0 ∈ Icc (-tau_R) tau_R := ⟨le_trans ht.1 hv0_in.1.1, le_trans hv0_in.1.2 ht'.2⟩
    have hnot_AH0 : ¬ inAH_st s' v0 := fun hAH0 =>
      hnot.1 (inAH_st_upward_closed hs' hs' hv0I ht' (le_refl s') hv0_in.1.2 hAH0)
    have hns_eq : dot2 nStar_R (X_real s' v0) = cStar_R := by
      refine le_antisymm hv0_in.2 ?_
      have htend : Filter.Tendsto (fun w => dot2 nStar_R (X_real s' w)) (nhdsWithin v0 (Iio v0)) _ :=
        (hderiv_ns v0 hv0I).continuousAt.continuousWithinAt
      have hev : ∀ᶠ w in nhdsWithin v0 (Iio v0), cStar_R ≤ dot2 nStar_R (X_real s' w) := by
        filter_upwards [Ioo_mem_nhdsLT ht_lt_v0] with w hw
        by_contra hlt; push Not at hlt
        linarith only [csInf_le hS_bdd ⟨⟨hw.1.le, le_trans hw.2.le hv0_in.1.2⟩, hlt.le⟩, hw.2]
      exact ge_of_tendsto htend hev
    have hcr_eq_u : ∀ w : Plane, cross2 nStar_R w = -(dot2 uAlong_R w) := by
      intro w; unfold cross2 dot2 nStar_R uAlong_R; ring
    have huL_ge : dot2 uAlong_R Lth_R ≤ dot2 uAlong_R (L_real s') := by
      have hanti : AntitoneOn (fun u => dot2 uAlong_R (L_real u)) (Icc (-th_R) th_R) := by
        refine antiOn_of_hasDerivAt_nonpos (f' := fun u => dot2 uAlong_R (dL_real u))
          (fun u _ => hasDerivAt_dot2_const (f := L_real) uAlong_R (hasDerivAt_L_real u).1 (hasDerivAt_L_real u).2) ?_
        intro u hu
        have huI := Ioo_subset_Icc_self hu
        rw [dL_real_eq_smul_uDC, dot2_smul_right]
        have hgu := stage2_global_props huI hv0I
        have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        have hcoef : (2 / Real.sqrt 3) * Real.sin (-(Real.pi / 6) - u) < 0 :=
          mul_neg_of_pos_of_neg (div_pos (by norm_num) hs3) hgu.2.1
        have hud : 0 < dot2 uAlong_R uDC_R := by unfold dot2 uAlong_R uDC_R; dsimp only; positivity
        nlinarith only [hcoef, hud]
      exact hanti hs' ⟨by linarith only [hs'.1, hs'.2], le_refl _⟩ hs'.2
    have hu_lt_Lth : dot2 uAlong_R (X_real s' v0) < dot2 uAlong_R Lth_R := by
      rcases lt_or_ge 0 s' with hs'_pos | hs'_le0
      · have hnb_le : dot2 nBase_R (X_real s' v0) ≤ cBase_R := by
          unfold inAH_st inAH_right at hnot_AH0; simp only [hs'_pos, ↓reduceIte] at hnot_AH0
          push Not at hnot_AH0; exact hnot_AH0.2
        have hdecomp : X_real s' v0 - QR_R = (dot2 uAlong_R (X_real s' v0 - QR_R)) • uAlong_R := by
          have hn0 : dot2 nStar_R (X_real s' v0 - QR_R) = 0 := by rw [dot2_sub_right, hns_eq, dot2_nStar_QR, sub_self]
          unfold dot2 nStar_R at hn0; unfold dot2 uAlong_R
          apply Complex.ext <;>
            simp only [Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] at hn0 ⊢
          · linear_combination -(12201 / 32201 : ℝ) * hn0
          · linear_combination (29800 / 32201 : ℝ) * hn0
        have hdot_nb : dot2 nBase_R (X_real s' v0 - QR_R) =
            dot2 uAlong_R (X_real s' v0 - QR_R) * dot2 nBase_R uAlong_R := by
          conv_lhs => rw [hdecomp]
          exact dot2_smul_right _ _ _
        have hnb_u_pos : 0 < dot2 nBase_R uAlong_R :=
          lt_of_lt_of_le (div_pos (by exact_mod_cast he.1.1.1) hO)
            (inIv_v2Dot inVec2_nBase inVec2_uAlong).1
        have hu_le_QR : dot2 uAlong_R (X_real s' v0) ≤ dot2 uAlong_R QR_R := by
          rw [dot2_sub_right, dot2_sub_right, dot2_nBase_QR] at hdot_nb
          nlinarith only [hnb_le, hdot_nb, hnb_u_pos]
        have hQR_lt_Lth : dot2 uAlong_R QR_R < dot2 uAlong_R Lth_R := by
          have hR : ((v2Dot UALONG_IV QRIv).2 : ℝ) / (ONE : ℝ) < ((v2Dot UALONG_IV LthIv).1 : ℝ) / (ONE : ℝ) := by
            rw [div_lt_div_iff_of_pos_right hO]; exact_mod_cast he.1.1.2
          linarith only [(inIv_v2Dot inVec2_uAlong inVec2_QR).2, (inIv_v2Dot inVec2_uAlong inVec2_Lth).1, hR]
        linarith only [hu_le_QR, hQR_lt_Lth]
      · have hv0_le0 : v0 ≤ 0 := by
          by_contra hv0_pos; push Not at hv0_pos
          rcases lt_or_eq_of_le hs'_le0 with hs'_neg | rfl
          · have hcr_p : 0 < cross2 vLT_R (X_real (-s') (-v0) - Lth_R) :=
              stage2_cross2_vLT_pos_quad4 ⟨by linarith only [hs'_neg], by linarith only [hs'.1]⟩
                ⟨by linarith only [hv0I.2], by linarith only [hv0_pos]⟩
            have hnb_lt : dot2 nBase_R (X_real (-s') (-v0)) < cBase_R := by
              have hnv0I : -v0 ∈ Icc (-tau_R) tau_R := ⟨by linarith only [hv0I.2], by linarith only [hv0I.1]⟩
              have hbel0 := (below_GammaR_at_zero_iff (t := -v0) hnv0I).mpr (by linarith only [hv0_pos])
              have hanti := dot2_nBase_X_anti_s (t := -v0) hnv0I
                (a := 0) (b := -s')
                ⟨by linarith only [th_R_pos], by linarith only [th_R_pos]⟩
                ⟨by linarith only [hs'_neg, th_R_pos], by linarith only [hs'.1]⟩ (by linarith only [hs'_neg])
              linarith only [hbel0.2, hanti]
            have hAH : inAH_st s' v0 := by
              unfold inAH_st; simp only [not_lt.mpr hs'_neg.le, hs'_neg, ↓reduceIte]; exact ⟨hcr_p, hnb_lt⟩
            exact hnot_AH0 hAH
          · exact hnot_AH0 (by unfold inAH_st; simp only [lt_irrefl, ↓reduceIte]; exact hv0_pos)
        have hu_mono_s : MonotoneOn (fun u => dot2 uAlong_R (X_real u v0)) (Icc (-th_R) th_R) := by
          refine monoOn_of_hasDerivAt_nonneg (f' := fun u => dot2 uAlong_R (dXs_real u v0)) ?_ ?_
          · intro u hu; have hg := stage2_global_props hu hv0I
            have hX := hasDerivAt_X_real_s hg.1.1 hg.1.2 (ne_of_lt hg.2.2.2.2.1)
            exact hasDerivAt_dot2_const (f := fun x => X_real x v0) uAlong_R hX.1 hX.2
          · intro u hu
            have huI := Ioo_subset_Icc_self hu; have hg := stage2_global_props huI hv0I
            have hident : dot2 uAlong_R (dXs_real u v0) =
                (dot2 (X_real u v0 - L_real u) (dL_real u) / cross2 (X_real u v0 - L_real u) (X_real u v0 - N_real v0)) *
                dot2 nStar_R (X_real u v0 - N_real v0) := by
              unfold dXs_real dot2 cross2 uAlong_R nStar_R; dsimp only; ring
            rw [hident]
            have hrs_le : dot2 (X_real u v0 - L_real u) (dL_real u) ≤ 0 := by
              rw [dL_real_eq_smul_uDC, dot2_smul_right]
              have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
              exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (div_pos (by norm_num) hs3).le hg.2.1.le) (stage2_f_nonneg huI hv0I)
            have hnN_pos : 0 < dot2 nStar_R (X_real u v0 - N_real v0) := (stage2_nBase_sub_Lth_pos huI hv0I).2
            exact mul_nonneg (div_nonneg_of_nonpos hrs_le hg.2.2.2.2.1.le) hnN_pos.le
        have hu_mono_t : MonotoneOn (fun v => dot2 uAlong_R (X_real 0 v)) (Icc (-tau_R) tau_R) := by
          have h0s : (0 : ℝ) ∈ Icc (-th_R) th_R := ⟨by linarith only [hs'.1, hs'.2], by linarith only [hs'.1, hs'.2]⟩
          refine monoOn_of_hasDerivAt_nonneg (f' := fun v => dot2 uAlong_R (dXt_real 0 v)) ?_ ?_
          · intro v hv; have hg := stage2_global_props h0s hv
            have hX := hasDerivAt_X_real_t hg.1.1 hg.1.2 (ne_of_lt hg.2.2.2.2.1)
            exact hasDerivAt_dot2_const (f := fun x => X_real 0 x) uAlong_R hX.1 hX.2
          · intro v hv
            have hvI := Ioo_subset_Icc_self hv; have hg := stage2_global_props h0s hvI
            have hident : dot2 uAlong_R (dXt_real 0 v) =
                (dot2 (X_real 0 v - N_real v) uME_R / (-cross2 (X_real 0 v - L_real 0) (X_real 0 v - N_real v))) *
                dot2 nStar_R (X_real 0 v - L_real 0) := by
              have hdet_ne : cross2 (X_real 0 v - L_real 0) (X_real 0 v - N_real v) ≠ 0 := ne_of_lt hg.2.2.2.2.1
              unfold cross2 at hdet_ne; unfold dXt_real dot2 cross2 uAlong_R nStar_R; dsimp only; field_simp [hdet_ne]; ring
            rw [hident]
            have hnL_pos : 0 < dot2 nStar_R (X_real 0 v - L_real 0) := stage2_nStar_sub_L0_pos hvI
            exact mul_nonneg (div_pos (hg.2.2.2.1 v hvI) (by linarith only [hg.2.2.2.2.1])).le hnL_pos.le
        have hle1 := hu_mono_s hs' ⟨by linarith only [hs'.1, hs'.2], by linarith only [hs'.1, hs'.2]⟩ hs'_le0
        have hle2 := hu_mono_t hv0I ⟨by linarith only [hv0I.1, hv0I.2], by linarith only [hv0I.1, hv0I.2]⟩ hv0_le0
        have hX00_lt : dot2 uAlong_R X00_R < dot2 uAlong_R Lth_R := by
          have hR : ((v2Dot UALONG_IV X00Iv).2 : ℝ) / (ONE : ℝ) < ((v2Dot UALONG_IV LthIv).1 : ℝ) / (ONE : ℝ) := by
            rw [div_lt_div_iff_of_pos_right hO]; exact_mod_cast he.1.2
          linarith only [(inIv_v2Dot inVec2_uAlong inVec2_X00).2, (inIv_v2Dot inVec2_uAlong inVec2_Lth).1, hR]
        unfold X00_R at hX00_lt; linarith only [hle1, hle2, hX00_lt]
    have hcr_pos : 0 < cross2 nStar_R (X_real s' v0 - L_real s') := by
      rw [hcr_eq_u, dot2_sub_right]; linarith only [hu_lt_Lth, huL_ge]
    have hg0 := stage2_global_props hs' hv0I
    have hder_pos : 0 < dot2 nStar_R (dXt_real s' v0) := by
      have hident : dot2 nStar_R (dXt_real s' v0) =
          (dot2 (X_real s' v0 - N_real v0) uME_R / (-cross2 (X_real s' v0 - L_real s') (X_real s' v0 - N_real v0))) *
          cross2 nStar_R (X_real s' v0 - L_real s') := by
        have hdet_ne : cross2 (X_real s' v0 - L_real s') (X_real s' v0 - N_real v0) ≠ 0 := ne_of_lt hg0.2.2.2.2.1
        unfold cross2 at hdet_ne; unfold dXt_real dot2 cross2; dsimp only; field_simp [hdet_ne]; ring
      rw [hident]
      exact mul_pos (div_pos (hg0.2.2.2.1 v0 hv0I) (by linarith only [hg0.2.2.2.2.1])) hcr_pos
    have hslope := (hderiv_ns v0 hv0I).tendsto_slope_zero_left
    have hev_pos := hslope.eventually (Ioi_mem_nhds hder_pos)
    have hev_gt : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Iio 0), t - v0 < δ :=
      nhdsWithin_le_nhds (Ioi_mem_nhds (sub_neg.mpr ht_lt_v0))
    have hev_lt0 : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Iio 0), δ < (0 : ℝ) := self_mem_nhdsWithin
    obtain ⟨δ, ⟨hδ_neg, hδ_gt⟩, hδ_sl⟩ := ((hev_lt0.and hev_gt).and hev_pos).exists
    have h1 : 0 < δ⁻¹ * (dot2 nStar_R (X_real s' (v0 + δ)) - dot2 nStar_R (X_real s' v0)) := by simpa [smul_eq_mul] using hδ_sl
    rw [hns_eq] at h1
    have hinv_neg : δ⁻¹ < 0 := inv_lt_zero.mpr hδ_neg
    have hns_lt : dot2 nStar_R (X_real s' (v0 + δ)) < cStar_R := by nlinarith only [h1, hinv_neg]
    have hmemS : v0 + δ ∈ S := ⟨⟨by linarith only [hδ_gt], by linarith only [hδ_neg, hv0_in.1.2]⟩, hns_lt.le⟩
    linarith only [csInf_le hS_bdd hmemS, hδ_neg]

theorem antipodal_overlap_real {s1 t1 s2 t2 s sp t : ℝ}
    (hs1 : s1 ∈ Icc (-th_R) th_R) (ht1 : t1 ∈ Icc (-tau_R) tau_R)
    (hs2 : s2 ∈ Icc (-th_R) th_R) (ht2 : t2 ∈ Icc (-tau_R) tau_R)
    (hs : s ∈ Icc (-th_R) th_R) (hsp : sp ∈ Icc (-th_R) th_R) (ht : t ∈ Icc (-tau_R) tau_R)
    (hA1 : inAHstar_st s1 t1) (hA2 : inAHstar_st s2 t2)
    (h1 : ‖X_real s1 t1 - L_real s‖ ≤ 1)
    (h2 : ‖X_real s1 t1 - N_real t‖ ≤ 1)
    (h3 : ‖L_real s - refl60 (L_real (-sp))‖ ≤ 1)
    (h4 : ‖X_real s2 t2 - L_real (-sp)‖ ≤ 1)
    (h5 : ‖X_real s2 t2 - N_real (-t)‖ ≤ 1) :
    0 ≤ s1 + s2 ∧ t1 + t2 ≤ 0 ∧
    inAHstar_st (-s1) (-t1) ∧ inAHstar_st (-s2) (-t2) ∧
    (-s2 ≤ s ∧ s ≤ s1) ∧ (t1 ≤ t ∧ t ≤ -t2) ∧ (-s1 ≤ -sp ∧ -sp ≤ s2) := by
  have h_s_le : s ≤ s1 := dist_L_le_one_imp_le hs1 ht1 hs h1
  have h_sp_le : sp ≤ s := dist_LK_le_one_imp_le hs hsp h3
  have h_msp_le : -sp ≤ s2 := dist_L_le_one_imp_le hs2 ht2 ⟨by linarith only [hsp.2], by linarith only [hsp.1]⟩ h4
  have h_t1_le : t1 ≤ t := dist_N_le_one_imp_ge hs1 ht1 ht h2
  have h_t2_le : t2 ≤ -t := dist_N_le_one_imp_ge hs2 ht2 ⟨by linarith only [ht.2], by linarith only [ht.1]⟩ h5
  have hsum_s : 0 ≤ s1 + s2 := by linarith only [h_s_le, h_sp_le, h_msp_le]
  have hsum_t : t1 + t2 ≤ 0 := by linarith only [h_t1_le, h_t2_le]
  have hA1_neg : inAHstar_st (-s1) (-t1) :=
    inAHstar_st_upward_closed hs2 ⟨by linarith only [hs1.2], by linarith only [hs1.1]⟩
      ht2 ⟨by linarith only [ht1.2], by linarith only [ht1.1]⟩
      (by linarith only [hsum_s]) (by linarith only [hsum_t]) hA2
  have hA2_neg : inAHstar_st (-s2) (-t2) :=
    inAHstar_st_upward_closed hs1 ⟨by linarith only [hs2.2], by linarith only [hs2.1]⟩
      ht1 ⟨by linarith only [ht2.2], by linarith only [ht2.1]⟩
      (by linarith only [hsum_s]) (by linarith only [hsum_t]) hA1
  exact ⟨hsum_s, hsum_t, hA1_neg, hA2_neg,
         ⟨by linarith only [h_sp_le, h_msp_le], h_s_le⟩,
         ⟨h_t1_le, by linarith only [h_t2_le]⟩,
         ⟨by linarith only [h_s_le, h_sp_le], h_msp_le⟩⟩


lemma evalMvfBox_sound {s0 s1 t0 t1 : Int} {s t : ℝ}
    (hs_box : inIv s (s0, s1)) (ht_box : inIv t (t0, t1))
    (hok : (evalMvfBox s0 s1 t0 t1).2 = true) :
    let res := (evalMvfBox s0 s1 t0 t1).1
    let sm : Int := divFloorNat (s0 + s1) 2
    let tm : Int := divFloorNat (t0 + t1) 2
    inVec2 (X_real s t) res.1 ∧
    inIv (dot2 nStar_R (X_real s t)) res.2.2.2.2.1 ∧
    inIv (dot2 uAlong_R (X_real s t)) res.2.2.2.2.2 ∧
    (∀ (w : Plane) (wIv : Vec2Iv), inVec2 w wIv →
      inIv (dot2 w (X_real s t))
        (ivAdd (v2Dot wIv res.2.1)
          (ivAdd (ivMul (v2Dot wIv res.2.2.1) (s0 - sm, s1 - sm))
                 (ivMul (v2Dot wIv res.2.2.2.1) (t0 - tm, t1 - tm))))) := by
  have hO := one_pos_R
  unfold evalMvfBox at hok ⊢
  dsimp only at hok ⊢
  set sm := divFloorNat (s0 + s1) 2
  set tm := divFloorNat (t0 + t1) 2
  set ds : Iv := (s0 - sm, s1 - sm)
  set dt : Iv := (t0 - tm, t1 - tm)
  set pm := X_iv (sm, sm) (tm, tm)
  set jac := X_jac_iv (s0, s1) (t0, t1)
  have hpm_ok : pm.2 = true ∧ jac.2 = true := by
    by_contra hbad
    have hcond : (!pm.2 || !jac.2) = true := by
      by_cases h1 : pm.2 = true
      · have h2 : jac.2 = false := Bool.eq_false_iff.mpr fun h => hbad ⟨h1, h⟩
        simp [h1, h2]
      · have hbf := Bool.eq_false_iff.mpr h1; simp [hbf]
    simp only [hcond, ↓reduceIte] at hok; cases hok
  have hnot : (!pm.2 || !jac.2) = false := by simp [hpm_ok.1, hpm_ok.2]
  simp only [hnot, Bool.false_eq_true, ↓reduceIte]
  set smR : ℝ := (sm : ℝ) / (ONE : ℝ)
  set tmR : ℝ := (tm : ℝ) / (ONE : ℝ)
  have hs0_le_s1 : s0 ≤ s1 := by
    have : (s0 : ℝ) / (ONE : ℝ) ≤ (s1 : ℝ) / (ONE : ℝ) := le_trans hs_box.1 hs_box.2
    rw [div_le_div_iff_of_pos_right hO] at this; exact_mod_cast this
  have ht0_le_t1 : t0 ≤ t1 := by
    have : (t0 : ℝ) / (ONE : ℝ) ≤ (t1 : ℝ) / (ONE : ℝ) := le_trans ht_box.1 ht_box.2
    rw [div_le_div_iff_of_pos_right hO] at this; exact_mod_cast this
  have hmid_bd : ∀ {a b : Int}, a ≤ b → a ≤ divFloorNat (a + b) 2 ∧ divFloorNat (a + b) 2 ≤ b := by
    intro a b hab; unfold divFloorNat; cases h : a + b <;>
      (dsimp only; simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at h ⊢; omega)
  have hsm_in : inIv smR (s0, s1) := by
    have hm := hmid_bd hs0_le_s1
    exact ⟨by rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast hm.1,
           by rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast hm.2⟩
  have htm_in : inIv tmR (t0, t1) := by
    have hm := hmid_bd ht0_le_t1
    exact ⟨by rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast hm.1,
           by rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast hm.2⟩
  have hpm_in : inVec2 (X_real smR tmR) pm.1 := inVec2_X_real ⟨le_refl _, le_refl _⟩ ⟨le_refl _, le_refl _⟩ hpm_ok.1
  have hds_in : inIv (s - smR) ds := by
    refine ⟨?_, ?_⟩
    · dsimp only [ds, smR]; rw [Int.cast_sub, sub_div]; linarith only [hs_box.1]
    · dsimp only [ds, smR]; rw [Int.cast_sub, sub_div]; linarith only [hs_box.2]
  have hdt_in : inIv (t - tmR) dt := by
    refine ⟨?_, ?_⟩
    · dsimp only [dt, tmR]; rw [Int.cast_sub, sub_div]; linarith only [ht_box.1]
    · dsimp only [dt, tmR]; rw [Int.cast_sub, sub_div]; linarith only [ht_box.2]
  have hmvf : ∀ (w : Plane) (wIv : Vec2Iv), inVec2 w wIv →
      inIv (dot2 w (X_real s t))
        (ivAdd (v2Dot wIv pm.1)
          (ivAdd (ivMul (v2Dot wIv jac.1.2.1) ds) (ivMul (v2Dot wIv jac.1.2.2) dt))) := by
    intro w wIv hw
    have hms : ∃ ξ, inIv ξ (s0, s1) ∧ dot2 w (X_real s t) - dot2 w (X_real smR t) = dot2 w (dXs_real ξ t) * (s - smR) := by
      rcases lt_trichotomy smR s with hlt | heq | hgt
      · have hd : ∀ u ∈ Icc smR s, HasDerivAt (fun x => dot2 w (X_real x t)) (dot2 w (dXs_real u t)) u := by
          intro u hu
          have hu_in : inIv u (s0, s1) := ⟨le_trans hsm_in.1 hu.1, le_trans hu.2 hs_box.2⟩
          have hnd := X_jac_iv_nondeg hu_in ht_box hpm_ok.2
          have hX := hasDerivAt_X_real_s hnd.1 hnd.2.1 (ne_of_lt hnd.2.2)
          exact hasDerivAt_dot2_const (f := fun x => X_real x t) w hX.1 hX.2
        obtain ⟨ξ, hξ, heq_sl⟩ := exists_hasDerivAt_eq_slope (fun x => dot2 w (X_real x t)) (fun x => dot2 w (dXs_real x t))
          hlt (fun u hu => (hd u hu).continuousAt.continuousWithinAt) (fun u hu => hd u (Ioo_subset_Icc_self hu))
        refine ⟨ξ, ⟨le_trans hsm_in.1 hξ.1.le, le_trans hξ.2.le hs_box.2⟩, ?_⟩
        exact ((eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp heq_sl).symm
      · exact ⟨s, hs_box, by subst heq; ring⟩
      · have hd : ∀ u ∈ Icc s smR, HasDerivAt (fun x => dot2 w (X_real x t)) (dot2 w (dXs_real u t)) u := by
          intro u hu
          have hu_in : inIv u (s0, s1) := ⟨le_trans hs_box.1 hu.1, le_trans hu.2 hsm_in.2⟩
          have hnd := X_jac_iv_nondeg hu_in ht_box hpm_ok.2
          have hX := hasDerivAt_X_real_s hnd.1 hnd.2.1 (ne_of_lt hnd.2.2)
          exact hasDerivAt_dot2_const (f := fun x => X_real x t) w hX.1 hX.2
        obtain ⟨ξ, hξ, heq_sl⟩ := exists_hasDerivAt_eq_slope (fun x => dot2 w (X_real x t)) (fun x => dot2 w (dXs_real x t))
          hgt (fun u hu => (hd u hu).continuousAt.continuousWithinAt) (fun u hu => hd u (Ioo_subset_Icc_self hu))
        refine ⟨ξ, ⟨le_trans hs_box.1 hξ.1.le, le_trans hξ.2.le hsm_in.2⟩, ?_⟩
        have h1 := (eq_div_iff (sub_ne_zero.mpr hgt.ne')).mp heq_sl
        linarith only [h1]
    have hmt : ∃ η, inIv η (t0, t1) ∧ dot2 w (X_real smR t) - dot2 w (X_real smR tmR) = dot2 w (dXt_real smR η) * (t - tmR) := by
      rcases lt_trichotomy tmR t with hlt | heq | hgt
      · have hd : ∀ v ∈ Icc tmR t, HasDerivAt (fun y => dot2 w (X_real smR y)) (dot2 w (dXt_real smR v)) v := by
          intro v hv
          have hv_in : inIv v (t0, t1) := ⟨le_trans htm_in.1 hv.1, le_trans hv.2 ht_box.2⟩
          have hnd := X_jac_iv_nondeg hsm_in hv_in hpm_ok.2
          have hX := hasDerivAt_X_real_t hnd.1 hnd.2.1 (ne_of_lt hnd.2.2)
          exact hasDerivAt_dot2_const (f := fun y => X_real smR y) w hX.1 hX.2
        obtain ⟨η, hη, heq_sl⟩ := exists_hasDerivAt_eq_slope (fun y => dot2 w (X_real smR y)) (fun y => dot2 w (dXt_real smR y))
          hlt (fun v hv => (hd v hv).continuousAt.continuousWithinAt) (fun v hv => hd v (Ioo_subset_Icc_self hv))
        refine ⟨η, ⟨le_trans htm_in.1 hη.1.le, le_trans hη.2.le ht_box.2⟩, ?_⟩
        exact ((eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp heq_sl).symm
      · exact ⟨t, ht_box, by subst heq; ring⟩
      · have hd : ∀ v ∈ Icc t tmR, HasDerivAt (fun y => dot2 w (X_real smR y)) (dot2 w (dXt_real smR v)) v := by
          intro v hv
          have hv_in : inIv v (t0, t1) := ⟨le_trans ht_box.1 hv.1, le_trans hv.2 htm_in.2⟩
          have hnd := X_jac_iv_nondeg hsm_in hv_in hpm_ok.2
          have hX := hasDerivAt_X_real_t hnd.1 hnd.2.1 (ne_of_lt hnd.2.2)
          exact hasDerivAt_dot2_const (f := fun y => X_real smR y) w hX.1 hX.2
        obtain ⟨η, hη, heq_sl⟩ := exists_hasDerivAt_eq_slope (fun y => dot2 w (X_real smR y)) (fun y => dot2 w (dXt_real smR y))
          hgt (fun v hv => (hd v hv).continuousAt.continuousWithinAt) (fun v hv => hd v (Ioo_subset_Icc_self hv))
        refine ⟨η, ⟨le_trans ht_box.1 hη.1.le, le_trans hη.2.le htm_in.2⟩, ?_⟩
        have h1 := (eq_div_iff (sub_ne_zero.mpr hgt.ne')).mp heq_sl
        linarith only [h1]
    obtain ⟨ξ, hξ, hs_eq⟩ := hms
    obtain ⟨η, hη, ht_eq⟩ := hmt
    have hj_s := (inVec2_X_jac hξ ht_box hpm_ok.2).2.2.1
    have hj_t := (inVec2_X_jac hsm_in hη hpm_ok.2).2.2.2
    have hsplit : dot2 w (X_real s t) =
        dot2 w (X_real smR tmR) + (dot2 w (dXs_real ξ t) * (s - smR) + dot2 w (dXt_real smR η) * (t - tmR)) := by
      linarith only [hs_eq, ht_eq]
    rw [hsplit]
    exact inIv_add (inIv_v2Dot hw hpm_in)
      (inIv_add (inIv_mul (inIv_v2Dot hw hj_s) hds_in) (inIv_mul (inIv_v2Dot hw hj_t) hdt_in))
  have hX_re : inIv (X_real s t).re (ivAdd pm.1.1 (ivAdd (ivMul jac.1.2.1.1 ds) (ivMul jac.1.2.2.1 dt))) := by
    have hm1 : ∃ ξ, inIv ξ (s0, s1) ∧ (X_real s t).re - (X_real smR t).re = (dXs_real ξ t).re * (s - smR) := by
      rcases lt_trichotomy smR s with hlt | heq | hgt
      · have hd : ∀ u ∈ Icc smR s, HasDerivAt (fun x => (X_real x t).re) (dXs_real u t).re u := fun u hu => by
          have hnd := X_jac_iv_nondeg ⟨le_trans hsm_in.1 hu.1, le_trans hu.2 hs_box.2⟩ ht_box hpm_ok.2
          exact (hasDerivAt_X_real_s hnd.1 hnd.2.1 (ne_of_lt hnd.2.2)).1
        obtain ⟨ξ, hξ, heq_sl⟩ := exists_hasDerivAt_eq_slope _ _ hlt (fun u hu => (hd u hu).continuousAt.continuousWithinAt) (fun u hu => hd u (Ioo_subset_Icc_self hu))
        exact ⟨ξ, ⟨le_trans hsm_in.1 hξ.1.le, le_trans hξ.2.le hs_box.2⟩, ((eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp heq_sl).symm⟩
      · exact ⟨s, hs_box, by subst heq; ring⟩
      · have hd : ∀ u ∈ Icc s smR, HasDerivAt (fun x => (X_real x t).re) (dXs_real u t).re u := fun u hu => by
          have hnd := X_jac_iv_nondeg ⟨le_trans hs_box.1 hu.1, le_trans hu.2 hsm_in.2⟩ ht_box hpm_ok.2
          exact (hasDerivAt_X_real_s hnd.1 hnd.2.1 (ne_of_lt hnd.2.2)).1
        obtain ⟨ξ, hξ, heq_sl⟩ := exists_hasDerivAt_eq_slope _ _ hgt (fun u hu => (hd u hu).continuousAt.continuousWithinAt) (fun u hu => hd u (Ioo_subset_Icc_self hu))
        exact ⟨ξ, ⟨le_trans hs_box.1 hξ.1.le, le_trans hξ.2.le hsm_in.2⟩, by linarith only [(eq_div_iff (sub_ne_zero.mpr hgt.ne')).mp heq_sl]⟩
    have hm2 : ∃ η, inIv η (t0, t1) ∧ (X_real smR t).re - (X_real smR tmR).re = (dXt_real smR η).re * (t - tmR) := by
      rcases lt_trichotomy tmR t with hlt | heq | hgt
      · have hd : ∀ v ∈ Icc tmR t, HasDerivAt (fun y => (X_real smR y).re) (dXt_real smR v).re v := fun v hv => by
          have hnd := X_jac_iv_nondeg hsm_in ⟨le_trans htm_in.1 hv.1, le_trans hv.2 ht_box.2⟩ hpm_ok.2
          exact (hasDerivAt_X_real_t hnd.1 hnd.2.1 (ne_of_lt hnd.2.2)).1
        obtain ⟨η, hη, heq_sl⟩ := exists_hasDerivAt_eq_slope _ _ hlt (fun v hv => (hd v hv).continuousAt.continuousWithinAt) (fun v hv => hd v (Ioo_subset_Icc_self hv))
        exact ⟨η, ⟨le_trans htm_in.1 hη.1.le, le_trans hη.2.le ht_box.2⟩, ((eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp heq_sl).symm⟩
      · exact ⟨t, ht_box, by subst heq; ring⟩
      · have hd : ∀ v ∈ Icc t tmR, HasDerivAt (fun y => (X_real smR y).re) (dXt_real smR v).re v := fun v hv => by
          have hnd := X_jac_iv_nondeg hsm_in ⟨le_trans ht_box.1 hv.1, le_trans hv.2 htm_in.2⟩ hpm_ok.2
          exact (hasDerivAt_X_real_t hnd.1 hnd.2.1 (ne_of_lt hnd.2.2)).1
        obtain ⟨η, hη, heq_sl⟩ := exists_hasDerivAt_eq_slope _ _ hgt (fun v hv => (hd v hv).continuousAt.continuousWithinAt) (fun v hv => hd v (Ioo_subset_Icc_self hv))
        exact ⟨η, ⟨le_trans ht_box.1 hη.1.le, le_trans hη.2.le htm_in.2⟩, by linarith only [(eq_div_iff (sub_ne_zero.mpr hgt.ne')).mp heq_sl]⟩
    obtain ⟨ξ, hξ, e1⟩ := hm1; obtain ⟨η, hη, e2⟩ := hm2
    have hsp : (X_real s t).re = (X_real smR tmR).re + ((dXs_real ξ t).re * (s - smR) + (dXt_real smR η).re * (t - tmR)) := by linarith only [e1, e2]
    rw [hsp]
    exact inIv_add hpm_in.1 (inIv_add (inIv_mul (inVec2_X_jac hξ ht_box hpm_ok.2).2.2.1.1 hds_in)
                                      (inIv_mul (inVec2_X_jac hsm_in hη hpm_ok.2).2.2.2.1 hdt_in))
  have hX_im : inIv (X_real s t).im (ivAdd pm.1.2 (ivAdd (ivMul jac.1.2.1.2 ds) (ivMul jac.1.2.2.2 dt))) := by
    have hm1 : ∃ ξ, inIv ξ (s0, s1) ∧ (X_real s t).im - (X_real smR t).im = (dXs_real ξ t).im * (s - smR) := by
      rcases lt_trichotomy smR s with hlt | heq | hgt
      · have hd : ∀ u ∈ Icc smR s, HasDerivAt (fun x => (X_real x t).im) (dXs_real u t).im u := fun u hu => by
          have hnd := X_jac_iv_nondeg ⟨le_trans hsm_in.1 hu.1, le_trans hu.2 hs_box.2⟩ ht_box hpm_ok.2
          exact (hasDerivAt_X_real_s hnd.1 hnd.2.1 (ne_of_lt hnd.2.2)).2
        obtain ⟨ξ, hξ, heq_sl⟩ := exists_hasDerivAt_eq_slope _ _ hlt (fun u hu => (hd u hu).continuousAt.continuousWithinAt) (fun u hu => hd u (Ioo_subset_Icc_self hu))
        exact ⟨ξ, ⟨le_trans hsm_in.1 hξ.1.le, le_trans hξ.2.le hs_box.2⟩, ((eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp heq_sl).symm⟩
      · exact ⟨s, hs_box, by subst heq; ring⟩
      · have hd : ∀ u ∈ Icc s smR, HasDerivAt (fun x => (X_real x t).im) (dXs_real u t).im u := fun u hu => by
          have hnd := X_jac_iv_nondeg ⟨le_trans hs_box.1 hu.1, le_trans hu.2 hsm_in.2⟩ ht_box hpm_ok.2
          exact (hasDerivAt_X_real_s hnd.1 hnd.2.1 (ne_of_lt hnd.2.2)).2
        obtain ⟨ξ, hξ, heq_sl⟩ := exists_hasDerivAt_eq_slope _ _ hgt (fun u hu => (hd u hu).continuousAt.continuousWithinAt) (fun u hu => hd u (Ioo_subset_Icc_self hu))
        exact ⟨ξ, ⟨le_trans hs_box.1 hξ.1.le, le_trans hξ.2.le hsm_in.2⟩, by linarith only [(eq_div_iff (sub_ne_zero.mpr hgt.ne')).mp heq_sl]⟩
    have hm2 : ∃ η, inIv η (t0, t1) ∧ (X_real smR t).im - (X_real smR tmR).im = (dXt_real smR η).im * (t - tmR) := by
      rcases lt_trichotomy tmR t with hlt | heq | hgt
      · have hd : ∀ v ∈ Icc tmR t, HasDerivAt (fun y => (X_real smR y).im) (dXt_real smR v).im v := fun v hv => by
          have hnd := X_jac_iv_nondeg hsm_in ⟨le_trans htm_in.1 hv.1, le_trans hv.2 ht_box.2⟩ hpm_ok.2
          exact (hasDerivAt_X_real_t hnd.1 hnd.2.1 (ne_of_lt hnd.2.2)).2
        obtain ⟨η, hη, heq_sl⟩ := exists_hasDerivAt_eq_slope _ _ hlt (fun v hv => (hd v hv).continuousAt.continuousWithinAt) (fun v hv => hd v (Ioo_subset_Icc_self hv))
        exact ⟨η, ⟨le_trans htm_in.1 hη.1.le, le_trans hη.2.le ht_box.2⟩, ((eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp heq_sl).symm⟩
      · exact ⟨t, ht_box, by subst heq; ring⟩
      · have hd : ∀ v ∈ Icc t tmR, HasDerivAt (fun y => (X_real smR y).im) (dXt_real smR v).im v := fun v hv => by
          have hnd := X_jac_iv_nondeg hsm_in ⟨le_trans ht_box.1 hv.1, le_trans hv.2 htm_in.2⟩ hpm_ok.2
          exact (hasDerivAt_X_real_t hnd.1 hnd.2.1 (ne_of_lt hnd.2.2)).2
        obtain ⟨η, hη, heq_sl⟩ := exists_hasDerivAt_eq_slope _ _ hgt (fun v hv => (hd v hv).continuousAt.continuousWithinAt) (fun v hv => hd v (Ioo_subset_Icc_self hv))
        exact ⟨η, ⟨le_trans ht_box.1 hη.1.le, le_trans hη.2.le htm_in.2⟩, by linarith only [(eq_div_iff (sub_ne_zero.mpr hgt.ne')).mp heq_sl]⟩
    obtain ⟨ξ, hξ, e1⟩ := hm1; obtain ⟨η, hη, e2⟩ := hm2
    have hsp : (X_real s t).im = (X_real smR tmR).im + ((dXs_real ξ t).im * (s - smR) + (dXt_real smR η).im * (t - tmR)) := by linarith only [e1, e2]
    rw [hsp]
    exact inIv_add hpm_in.2 (inIv_add (inIv_mul (inVec2_X_jac hξ ht_box hpm_ok.2).2.2.1.2 hds_in)
                                      (inIv_mul (inVec2_X_jac hsm_in hη hpm_ok.2).2.2.2.2 hdt_in))
  exact ⟨⟨hX_re, hX_im⟩, hmvf nStar_R NSTAR_IV inVec2_nStar, hmvf uAlong_R UALONG_IV inVec2_uAlong, hmvf⟩

def inStripReal (st : StripBox) (s t : ℝ) : Prop :=
  inIv s st.1 ∧ inIv t st.2.1 ∧
  inIv (dot2 uAlong_R (X_real s t)) st.2.2.1 ∧
  inIv (dot2 nStar_R (X_real s t)) st.2.2.2

private lemma inStripBox_sound {st : StripBox} {s0 s1 t0 t1 : Int} {uIv vIv : Iv} {s t : ℝ}
    (hs : inIv s (s0, s1)) (ht : inIv t (t0, t1))
    (hu : inIv (dot2 uAlong_R (X_real s t)) uIv) (hv : inIv (dot2 nStar_R (X_real s t)) vIv)
    (hok : inStripBox st s0 s1 t0 t1 uIv vIv = true) :
    inStripReal st s t := by
  have hO := one_pos_R
  unfold inStripBox at hok
  simp only [decide_eq_true_eq, Bool.and_eq_true] at hok
  have hsub : ∀ {x : ℝ} {a b : Iv}, inIv x a → b.1 ≤ a.1 → a.2 ≤ b.2 → inIv x b := fun hx h1 h2 =>
    ⟨le_trans (by rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast h1) hx.1,
     le_trans hx.2 (by rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast h2)⟩
  exact ⟨hsub hs hok.1.1.1.1.1.1.1 hok.1.1.1.1.1.1.2,
         hsub ht hok.1.1.1.1.1.2 hok.1.1.1.1.2,
         hsub hu hok.1.1.1.2 hok.1.1.2,
         hsub hv hok.1.2 hok.2⟩

lemma checkQuadLeaf_sound {strips : List StripBox} {op : Nat} {s0 s1 t0 t1 : Int} {s t : ℝ}
    (hs0_nn : 0 ≤ s) (ht_real : t ∈ Icc (-tau_R) tau_R)
    (hs_in : inIv s (s0, s1)) (ht_in : inIv t (t0, t1))
    (hOv : inAHstar_st s t ∧ inAHstar_st (-s) (-t))
    (hok : checkQuadLeaf strips (s0, s1, t0, t1) op = true) :
    op ≥ 100 ∧
    ∃ stP stN,
      strips[(op - 100) / 32]? = some stP ∧
      strips[(op - 100) % 32]? = some stN ∧
      inStripReal stP s t ∧ inStripReal stN (-s) (-t) := by
  have hO := one_pos_R
  unfold checkQuadLeaf at hok; dsimp only at hok
  set mp := evalMvfBox s0 s1 t0 t1
  set mn := evalMvfBox (-s1) (-s0) (-t1) (-t0)
  have hboth : mp.2 = true ∧ mn.2 = true := by
    by_contra hbad
    have hcond : (!mp.2 || !mn.2) = true := by
      by_cases h1 : mp.2 = true
      · have h2 : mn.2 = false := Bool.eq_false_iff.mpr fun h => hbad ⟨h1, h⟩; simp [h1, h2]
      · have hbf := Bool.eq_false_iff.mpr h1; simp [hbf]
    simp only [hcond, ↓reduceIte] at hok; cases hok
  have hnot : (!mp.2 || !mn.2) = false := by simp [hboth.1, hboth.2]
  simp only [hnot, Bool.false_eq_true, ↓reduceIte] at hok
  have hs_neg : inIv (-s) (-s1, -s0) := inIv_neg hs_in
  have ht_neg : inIv (-t) (-t1, -t0) := inIv_neg ht_in
  have hMP := evalMvfBox_sound hs_in ht_in hboth.1
  have hMN := evalMvfBox_sound hs_neg ht_neg hboth.2
  have hnsP_le : mp.1.2.2.2.2.1.2 ≤ CSTAR_IV.1 → dot2 nStar_R (X_real s t) ≤ cStar_R := fun h => by
    have hR : (mp.1.2.2.2.2.1.2 : ℝ) / (ONE : ℝ) ≤ (CSTAR_IV.1 : ℝ) / (ONE : ℝ) := by
      rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast h
    linarith only [hMP.2.1.2, inIv_cStar.1, hR]
  have hnsN_le : mn.1.2.2.2.2.1.2 ≤ CSTAR_IV.1 → dot2 nStar_R (X_real (-s) (-t)) ≤ cStar_R := fun h => by
    have hR : (mn.1.2.2.2.2.1.2 : ℝ) / (ONE : ℝ) ≤ (CSTAR_IV.1 : ℝ) / (ONE : ℝ) := by
      rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast h
    linarith only [hMN.2.1.2, inIv_cStar.1, hR]
  by_cases hop2 : op = 2
  · subst hop2; simp only [beq_self_eq_true, ↓reduceIte, ivLe, decide_eq_true_eq, Bool.and_eq_true] at hok
    have h1 := hnsP_le hok.1; have h2 := hnsN_le hok.2
    have hA1 : inAH_st s t := hOv.1.resolve_right (not_lt.mpr h1)
    have hA2 : inAH_st (-s) (-t) := hOv.2.resolve_right (not_lt.mpr h2)
    exact absurd ⟨hA1, hA2⟩ (inAH_st_mutual_exclusion s t)
  · have hne2 : (op == 2) = false := beq_false_of_ne hop2
    simp only [hne2, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases hop3 : op = 3
    · subst hop3; simp only [beq_self_eq_true, ↓reduceIte, ivLe, ivGt, decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true] at hok
      have h2 := hnsN_le hok.2
      have hA2 : inAH_st (-s) (-t) := hOv.2.resolve_right (not_lt.mpr h2)
      have hnbP := hMP.2.2.2 nBase_R nBaseIv inVec2_nBase
      have hcrP := inIv_v2Cross inVec2_vLT (inVec2_sub hMP.1 inVec2_Lth)
      have habove : inAH_right (X_real s t) := by
        rcases hok.1 with hc | hb
        · exact Or.inl (lt_of_le_of_lt hcrP.2 (div_neg_of_neg_of_pos (by exact_mod_cast hc) hO))
        · have hR : (cBaseIv.2 : ℝ) / (ONE : ℝ) <
              ((ivAdd (v2Dot nBaseIv mp.1.2.1)
                (ivAdd (ivMul (v2Dot nBaseIv mp.1.2.2.1) (s0 - divFloorNat (s0 + s1) 2, s1 - divFloorNat (s0 + s1) 2))
                       (ivMul (v2Dot nBaseIv mp.1.2.2.2.1) (t0 - divFloorNat (t0 + t1) 2, t1 - divFloorNat (t0 + t1) 2)))).1 : ℝ) / (ONE : ℝ) := by
            rw [div_lt_div_iff_of_pos_right hO]; exact_mod_cast hb
          exact Or.inr (by linarith only [hnbP.1, inIv_cBase.2, hR])
      rcases lt_or_eq_of_le hs0_nn with hs_pos | rfl
      · have hA1 : inAH_st s t := by unfold inAH_st; simp only [hs_pos, ↓reduceIte]; exact habove
        exact absurd ⟨hA1, hA2⟩ (inAH_st_mutual_exclusion s t)
      · have ht_pos : 0 < t := (inAH_right_at_zero_iff ht_real).mp habove
        unfold inAH_st at hA2; simp only [neg_zero, lt_irrefl, ↓reduceIte] at hA2; linarith only [ht_pos, hA2]
    · have hne3 : (op == 3) = false := beq_false_of_ne hop3
      simp only [hne3, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases hop4 : op = 4
      · subst hop4; simp only [beq_self_eq_true, ↓reduceIte, ivLe, ivLt, decide_eq_true_eq, Bool.and_eq_true] at hok
        have h1 := hnsP_le hok.2
        have hA1 : inAH_st s t := hOv.1.resolve_right (not_lt.mpr h1)
        have hnbP := hMP.2.2.2 nBase_R nBaseIv inVec2_nBase
        have hcrP := inIv_v2Cross inVec2_vLT (inVec2_sub hMP.1 inVec2_Lth)
        have hbel : below_GammaR (X_real s t) :=
          ⟨lt_of_lt_of_le (div_pos (by exact_mod_cast hok.1.1) hO) hcrP.1,
           by
             have hR : ((ivAdd (v2Dot nBaseIv mp.1.2.1)
                 (ivAdd (ivMul (v2Dot nBaseIv mp.1.2.2.1) (s0 - divFloorNat (s0 + s1) 2, s1 - divFloorNat (s0 + s1) 2))
                        (ivMul (v2Dot nBaseIv mp.1.2.2.2.1) (t0 - divFloorNat (t0 + t1) 2, t1 - divFloorNat (t0 + t1) 2)))).2 : ℝ) / (ONE : ℝ) <
                 (cBaseIv.1 : ℝ) / (ONE : ℝ) := by
               rw [div_lt_div_iff_of_pos_right hO]; exact_mod_cast hok.1.2
             linarith only [hnbP.2, inIv_cBase.1, hR]⟩
        rcases lt_or_eq_of_le hs0_nn with hs_pos | rfl
        · unfold inAH_st at hA1; simp only [hs_pos, ↓reduceIte] at hA1
          rcases hA1 with h | h <;> linarith only [hbel.1, hbel.2, h]
        · have ht_neg' : t < 0 := (below_GammaR_at_zero_iff ht_real).mp hbel
          unfold inAH_st at hA1; simp only [lt_irrefl, ↓reduceIte] at hA1; linarith only [ht_neg', hA1]
      · have hne4 : (op == 4) = false := beq_false_of_ne hop4
        simp only [hne4, Bool.false_eq_true, ↓reduceIte] at hok
        by_cases h100 : op ≥ 100
        · simp only [h100, ↓reduceIte] at hok
          set iPos := (op - 100) / 32
          set iNeg := (op - 100) % 32
          cases hsp : strips[iPos]? with
          | none => simp [iPos, hsp] at hok
          | some stP =>
            cases hsn : strips[iNeg]? with
            | none => simp [iPos, iNeg, hsp, hsn] at hok
            | some stN =>
              simp only [iPos, iNeg, hsp, hsn, Bool.and_eq_true] at hok
              exact ⟨h100, stP, stN, rfl, rfl,
                inStripBox_sound hs_in ht_in hMP.2.2.1 hMP.2.1 hok.1,
                inStripBox_sound hs_neg ht_neg hMN.2.2.1 hMN.2.1 hok.2⟩
        · simp [h100] at hok

theorem checkQuadLoop_sound {strips : List StripBox} {ops : List Nat} {stack : List QuadBox}
    (hok : checkQuadLoop strips ops stack = true)
    {s t : ℝ} (hs0 : 0 ≤ s) (ht_real : t ∈ Icc (-tau_R) tau_R)
    (hOv : inAHstar_st s t ∧ inAHstar_st (-s) (-t))
    (hmem : ∃ b ∈ stack, inIv s (b.1, b.2.1) ∧ inIv t (b.2.2.1, b.2.2.2)) :
    ∃ op ∈ ops, op ≥ 100 ∧
      ∃ stP stN,
        strips[(op - 100) / 32]? = some stP ∧
        strips[(op - 100) % 32]? = some stN ∧
        inStripReal stP s t ∧ inStripReal stN (-s) (-t) := by
  induction ops generalizing stack with
  | nil =>
    cases stack with
    | nil => obtain ⟨b, hb, _⟩ := hmem; cases hb
    | cons _ _ => simp [checkQuadLoop] at hok
  | cons op rest ih =>
    cases stack with
    | nil => simp [checkQuadLoop] at hok
    | cons b stRest =>
      rcases b with ⟨s0, s1, t0, t1⟩
      unfold checkQuadLoop at hok; dsimp only at hok
      by_cases hop0 : op = 0
      · subst hop0; simp only [beq_self_eq_true, ↓reduceIte] at hok
        set sm := divFloorNat (s0 + s1) 2
        obtain ⟨op', hop'_mem, hres⟩ := ih hok (by
          obtain ⟨b', hb', hs', ht'⟩ := hmem
          rcases List.mem_cons.mp hb' with rfl | hb_tl
          · rcases le_total s ((sm : ℝ) / (ONE : ℝ)) with hle | hge
            · exact ⟨(s0, sm, t0, t1), List.mem_cons_self, ⟨hs'.1, hle⟩, ht'⟩
            · exact ⟨(sm, s1, t0, t1), List.mem_cons_of_mem _ List.mem_cons_self, ⟨hge, hs'.2⟩, ht'⟩
          · exact ⟨b', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb_tl), hs', ht'⟩)
        exact ⟨op', List.mem_cons_of_mem _ hop'_mem, hres⟩
      · have hne0 : (op == 0) = false := beq_false_of_ne hop0
        simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hok
        by_cases hop1 : op = 1
        · subst hop1; simp only [beq_self_eq_true, ↓reduceIte] at hok
          set tm := divFloorNat (t0 + t1) 2
          obtain ⟨op', hop'_mem, hres⟩ := ih hok (by
            obtain ⟨b', hb', hs', ht'⟩ := hmem
            rcases List.mem_cons.mp hb' with rfl | hb_tl
            · rcases le_total t ((tm : ℝ) / (ONE : ℝ)) with hle | hge
              · exact ⟨(s0, s1, t0, tm), List.mem_cons_self, hs', ⟨ht'.1, hle⟩⟩
              · exact ⟨(s0, s1, tm, t1), List.mem_cons_of_mem _ List.mem_cons_self, hs', ⟨hge, ht'.2⟩⟩
            · exact ⟨b', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb_tl), hs', ht'⟩)
          exact ⟨op', List.mem_cons_of_mem _ hop'_mem, hres⟩
        · have hne1 : (op == 1) = false := beq_false_of_ne hop1
          simp only [hne1, Bool.false_eq_true, ↓reduceIte] at hok
          have hpair : checkQuadLeaf strips (s0, s1, t0, t1) op = true ∧ checkQuadLoop strips rest stRest = true := by
            cases hlf : checkQuadLeaf strips (s0, s1, t0, t1) op with
            | false => simp [hlf] at hok
            | true => simp [hlf] at hok; exact ⟨rfl, hok⟩
          obtain ⟨b', hb', hs', ht'⟩ := hmem
          rcases List.mem_cons.mp hb' with rfl | hb_tl
          · exact ⟨op, List.mem_cons_self, checkQuadLeaf_sound hs0 ht_real hs' ht' hOv hpair.1⟩
          · obtain ⟨op', hop'_mem, hres⟩ := ih hpair.2 ⟨b', hb_tl, hs', ht'⟩
            exact ⟨op', List.mem_cons_of_mem _ hop'_mem, hres⟩

theorem checkFeasiblePairs63_sound {strips : List StripBox} {coveredPairs : List (Nat × Nat)}
    (hok : checkFeasiblePairs63 strips coveredPairs = true)
    {i1 i2 : Nat} (hi1 : i1 < 11) (hi2 : i2 < 22) (hord : i2 ≤ i1 ∨ 11 ≤ i2)
    {st1 st2 : StripBox} (h1 : strips[i1]? = some st1) (h2 : strips[i2]? = some st2)
    (hs_feas : 0 ≤ st1.1.2 + st2.1.2) (ht_feas : st1.2.1.1 + st2.2.1.1 ≤ 0) :
    (i1, i2) ∈ coveredPairs := by
  have hrow := checkAllRange_sound hok i1 hi1
  rw [h1] at hrow
  have hcol := checkAllRange_sound hrow i2 hi2
  have hord_b : (decide (i2 ≤ i1) || decide (i2 ≥ 11)) = true := by
    rcases hord with h | h <;> simp [h]
  simp only [hord_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h2] at hcol
  have hnot_inf : (decide (st1.1.2 + st2.1.2 < 0) || decide (st1.2.1.1 + st2.2.1.1 > 0)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp only [hnot_inf, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hcol
  obtain ⟨⟨a, b⟩, hmem, rfl, rfl⟩ := hcol
  exact hmem

end C13b
