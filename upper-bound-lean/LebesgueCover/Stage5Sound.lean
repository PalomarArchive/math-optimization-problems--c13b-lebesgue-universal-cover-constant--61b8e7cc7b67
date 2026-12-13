module

public import LebesgueCover.GibbsCover


@[expose] public section

open Real Complex Set MeasureTheory
open scoped ENNReal

namespace C13b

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

private lemma monotoneOn_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hp : ∀ x ∈ Ioo a b, 0 ≤ f' x) :
    MonotoneOn f (Icc a b) := by
  intro x hx y hy hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_refl _
  · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun u hu => (hd u ⟨le_trans hx.1 hu.1, le_trans hu.2 hy.2⟩).continuousAt.continuousWithinAt)
      (fun u hu => hd u ⟨le_trans hx.1 hu.1.le, le_trans hu.2.le hy.2⟩)
    have hp_c := hp c ⟨lt_of_le_of_lt hx.1 hc.1, lt_of_lt_of_le hc.2 hy.2⟩
    have hpos : 0 < y - x := sub_pos.mpr hlt
    have hmul : f y - f x = f' c * (y - x) := ((eq_div_iff hpos.ne').mp hsl).symm
    nlinarith only [hmul, hp_c, hpos]

private lemma circleCircleReal_dist {c1 c2 : Plane} {flip : Bool}
    (h1 : 0 < ‖c2 - c1‖ ^ 2) (h2 : ‖c2 - c1‖ ^ 2 ≤ 4) :
    ‖circleCircleReal c1 c2 flip - c1‖ = 1 ∧ ‖circleCircleReal c1 c2 flip - c2‖ = 1 :=
  let h := circleCircleReal_dist_and_branch (flipSign := flip) h1 h2; ⟨h.1, h.2.1⟩

private lemma ivUnion_bounds (a b : Iv) :
    (ivUnion a b).1 ≤ a.1 ∧ (ivUnion a b).1 ≤ b.1 ∧
    a.2 ≤ (ivUnion a b).2 ∧ b.2 ≤ (ivUnion a b).2 := by
  unfold ivUnion; dsimp only; split_ifs <;> omega

private lemma hasDerivAt_dot2_const {f : ℝ → Plane} {dx dy t : ℝ} (w : Plane)
    (hx : HasDerivAt (fun u => (f u).re) dx t) (hy : HasDerivAt (fun u => (f u).im) dy t) :
    HasDerivAt (fun u => dot2 w (f u)) (dot2 w ⟨dx, dy⟩) t := by
  convert (hx.const_mul w.re).add (hy.const_mul w.im) using 1
  · funext u; rfl
  · unfold dot2; rfl

private lemma divFloorNat_mul_le (a : Int) {d : Nat} (hd : 0 < d) :
    divFloorNat a d * (d : Int) ≤ a := by
  cases a with
  | ofNat n =>
    unfold divFloorNat; dsimp only; simp only [Int.ofNat_eq_natCast]
    exact_mod_cast Nat.div_mul_le_self n d
  | negSucc n =>
    unfold divFloorNat; dsimp only; rw [Int.negSucc_eq, Int.negSucc_eq]
    have h : (n : Int) < (d : Int) * (((n / d : Nat) : Int) + 1) := by exact_mod_cast Nat.lt_mul_div_succ n hd
    nlinarith only [h]

private lemma lt_divFloorNat_add_one_mul (a : Int) {d : Nat} (hd : 0 < d) :
    a < (divFloorNat a d + 1) * (d : Int) := by
  cases a with
  | ofNat n =>
    unfold divFloorNat; dsimp only; simp only [Int.ofNat_eq_natCast]
    have h : (n : Int) < (d : Int) * (((n / d : Nat) : Int) + 1) := by exact_mod_cast Nat.lt_mul_div_succ n hd
    nlinarith only [h]
  | negSucc n =>
    unfold divFloorNat; dsimp only; rw [Int.negSucc_eq, Int.negSucc_eq]
    have h : (d : Int) * ((n / d : Nat) : Int) ≤ (n : Int) := by exact_mod_cast Nat.mul_div_le n d
    nlinarith only [h]


lemma segDist2MaxLtOne_sound {pa pb c : Plane} {ia ib ic : Vec2Iv}
    (hpa : inVec2 pa ia) (hpb : inVec2 pb ib) (hc : inVec2 c ic)
    (hchk : segDist2MaxLtOne ia ib ic = true) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ‖(1 - u) • pa + u • pb - c‖ ^ 2 < 1 := by
  have hO := one_pos_R
  unfold segDist2MaxLtOne at hchk
  simp only [decide_eq_true_eq, Bool.and_eq_true] at hchk
  have h1 : ‖pa - c‖ ^ 2 < 1 := by
    have hd := inIv_v2Dist2 hpa hc
    have hR : ((v2Dist2 ia ic).2 : ℝ) / (ONE : ℝ) < 1 := by
      rw [div_lt_one hO]; exact_mod_cast hchk.1
    linarith only [hd.2, hR]
  have h2 : ‖pb - c‖ ^ 2 < 1 := by
    have hd := inIv_v2Dist2 hpb hc
    have hR : ((v2Dist2 ib ic).2 : ℝ) / (ONE : ℝ) < 1 := by
      rw [div_lt_one hO]; exact_mod_cast hchk.2
    linarith only [hd.2, hR]
  have hna : ‖pa - c‖ < 1 := by nlinarith only [h1, norm_nonneg (pa - c)]
  have hnb : ‖pb - c‖ < 1 := by nlinarith only [h2, norm_nonneg (pb - c)]
  have hsp : (1 - u) • pa + u • pb - c = (1 - u) • (pa - c) + u • (pb - c) := by module
  have htri : ‖(1 - u) • pa + u • pb - c‖ < 1 := by
    rw [hsp]
    calc ‖(1 - u) • (pa - c) + u • (pb - c)‖
        ≤ ‖(1 - u) • (pa - c)‖ + ‖u • (pb - c)‖ := norm_add_le _ _
      _ = (1 - u) * ‖pa - c‖ + u * ‖pb - c‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith only [hu.2]), Real.norm_of_nonneg hu.1]
      _ < (1 - u) * 1 + u * 1 := by
          by_cases h0 : u = 0
          · subst h0; linarith only [hna]
          · have hpos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm h0)
            nlinarith only [hpos, hu.2, hna, hnb]
      _ = 1 := by ring
  nlinarith only [htri, norm_nonneg ((1 - u) • pa + u • pb - c)]

lemma segDist2MinGtOne_sound {pa pb c : Plane} {ia ib ic : Vec2Iv}
    (hpa : inVec2 pa ia) (hpb : inVec2 pb ib) (hc : inVec2 c ic)
    (hchk : segDist2MinGtOne ia ib ic = true) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    1 < ‖(1 - u) • pa + u • pb - c‖ ^ 2 := by
  have hO := one_pos_R
  unfold segDist2MinGtOne at hchk; dsimp only at hchk
  have hgt_a : (v2Dist2 ia ic).1 > ONE := by
    by_contra hle; have h1 : (v2Dist2 ia ic).1 ≤ ONE := by omega
    simp only [h1, decide_true, Bool.true_or, ↓reduceIte] at hchk; cases hchk
  have hgt_b : (v2Dist2 ib ic).1 > ONE := by
    by_contra hle; have h1 : (v2Dist2 ib ic).1 ≤ ONE := by omega
    simp only [h1, decide_true, Bool.or_true, ↓reduceIte] at hchk; cases hchk
  have hnot_ab : ((v2Dist2 ia ic).1 ≤ ONE || (v2Dist2 ib ic).1 ≤ ONE) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp only [hnot_ab, Bool.false_eq_true, ↓reduceIte] at hchk
  have hna2 : 1 < ‖pa - c‖ ^ 2 := by
    have hd := inIv_v2Dist2 hpa hc
    have hR : (1 : ℝ) < ((v2Dist2 ia ic).1 : ℝ) / (ONE : ℝ) := by
      rw [one_lt_div hO]; exact_mod_cast hgt_a
    linarith only [hd.1, hR]
  have hnb2 : 1 < ‖pb - c‖ ^ 2 := by
    have hd := inIv_v2Dist2 hpb hc
    have hR : (1 : ℝ) < ((v2Dist2 ib ic).1 : ℝ) / (ONE : ℝ) := by
      rw [one_lt_div hO]; exact_mod_cast hgt_b
    linarith only [hd.1, hR]
  set r0 := pa - c; set r1 := pb - c; set dv := pb - pa
  have hr0_in : inVec2 r0 (v2Sub ia ic) := inVec2_sub hpa hc
  have hr1_in : inVec2 r1 (v2Sub ib ic) := inVec2_sub hpb hc
  have hdv_in : inVec2 dv (v2Sub ib ia) := inVec2_sub hpb hpa
  have hsp0 : (1 - u) • pa + u • pb - c = r0 + u • dv := by dsimp only [r0, dv]; module
  have hsp1 : (1 - u) • pa + u • pb - c = r1 + (-(1 - u)) • dv := by dsimp only [r1, dv]; module
  by_cases h1 : (v2Dot (v2Sub ia ic) (v2Sub ib ia)).1 ≥ 0
  · have hdot : 0 ≤ dot2 r0 dv :=
      le_trans (div_nonneg (by exact_mod_cast h1) hO.le) (inIv_v2Dot hr0_in hdv_in).1
    rw [hsp0, norm_add_sq_dot2, dot2_smul_right]
    nlinarith only [hna2, hu.1, hdot, sq_nonneg ‖u • dv‖]
  · simp only [h1, ↓reduceIte] at hchk
    by_cases h2 : (v2Dot (v2Sub ib ic) (v2Sub ib ia)).2 ≤ 0
    · have hdot : dot2 r1 dv ≤ 0 :=
        le_trans (inIv_v2Dot hr1_in hdv_in).2 (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h2) hO.le)
      rw [hsp1, norm_add_sq_dot2, dot2_smul_right]
      nlinarith only [hnb2, hu.2, hdot, sq_nonneg ‖(-(1 - u)) • dv‖]
    · simp only [h2, ↓reduceIte] at hchk
      set c0Iv := v2Dot (v2Sub ia ic) (v2Sub ia ic)
      set c1Iv := ivScaleInt (v2Dot (v2Sub ia ic) (v2Sub ib ia)) 2
      set c2Iv := v2Dot (v2Sub ib ia) (v2Sub ib ia)
      have hc2_pos : c2Iv.1 > 0 := by
        by_contra hle; have hle' : c2Iv.1 ≤ 0 := by omega
        simp only [c2Iv, hle', ↓reduceIte] at hchk; cases hchk
      have hnot_c2 : ¬ (c2Iv.1 ≤ 0) := by omega
      simp only [c2Iv, hnot_c2, ↓reduceIte, decide_eq_true_eq] at hchk
      have hc0_in : inIv (‖r0‖ ^ 2) c0Iv := by rw [← dot2_self]; exact inIv_v2Dot hr0_in hr0_in
      have hc1_in : inIv (2 * dot2 r0 dv) c1Iv := by
        have := inIv_scaleInt (inIv_v2Dot hr0_in hdv_in) 2; push_cast at this; simpa [mul_comm] using this
      have hc2_in : inIv (‖dv‖ ^ 2) c2Iv := by rw [← dot2_self]; exact inIv_v2Dot hdv_in hdv_in
      have h4c2_in : inIv (4 * ‖dv‖ ^ 2) (ivScaleInt c2Iv 4) := by
        have := inIv_scaleInt hc2_in 4; push_cast at this; simpa [mul_comm] using this
      have h4c2_pos : (ivScaleInt c2Iv 4).1 > 0 := by unfold ivScaleInt; split_ifs <;> omega
      have hmin_in := inIv_sub hc0_in (inIv_div (inIv_sq hc1_in) h4c2_in (Or.inl h4c2_pos))
      have hmin_gt : 1 < ‖r0‖ ^ 2 - (2 * dot2 r0 dv) ^ 2 / (4 * ‖dv‖ ^ 2) := by
        have hR : (1 : ℝ) < ((ivSub c0Iv (ivDiv (ivSq c1Iv) (ivScaleInt c2Iv 4))).1 : ℝ) / (ONE : ℝ) := by
          rw [one_lt_div hO]; exact_mod_cast hchk
        linarith only [hmin_in.1, hR]
      have hdv2_pos : 0 < ‖dv‖ ^ 2 :=
        lt_of_lt_of_le (div_pos (by exact_mod_cast hc2_pos) hO) hc2_in.1
      have hcs : ‖r0‖ ^ 2 - (2 * dot2 r0 dv) ^ 2 / (4 * ‖dv‖ ^ 2) ≤ ‖r0 + u • dv‖ ^ 2 := by
        rw [norm_add_sq_dot2, dot2_smul_right, norm_smul, Real.norm_eq_abs]; rw [mul_pow |u| ‖dv‖ 2, sq_abs]
        have hsq : 0 ≤ (u * ‖dv‖ ^ 2 + dot2 r0 dv) ^ 2 / ‖dv‖ ^ 2 := div_nonneg (sq_nonneg _) hdv2_pos.le
        have hid : ‖r0‖ ^ 2 + 2 * (u * dot2 r0 dv) + u ^ 2 * ‖dv‖ ^ 2 -
            (‖r0‖ ^ 2 - (2 * dot2 r0 dv) ^ 2 / (4 * ‖dv‖ ^ 2)) =
            (u * ‖dv‖ ^ 2 + dot2 r0 dv) ^ 2 / ‖dv‖ ^ 2 := by
          have hdv_ne : ‖dv‖ ≠ 0 := fun h => by rw [h] at hdv2_pos; norm_num at hdv2_pos
          field_simp [hdv_ne]; ring
        linarith only [hsq, hid]
      rw [hsp0]; linarith only [hmin_gt, hcs]

lemma inVec2_X_jac_mvf {s t : ℝ} {sp tp : Iv}
    (hs : inIv s sp) (ht : inIv t tp) (hok : (X_jac_mvf_iv sp tp).2 = true) :
    cross2 (X_real s t - L_real s) (X_real s t - N_real t) < 0 ∧
    inVec2 (X_real s t) (X_jac_mvf_iv sp tp).1.1 ∧
    inVec2 (dXs_real s t) (X_jac_mvf_iv sp tp).1.2.1 ∧
    inVec2 (dXt_real s t) (X_jac_mvf_iv sp tp).1.2.2 := by
  have hO := one_pos_R
  unfold X_jac_mvf_iv at hok ⊢; dsimp only at hok ⊢
  set j0 := X_jac_iv sp tp
  have hj0_ok : j0.2 = true := by
    by_contra hf; have hbf := Bool.eq_false_iff.mpr hf; simp [j0, hbf] at hok
  simp only [j0, hj0_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  set sm := divFloorNat (sp.1 + sp.2) 2
  set tm := divFloorNat (tp.1 + tp.2) 2
  set ds : Iv := (sp.1 - sm, sp.2 - sm)
  set dt : Iv := (tp.1 - tm, tp.2 - tm)
  set pm := X_iv (sm, sm) (tm, tm)
  have hpm_ok : pm.2 = true := by
    by_contra hf; have hbf := Bool.eq_false_iff.mpr hf; simp [sm, tm, pm, hbf] at hok
  simp only [sm, tm, ds, dt, pm, hpm_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  have hsp_le : sp.1 ≤ sp.2 := inIv_le hs
  have htp_le : tp.1 ≤ tp.2 := inIv_le ht
  have hsm_in : sp.1 ≤ sm ∧ sm ≤ sp.2 := by
    have h1 : sm * 2 ≤ sp.1 + sp.2 := divFloorNat_mul_le (sp.1 + sp.2) (by decide : 0 < 2)
    have h2 : sp.1 + sp.2 < (sm + 1) * 2 := lt_divFloorNat_add_one_mul (sp.1 + sp.2) (by decide : 0 < 2)
    omega
  have htm_in : tp.1 ≤ tm ∧ tm ≤ tp.2 := by
    have h1 : tm * 2 ≤ tp.1 + tp.2 := divFloorNat_mul_le (tp.1 + tp.2) (by decide : 0 < 2)
    have h2 : tp.1 + tp.2 < (tm + 1) * 2 := lt_divFloorNat_add_one_mul (tp.1 + tp.2) (by decide : 0 < 2)
    omega
  set smR : ℝ := (sm : ℝ) / (ONE : ℝ)
  set tmR : ℝ := (tm : ℝ) / (ONE : ℝ)
  have hsmR_in : inIv smR sp := ⟨by rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast hsm_in.1,
    by rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast hsm_in.2⟩
  have htmR_in : inIv tmR tp := ⟨by rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast htm_in.1,
    by rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast htm_in.2⟩
  have hpm_in : inVec2 (X_real smR tmR) pm.1 :=
    inVec2_X_real ⟨le_refl _, le_refl _⟩ ⟨le_refl _, le_refl _⟩ hpm_ok
  have hds_in : inIv (s - smR) ds := by
    constructor
    · rw [Int.cast_sub, sub_div]; linarith only [hs.1]
    · rw [Int.cast_sub, sub_div]; linarith only [hs.2]
  have hdt_in : inIv (t - tmR) dt := by
    constructor
    · rw [Int.cast_sub, sub_div]; linarith only [ht.1]
    · rw [Int.cast_sub, sub_div]; linarith only [ht.2]
  have hpTight_in : inVec2 (X_real s t)
      (ivAdd pm.1.1 (ivAdd (ivMul j0.1.2.1.1 ds) (ivMul j0.1.2.2.1 dt)),
       ivAdd pm.1.2 (ivAdd (ivMul j0.1.2.1.2 ds) (ivMul j0.1.2.2.2 dt))) := by
    have hmvt_s : ∀ (f : Plane → ℝ) (f' : Plane → ℝ) (ivS : Iv),
        (∀ u, inIv u sp → HasDerivAt (fun w => f (X_real w tmR)) (f' (dXs_real u tmR)) u) →
        (∀ u, inIv u sp → inIv (f' (dXs_real u tmR)) ivS) →
        inIv (f (X_real s tmR) - f (X_real smR tmR)) (ivMul ivS ds) := by
      intro f f' ivS hderiv hbd
      by_cases heq : s = smR
      · subst heq; rw [sub_self]
        have h0 : inIv (0 : ℝ) ds := ⟨by rw [Int.cast_sub, sub_div]; linarith only [hsmR_in.1],
          by rw [Int.cast_sub, sub_div]; linarith only [hsmR_in.2]⟩
        simpa using inIv_mul (hbd smR hsmR_in) h0
      · have hseg : ∀ c, c ∈ Icc (min smR s) (max smR s) → inIv c sp := fun c hc =>
          ⟨le_trans (le_min hsmR_in.1 hs.1) hc.1, le_trans hc.2 (max_le hsmR_in.2 hs.2)⟩
        have hlt : min smR s < max smR s := by
          rcases lt_or_gt_of_ne heq with h | h
          · rw [min_eq_right h.le, max_eq_left h.le]; exact h
          · rw [min_eq_left h.le, max_eq_right h.le]; exact h
        obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (fun w => f (X_real w tmR))
          (fun w => f' (dXs_real w tmR)) hlt
          (fun w hw => (hderiv w (hseg w hw)).continuousAt.continuousWithinAt)
          (fun w hw => hderiv w (hseg w (Ioo_subset_Icc_self hw)))
        have hc_in : inIv c sp := hseg c (Ioo_subset_Icc_self hc)
        have hdiff : f (X_real s tmR) - f (X_real smR tmR) = f' (dXs_real c tmR) * (s - smR) := by
          rcases lt_or_gt_of_ne heq with h | h
          · simp only [min_eq_right h.le, max_eq_left h.le] at hce
            have hne : smR - s ≠ 0 := by linarith only [h]
            have := (eq_div_iff hne).mp hce; linarith only [this]
          · simp only [min_eq_left h.le, max_eq_right h.le] at hce
            have hne : s - smR ≠ 0 := by linarith only [h]
            exact ((eq_div_iff hne).mp hce).symm
        rw [hdiff]; exact inIv_mul (hbd c hc_in) hds_in
    have hmvt_t : ∀ (f : Plane → ℝ) (f' : Plane → ℝ) (ivT : Iv),
        (∀ v, inIv v tp → HasDerivAt (fun w => f (X_real s w)) (f' (dXt_real s v)) v) →
        (∀ v, inIv v tp → inIv (f' (dXt_real s v)) ivT) →
        inIv (f (X_real s t) - f (X_real s tmR)) (ivMul ivT dt) := by
      intro f f' ivT hderiv hbd
      by_cases heq : t = tmR
      · subst heq; rw [sub_self]
        have h0 : inIv (0 : ℝ) dt := ⟨by rw [Int.cast_sub, sub_div]; linarith only [htmR_in.1],
          by rw [Int.cast_sub, sub_div]; linarith only [htmR_in.2]⟩
        simpa using inIv_mul (hbd tmR htmR_in) h0
      · have hseg : ∀ c, c ∈ Icc (min tmR t) (max tmR t) → inIv c tp := fun c hc =>
          ⟨le_trans (le_min htmR_in.1 ht.1) hc.1, le_trans hc.2 (max_le htmR_in.2 ht.2)⟩
        have hlt : min tmR t < max tmR t := by
          rcases lt_or_gt_of_ne heq with h | h
          · rw [min_eq_right h.le, max_eq_left h.le]; exact h
          · rw [min_eq_left h.le, max_eq_right h.le]; exact h
        obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (fun w => f (X_real s w))
          (fun w => f' (dXt_real s w)) hlt
          (fun w hw => (hderiv w (hseg w hw)).continuousAt.continuousWithinAt)
          (fun w hw => hderiv w (hseg w (Ioo_subset_Icc_self hw)))
        have hc_in : inIv c tp := hseg c (Ioo_subset_Icc_self hc)
        have hdiff : f (X_real s t) - f (X_real s tmR) = f' (dXt_real s c) * (t - tmR) := by
          rcases lt_or_gt_of_ne heq with h | h
          · simp only [min_eq_right h.le, max_eq_left h.le] at hce
            have hne : tmR - t ≠ 0 := by linarith only [h]
            have := (eq_div_iff hne).mp hce; linarith only [this]
          · simp only [min_eq_left h.le, max_eq_right h.le] at hce
            have hne : t - tmR ≠ 0 := by linarith only [h]
            exact ((eq_div_iff hne).mp hce).symm
        rw [hdiff]; exact inIv_mul (hbd c hc_in) hdt_in
    constructor
    · have h1 := hmvt_s Complex.re Complex.re j0.1.2.1.1
        (fun u hu => let hnd := X_jac_iv_nondeg hu htmR_in hj0_ok; (hasDerivAt_X_real_s hnd.1 hnd.2.1 (ne_of_lt hnd.2.2)).1)
        (fun u hu => (inVec2_X_jac hu htmR_in hj0_ok).2.2.1.1)
      have h2 := hmvt_t Complex.re Complex.re j0.1.2.2.1
        (fun v hv => let hnd := X_jac_iv_nondeg hs hv hj0_ok; (hasDerivAt_X_real_t hnd.1 hnd.2.1 (ne_of_lt hnd.2.2)).1)
        (fun v hv => (inVec2_X_jac hs hv hj0_ok).2.2.2.1)
      have heq : (X_real s t).re = (X_real smR tmR).re + (((X_real s tmR).re - (X_real smR tmR).re) + ((X_real s t).re - (X_real s tmR).re)) := by ring
      rw [heq]; exact inIv_add hpm_in.1 (inIv_add h1 h2)
    · have h1 := hmvt_s Complex.im Complex.im j0.1.2.1.2
        (fun u hu => let hnd := X_jac_iv_nondeg hu htmR_in hj0_ok; (hasDerivAt_X_real_s hnd.1 hnd.2.1 (ne_of_lt hnd.2.2)).2)
        (fun u hu => (inVec2_X_jac hu htmR_in hj0_ok).2.2.1.2)
      have h2 := hmvt_t Complex.im Complex.im j0.1.2.2.2
        (fun v hv => let hnd := X_jac_iv_nondeg hs hv hj0_ok; (hasDerivAt_X_real_t hnd.1 hnd.2.1 (ne_of_lt hnd.2.2)).2)
        (fun v hv => (inVec2_X_jac hs hv hj0_ok).2.2.2.2)
      have heq : (X_real s t).im = (X_real smR tmR).im + (((X_real s tmR).im - (X_real smR tmR).im) + ((X_real s t).im - (X_real s tmR).im)) := by ring
      rw [heq]; exact inIv_add hpm_in.2 (inIv_add h1 h2)
  have hj1 := inVec2_X_jac_with_p hs ht hpTight_in hok
  exact ⟨hj1.1, hpTight_in, hj1.2.1, hj1.2.2⟩

noncomputable def p_lam (lam : ℝ) : Plane := X00_R + lam • vXT_R

def s5_pSegBox : Vec2Iv := v2Hull X00Iv TahIv
private theorem s5_pL_uDC_pos : (v2Dot (v2Sub s5_pSegBox (L_iv (-thIv.2, thIv.2)).1) uDCIv).1 > 0 := by decide +kernel
private theorem s5_pN_uME_pos : (v2Dot (v2Sub s5_pSegBox (N_iv (-tauIv.2, tauIv.2))) uMEIv).1 > 0 := by decide +kernel
private theorem s5_p_cr_neg :
    (v2Cross (v2Sub s5_pSegBox (L_iv (-thIv.2, thIv.2)).1) (v2Sub s5_pSegBox (N_iv (-tauIv.2, tauIv.2)))).2 < 0 := by decide +kernel
private theorem s5_p_L_lo : segDist2MaxLtOne X00Iv TahIv GIv = true := by decide +kernel
private theorem s5_p_N_lo : (v2Dist2 s5_pSegBox (N_iv (ivNeg tauIv))).1 > ONE := by decide +kernel
private theorem s5_p_N_hi : (v2Dist2 s5_pSegBox (N_iv tauIv)).2 < ONE := by decide +kernel
private theorem s5_L_all_ok : (L_iv (-thIv.2, thIv.2)).2 = true := by decide +kernel
private theorem s5_d2_NL_pos : (v2Dist2 (N_iv (-tauIv.2, tauIv.2)) (L_iv (-thIv.2, thIv.2)).1).1 > 0 := by decide +kernel
private theorem s5_d2_NL_lt4 : (v2Dist2 (N_iv (-tauIv.2, tauIv.2)) (L_iv (-thIv.2, thIv.2)).1).2 < 4 * ONE := by decide +kernel

private lemma inVec2_v2Hull_seg {p a b : Plane} {ia ib : Vec2Iv} {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (ha : inVec2 a ia) (hb : inVec2 b ib)
    (hp : p = (1 - u) • a + u • b) : inVec2 p (v2Hull ia ib) := by
  have hO := one_pos_R
  have h1 := ivUnion_bounds ia.1 ib.1
  have h2 := ivUnion_bounds ia.2 ib.2
  rw [hp]; unfold inVec2 inIv v2Hull; dsimp only
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have ha1 : ((ivUnion ia.1 ib.1).1 : ℝ) / (ONE : ℝ) ≤ (ia.1.1 : ℝ) / (ONE : ℝ) := by
      rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast h1.1
    have hb1 : ((ivUnion ia.1 ib.1).1 : ℝ) / (ONE : ℝ) ≤ (ib.1.1 : ℝ) / (ONE : ℝ) := by
      rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast h1.2.1
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
    nlinarith only [hu.1, hu.2, ha.1.1, hb.1.1, ha1, hb1]
  · have ha2 : (ia.1.2 : ℝ) / (ONE : ℝ) ≤ ((ivUnion ia.1 ib.1).2 : ℝ) / (ONE : ℝ) := by
      rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast h1.2.2.1
    have hb2 : (ib.1.2 : ℝ) / (ONE : ℝ) ≤ ((ivUnion ia.1 ib.1).2 : ℝ) / (ONE : ℝ) := by
      rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast h1.2.2.2
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
    nlinarith only [hu.1, hu.2, ha.1.2, hb.1.2, ha2, hb2]
  · have ha1 : ((ivUnion ia.2 ib.2).1 : ℝ) / (ONE : ℝ) ≤ (ia.2.1 : ℝ) / (ONE : ℝ) := by
      rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast h2.1
    have hb1 : ((ivUnion ia.2 ib.2).1 : ℝ) / (ONE : ℝ) ≤ (ib.2.1 : ℝ) / (ONE : ℝ) := by
      rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast h2.2.1
    simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
    nlinarith only [hu.1, hu.2, ha.2.1, hb.2.1, ha1, hb1]
  · have ha2 : (ia.2.2 : ℝ) / (ONE : ℝ) ≤ ((ivUnion ia.2 ib.2).2 : ℝ) / (ONE : ℝ) := by
      rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast h2.2.2.1
    have hb2 : (ib.2.2 : ℝ) / (ONE : ℝ) ≤ ((ivUnion ia.2 ib.2).2 : ℝ) / (ONE : ℝ) := by
      rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast h2.2.2.2
    simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
    nlinarith only [hu.1, hu.2, ha.2.2, hb.2.2, ha2, hb2]

lemma inVec2_p_lam {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) : inVec2 (p_lam lam) s5_pSegBox :=
  inVec2_v2Hull_seg hlam inVec2_X00 inVec2_Tah (by unfold p_lam vXT_R; module)

lemma norm_p_lam_L_strictMono {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (fun s => ‖p_lam lam - L_real s‖ ^ 2) (Icc (-th_R) th_R) := by
  have hO := one_pos_R
  have hp := inVec2_p_lam hlam
  refine strictMonoOn_of_hasDerivAt_pos (f' := fun s => -2 * dot2 (p_lam lam - L_real s) (dL_real s)) ?_ ?_
  · intro s _
    have hL := hasDerivAt_L_real s
    have hsum := (HasDerivAt.pow ((hasDerivAt_const s (p_lam lam).re).sub hL.1) 2).add
                 (HasDerivAt.pow ((hasDerivAt_const s (p_lam lam).im).sub hL.2) 2)
    convert hsum using 1
    · funext x; rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      simp only [Pi.add_apply, Pi.pow_apply, Pi.sub_apply]; ring
    · unfold dot2 dL_real; simp only [Complex.sub_re, Complex.sub_im]; norm_num; ring
  · intro s hs
    have hsI := Ioo_subset_Icc_self hs
    have hs_in : inIv s (-thIv.2, thIv.2) :=
      ⟨by linarith only [hsI.1, inIv_th.2, (show ((-thIv.2 : Int) : ℝ) / (ONE : ℝ) = -((thIv.2 : ℝ) / (ONE : ℝ)) by push_cast; ring)],
       le_trans hsI.2 inIv_th.2⟩
    have hL_in := inVec2_L_real hs_in s5_L_all_ok
    have hpos : 0 < dot2 (p_lam lam - L_real s) uDC_R :=
      lt_of_lt_of_le (div_pos (by exact_mod_cast s5_pL_uDC_pos) hO) (inIv_v2Dot (inVec2_sub hp hL_in) inVec2_uDC).1
    have hsin : Real.sin (-(Real.pi / 6) - s) < 0 :=
      (stage2_global_props hsI ⟨by linarith only [tau_R_pos], tau_R_pos.le⟩).2.1
    rw [dL_real_eq_smul_uDC, dot2_smul_right]
    have hfac : (2 / Real.sqrt 3) * Real.sin (-(Real.pi / 6) - s) < 0 :=
      mul_neg_of_pos_of_neg (div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))) hsin
    nlinarith only [hpos, hfac]

lemma norm_p_lam_N_strictAnti {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) :
    StrictAntiOn (fun t => ‖p_lam lam - N_real t‖ ^ 2) (Icc (-tau_R) tau_R) := by
  have hO := one_pos_R
  have hp := inVec2_p_lam hlam
  refine strictAntiOn_of_hasDerivAt_neg (f' := fun t => -2 * dot2 (p_lam lam - N_real t) uME_R) ?_ ?_
  · intro t _
    have hN_re : HasDerivAt (fun x => (N_real x).re) uME_R.re t := by
      have h1 := (hasDerivAt_const t Mmid_R.re).add ((hasDerivAt_id t).mul_const uME_R.re)
      convert h1 using 1
      · funext x; unfold N_real; simp [Complex.add_re]
      · ring
    have hN_im : HasDerivAt (fun x => (N_real x).im) uME_R.im t := by
      have h1 := (hasDerivAt_const t Mmid_R.im).add ((hasDerivAt_id t).mul_const uME_R.im)
      convert h1 using 1
      · funext x; unfold N_real; simp [Complex.add_im]
      · ring
    have hsum := (HasDerivAt.pow ((hasDerivAt_const t (p_lam lam).re).sub hN_re) 2).add
                 (HasDerivAt.pow ((hasDerivAt_const t (p_lam lam).im).sub hN_im) 2)
    convert hsum using 1
    · funext x; rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      simp only [Pi.add_apply, Pi.pow_apply, Pi.sub_apply]; ring
    · unfold dot2; simp only [Complex.sub_re, Complex.sub_im]; norm_num; ring
  · intro t ht
    have htI := Ioo_subset_Icc_self ht
    have ht_in : inIv t (-tauIv.2, tauIv.2) :=
      ⟨by linarith only [htI.1, inIv_tau.2, (show ((-tauIv.2 : Int) : ℝ) / (ONE : ℝ) = -((tauIv.2 : ℝ) / (ONE : ℝ)) by push_cast; ring)],
       le_trans htI.2 inIv_tau.2⟩
    have hpos : 0 < dot2 (p_lam lam - N_real t) uME_R :=
      lt_of_lt_of_le (div_pos (by exact_mod_cast s5_pN_uME_pos) hO) (inIv_v2Dot (inVec2_sub hp (inVec2_N_real ht_in)) inVec2_uME).1
    linarith only [hpos]

lemma exists_unique_st_p_lam {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) :
    ∃! p : ℝ × ℝ, p.1 ∈ Icc (-th_R) th_R ∧ p.2 ∈ Icc (-tau_R) tau_R ∧
      ‖p_lam lam - L_real p.1‖ = 1 ∧ ‖p_lam lam - N_real p.2‖ = 1 := by
  have hO := one_pos_R
  have hp := inVec2_p_lam hlam
  have hL_cont : Continuous (fun s => ‖p_lam lam - L_real s‖ ^ 2) := by
    have hLc : Continuous L_real := by
      have heq : L_real = fun s : ℝ => ((-(1 / 2 : ℝ) + Real.cos (-(Real.pi / 6) - s) : ℝ) : ℂ) +
          (((-(1 / 2 : ℝ) + Real.cos (-(Real.pi / 6) - s) - 1) / Real.sqrt 3 : ℝ) : ℂ) * Complex.I := by
        funext s; apply Complex.ext <;> (simp only [L_real, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring)
      rw [heq]; fun_prop
    exact ((continuous_const.sub hLc).norm).pow 2
  have hN_cont : Continuous (fun t => ‖p_lam lam - N_real t‖ ^ 2) := by
    have hNc : Continuous N_real := by unfold N_real; exact continuous_const.add (continuous_id.smul continuous_const)
    exact ((continuous_const.sub hNc).norm).pow 2
  have hL_lo : ‖p_lam lam - L_real (-th_R)‖ ^ 2 ≤ 1 := by
    rw [L_real_neg_th_eq_G]
    have heq : p_lam lam = (1 - lam) • X00_R + lam • Tah_R := by unfold p_lam vXT_R; module
    rw [heq]; exact (segDist2MaxLtOne_sound inVec2_X00 inVec2_Tah inVec2_G s5_p_L_lo hlam).le
  have hL_hi : 1 ≤ ‖p_lam lam - L_real th_R‖ ^ 2 := by
    have hsp : p_lam lam - L_real th_R = (Tah_R - Lth_R) + (1 - lam) • (X00_R - Tah_R) := by
      unfold p_lam Lth_R vXT_R; module
    rw [hsp, norm_add_sq_dot2, dot2_smul_right, Tah_dist_and_perp.1, Tah_dist_and_perp.2]
    nlinarith only [sq_nonneg ‖(1 - lam) • (X00_R - Tah_R)‖]
  have hN_lo : 1 ≤ ‖p_lam lam - N_real (-tau_R)‖ ^ 2 := by
    have hR : (1 : ℝ) < ((v2Dist2 s5_pSegBox (N_iv (ivNeg tauIv))).1 : ℝ) / (ONE : ℝ) := by
      rw [one_lt_div hO]; exact_mod_cast s5_p_N_lo
    linarith only [hR, (inIv_v2Dist2 hp (inVec2_N_real (inIv_neg inIv_tau))).1]
  have hN_hi : ‖p_lam lam - N_real tau_R‖ ^ 2 ≤ 1 := by
    have hR : ((v2Dist2 s5_pSegBox (N_iv tauIv)).2 : ℝ) / (ONE : ℝ) < 1 := by
      rw [div_lt_one hO]; exact_mod_cast s5_p_N_hi
    linarith only [hR, (inIv_v2Dist2 hp (inVec2_N_real inIv_tau)).2]
  obtain ⟨s, hs, hs2⟩ := intermediate_value_Icc (by linarith only [th_R_pos]) hL_cont.continuousOn ⟨hL_lo, hL_hi⟩
  obtain ⟨t, ht, ht2⟩ := intermediate_value_Icc' (by linarith only [tau_R_pos]) hN_cont.continuousOn ⟨hN_hi, hN_lo⟩
  have hs1 : ‖p_lam lam - L_real s‖ = 1 := by nlinarith only [hs2, norm_nonneg (p_lam lam - L_real s)]
  have ht1 : ‖p_lam lam - N_real t‖ = 1 := by nlinarith only [ht2, norm_nonneg (p_lam lam - N_real t)]
  refine ⟨(s, t), ⟨hs, ht, hs1, ht1⟩, ?_⟩
  rintro ⟨s', t'⟩ ⟨hs', ht', hs'1, ht'1⟩
  have hs_eq : s' = s := by
    rcases lt_trichotomy s' s with hlt | heq | hgt
    · exact False.elim (ne_of_lt (norm_p_lam_L_strictMono hlam hs' hs hlt) (by dsimp only; rw [hs'1, hs1]))
    · exact heq
    · exact False.elim (ne_of_gt (norm_p_lam_L_strictMono hlam hs hs' hgt) (by dsimp only; rw [hs'1, hs1]))
  have ht_eq : t' = t := by
    rcases lt_trichotomy t' t with hlt | heq | hgt
    · exact False.elim (ne_of_gt (norm_p_lam_N_strictAnti hlam ht' ht hlt) (by dsimp only; rw [ht'1, ht1]))
    · exact heq
    · exact False.elim (ne_of_lt (norm_p_lam_N_strictAnti hlam ht ht' hgt) (by dsimp only; rw [ht'1, ht1]))
  exact Prod.ext hs_eq ht_eq

noncomputable def s_of_lam (lam : ℝ) : ℝ :=
  if h : lam ∈ Icc (0 : ℝ) 1 then (exists_unique_st_p_lam h).exists.choose.1 else 0

noncomputable def t_of_lam (lam : ℝ) : ℝ :=
  if h : lam ∈ Icc (0 : ℝ) 1 then (exists_unique_st_p_lam h).exists.choose.2 else 0

noncomputable def q_L (lam : ℝ) : Plane := X_real (-s_of_lam lam) (-t_of_lam lam)

lemma st_of_lam_spec {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) :
    s_of_lam lam ∈ Icc (-th_R) th_R ∧ t_of_lam lam ∈ Icc (-tau_R) tau_R ∧
    ‖p_lam lam - L_real (s_of_lam lam)‖ = 1 ∧ ‖p_lam lam - N_real (t_of_lam lam)‖ = 1 := by
  have h := (exists_unique_st_p_lam hlam).exists.choose_spec
  simpa [s_of_lam, t_of_lam, hlam] using h

lemma st_of_lam_unique {lam s t : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (-th_R) th_R) (ht : t ∈ Icc (-tau_R) tau_R)
    (hL : ‖p_lam lam - L_real s‖ = 1) (hN : ‖p_lam lam - N_real t‖ = 1) :
    s = s_of_lam lam ∧ t = t_of_lam lam := by
  have hspec := st_of_lam_spec hlam
  have h1 : (s, t) = (s_of_lam lam, t_of_lam lam) :=
    (exists_unique_st_p_lam hlam).unique (y₁ := (s, t)) (y₂ := (s_of_lam lam, t_of_lam lam))
      ⟨hs, ht, hL, hN⟩ hspec
  exact Prod.mk.inj h1

lemma p_lam_eq_X {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) :
    p_lam lam = X_real (s_of_lam lam) (t_of_lam lam) := by
  have hO := one_pos_R
  have hsp := st_of_lam_spec hlam
  have hp := inVec2_p_lam hlam
  have hs_in : inIv (s_of_lam lam) (-thIv.2, thIv.2) :=
    ⟨by linarith only [hsp.1.1, inIv_th.2, (show ((-thIv.2 : Int) : ℝ) / (ONE : ℝ) = -((thIv.2 : ℝ) / (ONE : ℝ)) by push_cast; ring)],
     le_trans hsp.1.2 inIv_th.2⟩
  have ht_in : inIv (t_of_lam lam) (-tauIv.2, tauIv.2) :=
    ⟨by linarith only [hsp.2.1.1, inIv_tau.2, (show ((-tauIv.2 : Int) : ℝ) / (ONE : ℝ) = -((tauIv.2 : ℝ) / (ONE : ℝ)) by push_cast; ring)],
     le_trans hsp.2.1.2 inIv_tau.2⟩
  have hL_in := inVec2_L_real hs_in s5_L_all_ok
  have hN_in := inVec2_N_real ht_in
  have hd2_p : 0 < ‖N_real (t_of_lam lam) - L_real (s_of_lam lam)‖ ^ 2 :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast s5_d2_NL_pos) hO) (inIv_v2Dist2 hN_in hL_in).1
  have hd2_4 : ‖N_real (t_of_lam lam) - L_real (s_of_lam lam)‖ ^ 2 ≤ 4 := by
    have hR : ((v2Dist2 (N_iv (-tauIv.2, tauIv.2)) (L_iv (-thIv.2, thIv.2)).1).2 : ℝ) / (ONE : ℝ) <
        ((4 * ONE : Int) : ℝ) / (ONE : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hO]; exact_mod_cast s5_d2_NL_lt4
    have h4 : ((4 * ONE : Int) : ℝ) / (ONE : ℝ) = 4 := by push_cast; field_simp [hO.ne']
    linarith only [(inIv_v2Dist2 hN_in hL_in).2, hR, h4]
  have hcr_neg : cross2 (N_real (t_of_lam lam) - L_real (s_of_lam lam))
      (p_lam lam - (L_real (s_of_lam lam) + N_real (t_of_lam lam)) / 2) ≤ 0 := by
    have hcr_eq : cross2 (N_real (t_of_lam lam) - L_real (s_of_lam lam))
        (p_lam lam - (L_real (s_of_lam lam) + N_real (t_of_lam lam)) / 2) =
        cross2 (p_lam lam - L_real (s_of_lam lam)) (p_lam lam - N_real (t_of_lam lam)) := by
      unfold cross2; simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im]; ring
    rw [hcr_eq]
    have hR : ((v2Cross (v2Sub s5_pSegBox (L_iv (-thIv.2, thIv.2)).1) (v2Sub s5_pSegBox (N_iv (-tauIv.2, tauIv.2)))).2 : ℝ) / (ONE : ℝ) < 0 :=
      div_neg_of_neg_of_pos (by exact_mod_cast s5_p_cr_neg) hO
    linarith only [(inIv_v2Cross (inVec2_sub hp hL_in) (inVec2_sub hp hN_in)).2, hR]
  exact eq_circleCircleReal_true hd2_p hd2_4 hsp.2.2.1 hsp.2.2.2 hcr_neg

lemma st_of_lam_zero : s_of_lam 0 = 0 ∧ t_of_lam 0 = 0 := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have hp0 : p_lam 0 = X00_R := by unfold p_lam; simp
  have hX00_d := stage2_global_props ⟨by linarith only [th_R_pos], th_R_pos.le⟩ ⟨by linarith only [tau_R_pos], tau_R_pos.le⟩
  have hcc := circleCircleReal_dist (c1 := L_real 0) (c2 := N_real 0) (flip := true) hX00_d.1.1 hX00_d.1.2.le
  have hu := st_of_lam_unique h01 ⟨by linarith only [th_R_pos], th_R_pos.le⟩ ⟨by linarith only [tau_R_pos], tau_R_pos.le⟩
    (by rw [hp0]; exact hcc.1) (by rw [hp0]; exact hcc.2)
  exact ⟨hu.1.symm, hu.2.symm⟩

noncomputable def tTah_R : ℝ := t_of_lam 1
noncomputable def PhiTah_R : Plane := q_L 1

lemma s_of_lam_one : s_of_lam 1 = th_R := by
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl _⟩
  have hp1 : p_lam 1 = Tah_R := by unfold p_lam vXT_R; simp
  have hsp := st_of_lam_spec h11
  have hu := st_of_lam_unique h11 ⟨by linarith only [th_R_pos], le_refl _⟩ hsp.2.1
    (by rw [hp1]; exact Tah_dist_and_perp.1) hsp.2.2.2
  exact hu.1.symm

lemma Tah_eq_X_th_tTah : Tah_R = X_real th_R tTah_R := by
  have h := p_lam_eq_X ⟨zero_le_one, le_refl _⟩
  rw [s_of_lam_one] at h; unfold p_lam vXT_R at h; simpa [tTah_R] using h

lemma inIv_tTah : inIv tTah_R tTahIv := by
  have hO := one_pos_R
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl _⟩
  have hsp := st_of_lam_spec h11
  have hp1 : p_lam 1 = Tah_R := by unfold p_lam vXT_R; simp
  have hok : (v2Dist2 TahIv (N_iv (tTahIv.1, tTahIv.1))).1 > ONE ∧
      (v2Dist2 TahIv (N_iv (tTahIv.2, tTahIv.2))).2 < ONE ∧
      -tauIv.1 < tTahIv.1 ∧ tTahIv.2 < tauIv.1 := by
    have h1 : (v2Dist2 TahIv (N_iv (tTahIv.1, tTahIv.1))).1 > ONE := by decide +kernel
    have h2 : (v2Dist2 TahIv (N_iv (tTahIv.2, tTahIv.2))).2 < ONE := by decide +kernel
    have h3 : -tauIv.1 < tTahIv.1 := by decide +kernel
    have h4 : tTahIv.2 < tauIv.1 := by decide +kernel
    exact ⟨h1, h2, h3, h4⟩
  set t1 : ℝ := (tTahIv.1 : ℝ) / (ONE : ℝ)
  set t2 : ℝ := (tTahIv.2 : ℝ) / (ONE : ℝ)
  have ht1_in : t1 ∈ Icc (-tau_R) tau_R := by
    have hR1 : -((tauIv.1 : ℝ) / (ONE : ℝ)) < t1 := by
      have : ((-tauIv.1 : Int) : ℝ) / (ONE : ℝ) < t1 := by rw [div_lt_div_iff_of_pos_right hO]; exact_mod_cast hok.2.2.1
      push_cast at this; rw [neg_div] at this; linarith only [this]
    have hR2 : t1 < (tauIv.1 : ℝ) / (ONE : ℝ) := by
      have : tTahIv.1 < tauIv.1 := by decide +kernel
      rw [div_lt_div_iff_of_pos_right hO]; exact_mod_cast this
    exact ⟨by linarith only [hR1, inIv_tau.1], by linarith only [hR2, inIv_tau.1]⟩
  have ht2_in : t2 ∈ Icc (-tau_R) tau_R := by
    have hR1 : -((tauIv.1 : ℝ) / (ONE : ℝ)) < t2 := by
      have : -tauIv.1 < tTahIv.2 := by decide +kernel
      have h' : ((-tauIv.1 : Int) : ℝ) / (ONE : ℝ) < t2 := by rw [div_lt_div_iff_of_pos_right hO]; exact_mod_cast this
      push_cast at h'; rw [neg_div] at h'; linarith only [h']
    have hR2 : t2 < (tauIv.1 : ℝ) / (ONE : ℝ) := by rw [div_lt_div_iff_of_pos_right hO]; exact_mod_cast hok.2.2.2
    exact ⟨by linarith only [hR1, inIv_tau.1], by linarith only [hR2, inIv_tau.1]⟩
  have hd1 : 1 < ‖p_lam 1 - N_real t1‖ ^ 2 := by
    rw [hp1]
    have hR : (1 : ℝ) < ((v2Dist2 TahIv (N_iv (tTahIv.1, tTahIv.1))).1 : ℝ) / (ONE : ℝ) := by
      rw [one_lt_div hO]; exact_mod_cast hok.1
    have hN1 : inVec2 (N_real t1) (N_iv (tTahIv.1, tTahIv.1)) := inVec2_N_real ⟨le_refl _, le_refl _⟩
    linarith only [hR, (inIv_v2Dist2 inVec2_Tah hN1).1]
  have hd2 : ‖p_lam 1 - N_real t2‖ ^ 2 < 1 := by
    rw [hp1]
    have hR : ((v2Dist2 TahIv (N_iv (tTahIv.2, tTahIv.2))).2 : ℝ) / (ONE : ℝ) < 1 := by
      rw [div_lt_one hO]; exact_mod_cast hok.2.1
    have hN2 : inVec2 (N_real t2) (N_iv (tTahIv.2, tTahIv.2)) := inVec2_N_real ⟨le_refl _, le_refl _⟩
    linarith only [hR, (inIv_v2Dist2 inVec2_Tah hN2).2]
  have heq1 : ‖p_lam 1 - N_real tTah_R‖ ^ 2 = 1 := by rw [tTah_R, hsp.2.2.2]; norm_num
  have hanti := norm_p_lam_N_strictAnti h11
  have htTah_mem : tTah_R ∈ Icc (-tau_R) tau_R := hsp.2.1
  constructor
  · by_contra hlt; push Not at hlt
    have := hanti htTah_mem ht1_in hlt; linarith only [this, hd1, heq1]
  · by_contra hgt; push Not at hgt
    have := hanti ht2_in htTah_mem hgt; linarith only [this, hd2, heq1]

lemma inVec2_PhiTah : inVec2 PhiTah_R PhiTahIv := by
  have hok : (X_iv (ivNeg thIv) (ivNeg tTahIv)).2 = true := by decide +kernel
  unfold PhiTah_R q_L; rw [s_of_lam_one]
  exact inVec2_X_real (inIv_neg inIv_th) (inIv_neg inIv_tTah) hok


private theorem s5_L_ext_ok : (L_iv (-(ONE / 16), ONE / 16)).2 = true := by decide +kernel
private theorem s5_pL_ext_pos : (v2Dot (v2Sub s5_pSegBox (L_iv (-(ONE / 16), ONE / 16)).1) uDCIv).1 > 0 := by decide +kernel
private theorem s5_pN_ext_pos : (v2Dot (v2Sub s5_pSegBox (N_iv (-(ONE / 4), ONE / 4))) uMEIv).1 > 0 := by decide +kernel

def panelInDomain (ps : GammaLPanelSpec) : Bool :=
  let sA := ps.2.2.1; let tA := ps.2.2.2.1
  let sB := ps.2.2.2.2.1; let tB := ps.2.2.2.2.2.1
  let sBox := ps.2.2.2.2.2.2.1; let tBox := ps.2.2.2.2.2.2.2
  let sMax := ONE / 16; let tMax := ONE / 4
  decide (0 < ps.1.2 && 0 < ps.2.1.2 &&
          0 ≤ ps.1.1 && ps.1.1 ≤ Int.ofNat ps.1.2 &&
          0 ≤ ps.2.1.1 && ps.2.1.1 ≤ Int.ofNat ps.2.1.2 &&
          ps.1.1 * Int.ofNat ps.2.1.2 < ps.2.1.1 * Int.ofNat ps.1.2 &&
          -sMax ≤ sA.1 && sA.1 ≤ sA.2 && sA.2 ≤ sMax &&
          -sMax ≤ sB.1 && sB.1 ≤ sB.2 && sB.2 ≤ sMax &&
          -sMax ≤ sBox.1 && sBox.1 ≤ sBox.2 && sBox.2 ≤ sMax &&
          -tMax ≤ tA.1 && tA.1 ≤ tA.2 && tA.2 ≤ tMax &&
          -tMax ≤ tB.1 && tB.1 ≤ tB.2 && tB.2 ≤ tMax &&
          -tMax ≤ tBox.1 && tBox.1 ≤ tBox.2 && tBox.2 ≤ tMax)

private theorem s5_th_lt_16 : thIv.2 < ONE / 16 := by decide +kernel
private theorem s5_tau_lt_4 : tauIv.2 < ONE / 4 := by decide +kernel
private theorem s5_sin_ext_neg : (ivCosSin (ivSub (ivNeg (ivDivNat PI_IV 6)) (-(ONE / 16), ONE / 16))).2 = true ∧
    (ivCosSin (ivSub (ivNeg (ivDivNat PI_IV 6)) (-(ONE / 16), ONE / 16))).1.2.2 < 0 := by decide +kernel

private lemma ONE_div16_R : ((ONE / 16 : Int) : ℝ) / (ONE : ℝ) = 1 / 16 := by unfold ONE; norm_num
private lemma ONE_div4_R : ((ONE / 4 : Int) : ℝ) / (ONE : ℝ) = 1 / 4 := by unfold ONE; norm_num

private lemma norm_p_lam_L_strictMono_ext {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (fun s => ‖p_lam lam - L_real s‖ ^ 2) (Icc (-(1 / 16 : ℝ)) (1 / 16)) := by
  have hO := one_pos_R
  have hp := inVec2_p_lam hlam
  refine strictMonoOn_of_hasDerivAt_pos (f' := fun s => -2 * dot2 (p_lam lam - L_real s) (dL_real s)) ?_ ?_
  · intro s _
    have hL := hasDerivAt_L_real s
    have hsum := (HasDerivAt.pow ((hasDerivAt_const s (p_lam lam).re).sub hL.1) 2).add
                 (HasDerivAt.pow ((hasDerivAt_const s (p_lam lam).im).sub hL.2) 2)
    convert hsum using 1
    · funext x; rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      simp only [Pi.add_apply, Pi.pow_apply, Pi.sub_apply]; ring
    · unfold dot2 dL_real; simp only [Complex.sub_re, Complex.sub_im]; norm_num; ring
  · intro s hs
    have hsI := Ioo_subset_Icc_self hs
    have hs_in : inIv s (-(ONE / 16), ONE / 16) := by
      constructor
      · have h1 : ((-(ONE / 16) : Int) : ℝ) / (ONE : ℝ) = -(1 / 16) := by push_cast; rw [neg_div, ONE_div16_R]
        linarith only [hsI.1, h1]
      · linarith only [hsI.2, ONE_div16_R]
    have hL_in := inVec2_L_real hs_in s5_L_ext_ok
    have hpos : 0 < dot2 (p_lam lam - L_real s) uDC_R :=
      lt_of_lt_of_le (div_pos (by exact_mod_cast s5_pL_ext_pos) hO) (inIv_v2Dot (inVec2_sub hp hL_in) inVec2_uDC).1
    have hphi_in : inIv (-(Real.pi / 6) - s) (ivSub (ivNeg (ivDivNat PI_IV 6)) (-(ONE / 16), ONE / 16)) :=
      inIv_sub (inIv_neg (inIv_divNat pi_in_PI_IV (by decide : 0 < 6))) hs_in
    have hsin : Real.sin (-(Real.pi / 6) - s) < 0 :=
      lt_of_le_of_lt (inIv_cosSin hphi_in s5_sin_ext_neg.1).2.2 (div_neg_of_neg_of_pos (by exact_mod_cast s5_sin_ext_neg.2) hO)
    rw [dL_real_eq_smul_uDC, dot2_smul_right]
    have hfac : (2 / Real.sqrt 3) * Real.sin (-(Real.pi / 6) - s) < 0 :=
      mul_neg_of_pos_of_neg (div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))) hsin
    nlinarith only [hpos, hfac]

private lemma norm_p_lam_N_strictAnti_ext {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) :
    StrictAntiOn (fun t => ‖p_lam lam - N_real t‖ ^ 2) (Icc (-(1 / 4 : ℝ)) (1 / 4)) := by
  have hO := one_pos_R
  have hp := inVec2_p_lam hlam
  refine strictAntiOn_of_hasDerivAt_neg (f' := fun t => -2 * dot2 (p_lam lam - N_real t) uME_R) ?_ ?_
  · intro t _
    have hN_re : HasDerivAt (fun x => (N_real x).re) uME_R.re t := by
      have h1 := (hasDerivAt_const t Mmid_R.re).add ((hasDerivAt_id t).mul_const uME_R.re)
      convert h1 using 1
      · funext x; unfold N_real; simp [Complex.add_re]
      · ring
    have hN_im : HasDerivAt (fun x => (N_real x).im) uME_R.im t := by
      have h1 := (hasDerivAt_const t Mmid_R.im).add ((hasDerivAt_id t).mul_const uME_R.im)
      convert h1 using 1
      · funext x; unfold N_real; simp [Complex.add_im]
      · ring
    have hsum := (HasDerivAt.pow ((hasDerivAt_const t (p_lam lam).re).sub hN_re) 2).add
                 (HasDerivAt.pow ((hasDerivAt_const t (p_lam lam).im).sub hN_im) 2)
    convert hsum using 1
    · funext x; rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      simp only [Pi.add_apply, Pi.pow_apply, Pi.sub_apply]; ring
    · unfold dot2; simp only [Complex.sub_re, Complex.sub_im]; norm_num; ring
  · intro t ht
    have htI := Ioo_subset_Icc_self ht
    have ht_in : inIv t (-(ONE / 4), ONE / 4) := by
      constructor
      · have h1 : ((-(ONE / 4) : Int) : ℝ) / (ONE : ℝ) = -(1 / 4) := by push_cast; rw [neg_div, ONE_div4_R]
        linarith only [htI.1, h1]
      · linarith only [htI.2, ONE_div4_R]
    have hpos : 0 < dot2 (p_lam lam - N_real t) uME_R :=
      lt_of_lt_of_le (div_pos (by exact_mod_cast s5_pN_ext_pos) hO) (inIv_v2Dot (inVec2_sub hp (inVec2_N_real ht_in)) inVec2_uME).1
    linarith only [hpos]

private lemma inIv_s_of_lam_of_bracket {lam : ℝ} {sIv : Iv}
    (hlam : lam ∈ Icc (0 : ℝ) 1)
    (hbd1 : -(ONE / 16) ≤ sIv.1) (hbd_le : sIv.1 ≤ sIv.2) (hbd2 : sIv.2 ≤ ONE / 16)
    (h1 : ‖p_lam lam - L_real ((sIv.1 : ℝ) / (ONE : ℝ))‖ ^ 2 < 1)
    (h2 : 1 < ‖p_lam lam - L_real ((sIv.2 : ℝ) / (ONE : ℝ))‖ ^ 2) :
    inIv (s_of_lam lam) sIv := by
  have hO := one_pos_R
  have hsp := st_of_lam_spec hlam
  have hth16 : th_R < 1 / 16 := by
    have hR : (thIv.2 : ℝ) / (ONE : ℝ) < ((ONE / 16 : Int) : ℝ) / (ONE : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hO]; exact_mod_cast s5_th_lt_16
    linarith only [inIv_th.2, hR, ONE_div16_R]
  have hs_ext : s_of_lam lam ∈ Icc (-(1 / 16 : ℝ)) (1 / 16) :=
    ⟨by linarith only [hsp.1.1, hth16], by linarith only [hsp.1.2, hth16]⟩
  have hmono := norm_p_lam_L_strictMono_ext hlam
  have heq1 : ‖p_lam lam - L_real (s_of_lam lam)‖ ^ 2 = 1 := by rw [hsp.2.2.1]; norm_num
  have hs1_lo : -(1 / 16 : ℝ) ≤ (sIv.1 : ℝ) / (ONE : ℝ) := by
    have hR : ((-(ONE / 16) : Int) : ℝ) / (ONE : ℝ) ≤ (sIv.1 : ℝ) / (ONE : ℝ) := by
      rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast hbd1
    have hneg : ((-(ONE / 16) : Int) : ℝ) / (ONE : ℝ) = -(1 / 16) := by push_cast; rw [neg_div, ONE_div16_R]
    linarith only [hR, hneg]
  have hs2_hi : (sIv.2 : ℝ) / (ONE : ℝ) ≤ 1 / 16 := by
    have hR : (sIv.2 : ℝ) / (ONE : ℝ) ≤ ((ONE / 16 : Int) : ℝ) / (ONE : ℝ) := by
      rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast hbd2
    linarith only [hR, ONE_div16_R]
  have hs_ord : (sIv.1 : ℝ) / (ONE : ℝ) ≤ (sIv.2 : ℝ) / (ONE : ℝ) := by
    rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast hbd_le
  constructor
  · by_contra hlt; push Not at hlt
    have := hmono hs_ext ⟨hs1_lo, le_trans hs_ord hs2_hi⟩ hlt; linarith only [this, heq1, h1]
  · by_contra hgt; push Not at hgt
    have := hmono ⟨le_trans hs1_lo hs_ord, hs2_hi⟩ hs_ext hgt; linarith only [this, heq1, h2]

private lemma inIv_t_of_lam_of_bracket {lam : ℝ} {tIv : Iv}
    (hlam : lam ∈ Icc (0 : ℝ) 1)
    (hbd1 : -(ONE / 4) ≤ tIv.1) (hbd_le : tIv.1 ≤ tIv.2) (hbd2 : tIv.2 ≤ ONE / 4)
    (h1 : 1 < ‖p_lam lam - N_real ((tIv.1 : ℝ) / (ONE : ℝ))‖ ^ 2)
    (h2 : ‖p_lam lam - N_real ((tIv.2 : ℝ) / (ONE : ℝ))‖ ^ 2 < 1) :
    inIv (t_of_lam lam) tIv := by
  have hO := one_pos_R
  have hsp := st_of_lam_spec hlam
  have htau4 : tau_R < 1 / 4 := by
    have hR : (tauIv.2 : ℝ) / (ONE : ℝ) < ((ONE / 4 : Int) : ℝ) / (ONE : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hO]; exact_mod_cast s5_tau_lt_4
    linarith only [inIv_tau.2, hR, ONE_div4_R]
  have ht_ext : t_of_lam lam ∈ Icc (-(1 / 4 : ℝ)) (1 / 4) :=
    ⟨by linarith only [hsp.2.1.1, htau4], by linarith only [hsp.2.1.2, htau4]⟩
  have hanti := norm_p_lam_N_strictAnti_ext hlam
  have heq1 : ‖p_lam lam - N_real (t_of_lam lam)‖ ^ 2 = 1 := by rw [hsp.2.2.2]; norm_num
  have ht1_lo : -(1 / 4 : ℝ) ≤ (tIv.1 : ℝ) / (ONE : ℝ) := by
    have hR : ((-(ONE / 4) : Int) : ℝ) / (ONE : ℝ) ≤ (tIv.1 : ℝ) / (ONE : ℝ) := by
      rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast hbd1
    have hneg : ((-(ONE / 4) : Int) : ℝ) / (ONE : ℝ) = -(1 / 4) := by push_cast; rw [neg_div, ONE_div4_R]
    linarith only [hR, hneg]
  have ht2_hi : (tIv.2 : ℝ) / (ONE : ℝ) ≤ 1 / 4 := by
    have hR : (tIv.2 : ℝ) / (ONE : ℝ) ≤ ((ONE / 4 : Int) : ℝ) / (ONE : ℝ) := by
      rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast hbd2
    linarith only [hR, ONE_div4_R]
  have ht_ord : (tIv.1 : ℝ) / (ONE : ℝ) ≤ (tIv.2 : ℝ) / (ONE : ℝ) := by
    rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast hbd_le
  constructor
  · by_contra hlt; push Not at hlt
    have := hanti ht_ext ⟨ht1_lo, le_trans ht_ord ht2_hi⟩ hlt; linarith only [this, heq1, h1]
  · by_contra hgt; push Not at hgt
    have := hanti ⟨le_trans ht1_lo ht_ord, ht2_hi⟩ ht_ext hgt; linarith only [this, heq1, h2]


theorem evalGammaLPanel_sound {ps : GammaLPanelSpec}
    (hdom : panelInDomain ps = true) (hok : (evalGammaLPanel ps).2 = true) :
    let lamA : ℝ := (ps.1.1 : ℝ) / (ps.1.2 : ℝ)
    let lamB : ℝ := (ps.2.1.1 : ℝ) / (ps.2.1.2 : ℝ)
    let res := (evalGammaLPanel ps).1
    0 ≤ lamA ∧ lamA < lamB ∧ lamB ≤ 1 ∧
    inVec2 (q_L lamA) res.2.1 ∧ inVec2 (q_L lamB) res.2.2 ∧
    ContinuousOn (fun u => (q_L u).re) (Icc lamA lamB) ∧
    ContinuousOn (fun u => (q_L u).im) (Icc lamA lamB) ∧
    ∀ u ∈ Ioo lamA lamB, ∃ dqx dqy : ℝ,
      HasDerivAt (fun w => (q_L w).re) dqx u ∧
      HasDerivAt (fun w => (q_L w).im) dqy u ∧
      dqx < 0 ∧ dqy < 0 ∧ inIv (dqy / dqx) res.1 := by
  have hO := one_pos_R
  unfold panelInDomain at hdom
  simp only [decide_eq_true_eq, Bool.and_eq_true] at hdom
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlA_pos, hlB_pos⟩, hlA_nn⟩, hlA_le⟩, hlB_nn⟩, hlB_le⟩, hlAB⟩,
    hsA1⟩, hsAle⟩, hsA2⟩, hsB1⟩, hsBle⟩, hsB2⟩, hsBox1⟩, hsBoxle⟩, hsBox2⟩,
    htA1⟩, htAle⟩, htA2⟩, htB1⟩, htBle⟩, htB2⟩, htBox1⟩, htBoxle⟩, htBox2⟩ := hdom
  set lamA : ℝ := (ps.1.1 : ℝ) / (ps.1.2 : ℝ)
  set lamB : ℝ := (ps.2.1.1 : ℝ) / (ps.2.1.2 : ℝ)
  have hdA_pos : (0 : ℝ) < (ps.1.2 : ℝ) := Nat.cast_pos.mpr hlA_pos
  have hdB_pos : (0 : ℝ) < (ps.2.1.2 : ℝ) := Nat.cast_pos.mpr hlB_pos
  have hlamA_01 : lamA ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by exact_mod_cast hlA_nn) hdA_pos.le,
     (div_le_one hdA_pos).mpr (by exact_mod_cast hlA_le)⟩
  have hlamB_01 : lamB ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by exact_mod_cast hlB_nn) hdB_pos.le,
     (div_le_one hdB_pos).mpr (by exact_mod_cast hlB_le)⟩
  have hlamAB : lamA < lamB := by
    dsimp only [lamA, lamB]; rw [div_lt_div_iff₀ hdA_pos hdB_pos]; exact_mod_cast hlAB
  let paIv := v2Add X00Iv (v2Scale (ivRat ps.1.1 ps.1.2) vXTIv)
  let pbIv := v2Add X00Iv (v2Scale (ivRat ps.2.1.1 ps.2.1.2) vXTIv)
  let sA := ps.2.2.1; let tA := ps.2.2.2.1
  let sB := ps.2.2.2.2.1; let tB := ps.2.2.2.2.2.1
  let sBox := ps.2.2.2.2.2.2.1; let tBox := ps.2.2.2.2.2.2.2
  let lSaLo := L_iv (sA.1, sA.1); let lSaHi := L_iv (sA.2, sA.2)
  let lSbLo := L_iv (sB.1, sB.1); let lSbHi := L_iv (sB.2, sB.2)
  let lBoxLo := L_iv (sBox.1, sBox.1); let lBoxHi := L_iv (sBox.2, sBox.2)
  let qa := X_iv (ivNeg sA) (ivNeg tA); let qb := X_iv (ivNeg sB) (ivNeg tB)
  let okNodes := decide ((v2Dist2 paIv lSaLo.1).2 < ONE && (v2Dist2 paIv lSaHi.1).1 > ONE &&
    (v2Dist2 paIv (N_iv (tA.1, tA.1))).1 > ONE && (v2Dist2 paIv (N_iv (tA.2, tA.2))).2 < ONE &&
    (v2Dist2 pbIv lSbLo.1).2 < ONE && (v2Dist2 pbIv lSbHi.1).1 > ONE &&
    (v2Dist2 pbIv (N_iv (tB.1, tB.1))).1 > ONE && (v2Dist2 pbIv (N_iv (tB.2, tB.2))).2 < ONE)
  let okBox := segDist2MaxLtOne paIv pbIv lBoxLo.1 && segDist2MinGtOne paIv pbIv lBoxHi.1 &&
    segDist2MinGtOne paIv pbIv (N_iv (tBox.1, tBox.1)) && segDist2MaxLtOne paIv pbIv (N_iv (tBox.2, tBox.2))
  let pPosBox := v2Hull paIv pbIv
  let lPos := L_iv sBox
  let csP := ivCosSin (ivSub (ivNeg (ivDivNat PI_IV 6)) sBox)
  let jm0 := X_jac_mvf_iv (ivNeg sBox) (ivNeg tBox)
  let lNeg := L_iv (ivNeg sBox)
  let csM := ivCosSin (ivAdd (ivNeg (ivDivNat PI_IV 6)) sBox)
  let rLp := v2Sub pPosBox lPos.1; let rNp := v2Sub pPosBox (N_iv tBox)
  let dLp : Vec2Iv := (csP.1.2, ivMul csP.1.2 INV_S3_IV)
  let denS := v2Dot rLp dLp; let denT := v2Dot rNp uMEIv
  let dsd := ivDiv (v2Dot rLp vXTIv) denS
  let dtd := ivDiv (v2Dot rNp vXTIv) denT
  let dXsm0 := jm0.1.2.1; let dXtm0 := jm0.1.2.2
  let dqx0 := ivNeg (ivAdd (ivMul dXsm0.1 dsd) (ivMul dXtm0.1 dtd))
  let dqy0 := ivNeg (ivAdd (ivMul dXsm0.2 dsd) (ivMul dXtm0.2 dtd))
  let pNegBox := v2Hull qa.1 qb.1
  let rLm := v2Sub pNegBox lNeg.1; let rNm := v2Sub pNegBox (N_iv (ivNeg tBox))
  let dLm : Vec2Iv := (csM.1.2, ivMul csM.1.2 INV_S3_IV)
  let Am := ivMul (v2Dot rLm dLm) dsd
  let Bm := ivMul (v2Dot rNm uMEIv) dtd
  let rRat := ivDiv Am Bm
  let slNum := ivSub (ivMul rRat rNm.1) rLm.1
  let slDen := ivSub rLm.2 (ivMul rRat rNm.2)
  have hne0 : (ps.1.2 == 0 || ps.2.1.2 == 0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact ⟨by omega, by omega⟩
  have hstep :
      (!lSaLo.2 || !lSaHi.2 || !lSbLo.2 || !lSbHi.2 || !lBoxLo.2 || !lBoxHi.2 || !qa.2 || !qb.2) = false ∧
      (!okNodes || !okBox) = false ∧
      (!lPos.2 || !csP.2 || !jm0.2 || !lNeg.2 || !csM.2) = false ∧
      ((denS.1 ≤ 0 && denS.2 ≥ 0) || (denT.1 ≤ 0 && denT.2 ≥ 0)) = false ∧
      (dqx0.2 ≥ 0 || dqy0.2 ≥ 0) = false ∧
      (Bm.1 ≤ 0 && Bm.2 ≥ 0) = false ∧
      (slDen.1 ≤ 0 && slDen.2 ≥ 0) = false ∧
      (evalGammaLPanel ps).1 = (ivDiv slNum slDen, qa.1, qb.1) := by
    have hev : evalGammaLPanel ps =
        if (!lSaLo.2 || !lSaHi.2 || !lSbLo.2 || !lSbHi.2 || !lBoxLo.2 || !lBoxHi.2 || !qa.2 || !qb.2) = true then
          ((ZERO_IV, (ZERO_IV, ZERO_IV), (ZERO_IV, ZERO_IV)), false)
        else if (!okNodes || !okBox) = true then
          ((ZERO_IV, (ZERO_IV, ZERO_IV), (ZERO_IV, ZERO_IV)), false)
        else if (!lPos.2 || !csP.2 || !jm0.2 || !lNeg.2 || !csM.2) = true then
          ((ZERO_IV, (ZERO_IV, ZERO_IV), (ZERO_IV, ZERO_IV)), false)
        else if ((denS.1 ≤ 0 && denS.2 ≥ 0) || (denT.1 ≤ 0 && denT.2 ≥ 0)) = true then
          ((ZERO_IV, (ZERO_IV, ZERO_IV), (ZERO_IV, ZERO_IV)), false)
        else if (dqx0.2 ≥ 0 || dqy0.2 ≥ 0) = true then
          ((ZERO_IV, (ZERO_IV, ZERO_IV), (ZERO_IV, ZERO_IV)), false)
        else if (Bm.1 ≤ 0 && Bm.2 ≥ 0) = true then
          ((ZERO_IV, (ZERO_IV, ZERO_IV), (ZERO_IV, ZERO_IV)), false)
        else if (slDen.1 ≤ 0 && slDen.2 ≥ 0) = true then
          ((ZERO_IV, (ZERO_IV, ZERO_IV), (ZERO_IV, ZERO_IV)), false)
        else ((ivDiv slNum slDen, qa.1, qb.1), true) := by
      unfold evalGammaLPanel
      have hne0' : ¬ ((ps.1.2 == 0 || ps.2.1.2 == 0) = true) := by rw [hne0]; decide
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne0')]
    have hok' := hok; rw [hev] at hok'
    by_cases c1 : (!lSaLo.2 || !lSaHi.2 || !lSbLo.2 || !lSbHi.2 || !lBoxLo.2 || !lBoxHi.2 || !qa.2 || !qb.2) = true
    · rw [ite_eq_left_iff.mpr (fun h => absurd c1 h)] at hok'; cases hok'
    rw [ite_eq_right_iff.mpr (fun h => absurd h c1)] at hok'
    by_cases c2 : (!okNodes || !okBox) = true
    · rw [ite_eq_left_iff.mpr (fun h => absurd c2 h)] at hok'; cases hok'
    rw [ite_eq_right_iff.mpr (fun h => absurd h c2)] at hok'
    by_cases c3 : (!lPos.2 || !csP.2 || !jm0.2 || !lNeg.2 || !csM.2) = true
    · rw [ite_eq_left_iff.mpr (fun h => absurd c3 h)] at hok'; cases hok'
    rw [ite_eq_right_iff.mpr (fun h => absurd h c3)] at hok'
    by_cases c4 : ((denS.1 ≤ 0 && denS.2 ≥ 0) || (denT.1 ≤ 0 && denT.2 ≥ 0)) = true
    · rw [ite_eq_left_iff.mpr (fun h => absurd c4 h)] at hok'; cases hok'
    rw [ite_eq_right_iff.mpr (fun h => absurd h c4)] at hok'
    by_cases c5 : (dqx0.2 ≥ 0 || dqy0.2 ≥ 0) = true
    · rw [ite_eq_left_iff.mpr (fun h => absurd c5 h)] at hok'; cases hok'
    rw [ite_eq_right_iff.mpr (fun h => absurd h c5)] at hok'
    by_cases c6 : (Bm.1 ≤ 0 && Bm.2 ≥ 0) = true
    · rw [ite_eq_left_iff.mpr (fun h => absurd c6 h)] at hok'; cases hok'
    rw [ite_eq_right_iff.mpr (fun h => absurd h c6)] at hok'
    by_cases c7 : (slDen.1 ≤ 0 && slDen.2 ≥ 0) = true
    · rw [ite_eq_left_iff.mpr (fun h => absurd c7 h)] at hok'; cases hok'
    have hres : (evalGammaLPanel ps).1 = (ivDiv slNum slDen, qa.1, qb.1) := by
      rw [hev, ite_eq_right_iff.mpr (fun h => absurd h c1), ite_eq_right_iff.mpr (fun h => absurd h c2),
        ite_eq_right_iff.mpr (fun h => absurd h c3), ite_eq_right_iff.mpr (fun h => absurd h c4),
        ite_eq_right_iff.mpr (fun h => absurd h c5), ite_eq_right_iff.mpr (fun h => absurd h c6),
        ite_eq_right_iff.mpr (fun h => absurd h c7)]
    exact ⟨Bool.eq_false_iff.mpr c1, Bool.eq_false_iff.mpr c2, Bool.eq_false_iff.mpr c3,
      Bool.eq_false_iff.mpr c4, Bool.eq_false_iff.mpr c5, Bool.eq_false_iff.mpr c6,
      Bool.eq_false_iff.mpr c7, hres⟩
  obtain ⟨hfl1, hfl2, hfl3, hfl4, hfl5, hfl6, hfl7, hres_eq⟩ := hstep
  dsimp only; rw [hres_eq]
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hfl1
  obtain ⟨⟨⟨⟨⟨⟨⟨hlSaLo, hlSaHi⟩, hlSbLo⟩, hlSbHi⟩, hlBoxLo⟩, hlBoxHi⟩, hqa_ok⟩, hqb_ok⟩ := hfl1
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hfl2
  obtain ⟨hNodes, hBox⟩ := hfl2
  simp only [okNodes, decide_eq_true_eq, Bool.and_eq_true] at hNodes
  simp only [okBox, Bool.and_eq_true] at hBox
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hfl3
  obtain ⟨⟨⟨⟨hlPos_ok, hcsP_ok⟩, hjm0_ok⟩, hlNeg_ok⟩, hcsM_ok⟩ := hfl3
  have hdenS_ne : denS.1 > 0 ∨ denS.2 < 0 := by
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hfl4; omega
  have hdenT_ne : denT.1 > 0 ∨ denT.2 < 0 := by
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hfl4; omega
  have hdqx0_neg : dqx0.2 < 0 := by simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hfl5; omega
  have hdqy0_neg : dqy0.2 < 0 := by simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hfl5; omega
  have hBm_ne : Bm.1 > 0 ∨ Bm.2 < 0 := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hfl6; omega
  have hslDen_ne : slDen.1 > 0 ∨ slDen.2 < 0 := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hfl7; omega
  have hpa_in : inVec2 (p_lam lamA) paIv :=
    inVec2_add inVec2_X00 (inVec2_scale (inIv_rat ps.1.1 hlA_pos) inVec2_vXT)
  have hpb_in : inVec2 (p_lam lamB) pbIv :=
    inVec2_add inVec2_X00 (inVec2_scale (inIv_rat ps.2.1.1 hlB_pos) inVec2_vXT)
  have hsA_in : inIv (s_of_lam lamA) sA := inIv_s_of_lam_of_bracket hlamA_01 hsA1 hsAle hsA2
    (lt_of_le_of_lt (inIv_v2Dist2 hpa_in (inVec2_L_real (sIv := (sA.1, sA.1)) ⟨le_refl _, le_refl _⟩ hlSaLo)).2 (by rw [div_lt_one hO]; exact_mod_cast hNodes.1.1.1.1.1.1.1))
    (lt_of_lt_of_le (by rw [one_lt_div hO]; exact_mod_cast hNodes.1.1.1.1.1.1.2) (inIv_v2Dist2 hpa_in (inVec2_L_real (sIv := (sA.2, sA.2)) ⟨le_refl _, le_refl _⟩ hlSaHi)).1)
  have htA_in : inIv (t_of_lam lamA) tA := inIv_t_of_lam_of_bracket hlamA_01 htA1 htAle htA2
    (lt_of_lt_of_le (by rw [one_lt_div hO]; exact_mod_cast hNodes.1.1.1.1.1.2) (inIv_v2Dist2 hpa_in (inVec2_N_real (tIv := (tA.1, tA.1)) ⟨le_refl _, le_refl _⟩)).1)
    (lt_of_le_of_lt (inIv_v2Dist2 hpa_in (inVec2_N_real (tIv := (tA.2, tA.2)) ⟨le_refl _, le_refl _⟩)).2 (by rw [div_lt_one hO]; exact_mod_cast hNodes.1.1.1.1.2))
  have hsB_in : inIv (s_of_lam lamB) sB := inIv_s_of_lam_of_bracket hlamB_01 hsB1 hsBle hsB2
    (lt_of_le_of_lt (inIv_v2Dist2 hpb_in (inVec2_L_real (sIv := (sB.1, sB.1)) ⟨le_refl _, le_refl _⟩ hlSbLo)).2 (by rw [div_lt_one hO]; exact_mod_cast hNodes.1.1.1.2))
    (lt_of_lt_of_le (by rw [one_lt_div hO]; exact_mod_cast hNodes.1.1.2) (inIv_v2Dist2 hpb_in (inVec2_L_real (sIv := (sB.2, sB.2)) ⟨le_refl _, le_refl _⟩ hlSbHi)).1)
  have htB_in : inIv (t_of_lam lamB) tB := inIv_t_of_lam_of_bracket hlamB_01 htB1 htBle htB2
    (lt_of_lt_of_le (by rw [one_lt_div hO]; exact_mod_cast hNodes.1.2) (inIv_v2Dist2 hpb_in (inVec2_N_real (tIv := (tB.1, tB.1)) ⟨le_refl _, le_refl _⟩)).1)
    (lt_of_le_of_lt (inIv_v2Dist2 hpb_in (inVec2_N_real (tIv := (tB.2, tB.2)) ⟨le_refl _, le_refl _⟩)).2 (by rw [div_lt_one hO]; exact_mod_cast hNodes.2))
  have hqa_in : inVec2 (q_L lamA) qa.1 := inVec2_X_real (inIv_neg hsA_in) (inIv_neg htA_in) hqa_ok
  have hqb_in : inVec2 (q_L lamB) qb.1 := inVec2_X_real (inIv_neg hsB_in) (inIv_neg htB_in) hqb_ok
  have hbox_u : ∀ u ∈ Icc lamA lamB,
      u ∈ Icc (0 : ℝ) 1 ∧ inVec2 (p_lam u) pPosBox ∧ inIv (s_of_lam u) sBox ∧ inIv (t_of_lam u) tBox := by
    intro u hu
    have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨le_trans hlamA_01.1 hu.1, le_trans hu.2 hlamB_01.2⟩
    set w : ℝ := (u - lamA) / (lamB - lamA)
    have hw : w ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith only [hu.1]) (by linarith only [hlamAB]),
       (div_le_one (by linarith only [hlamAB])).mpr (by linarith only [hu.2])⟩
    have hp_eq : p_lam u = (1 - w) • p_lam lamA + w • p_lam lamB := by
      have hne : lamB - lamA ≠ 0 := by linarith only [hlamAB]
      have h1 : (1 - w) * lamA + w * lamB = u := by dsimp only [w]; field_simp [hne]; ring
      unfold p_lam; apply Complex.ext
      · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]; rw [← h1]; ring
      · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]; rw [← h1]; ring
    have hp_in : inVec2 (p_lam u) pPosBox := inVec2_v2Hull_seg hw hpa_in hpb_in hp_eq
    have hs_in : inIv (s_of_lam u) sBox := inIv_s_of_lam_of_bracket hu01 hsBox1 hsBoxle hsBox2
      (by rw [hp_eq]; exact segDist2MaxLtOne_sound hpa_in hpb_in (inVec2_L_real (sIv := (sBox.1, sBox.1)) ⟨le_refl _, le_refl _⟩ hlBoxLo) hBox.1.1.1 hw)
      (by rw [hp_eq]; exact segDist2MinGtOne_sound hpa_in hpb_in (inVec2_L_real (sIv := (sBox.2, sBox.2)) ⟨le_refl _, le_refl _⟩ hlBoxHi) hBox.1.1.2 hw)
    have ht_in : inIv (t_of_lam u) tBox := inIv_t_of_lam_of_bracket hu01 htBox1 htBoxle htBox2
      (by rw [hp_eq]; exact segDist2MinGtOne_sound hpa_in hpb_in (inVec2_N_real (tIv := (tBox.1, tBox.1)) ⟨le_refl _, le_refl _⟩) hBox.1.2 hw)
      (by rw [hp_eq]; exact segDist2MaxLtOne_sound hpa_in hpb_in (inVec2_N_real (tIv := (tBox.2, tBox.2)) ⟨le_refl _, le_refl _⟩) hBox.2 hw)
    exact ⟨hu01, hp_in, hs_in, ht_in⟩
  have hdenS_in : ∀ {p : Plane} {sv : ℝ}, inVec2 p pPosBox → inIv sv sBox →
      inIv (dot2 (p - L_real sv) (dL_real sv)) denS ∧ dot2 (p - L_real sv) (dL_real sv) ≠ 0 := by
    intro p sv hp hsv
    have hphi : inIv (-(Real.pi / 6) - sv) (ivSub (ivNeg (ivDivNat PI_IV 6)) sBox) :=
      inIv_sub (inIv_neg (inIv_divNat pi_in_PI_IV (by decide : 0 < 6))) hsv
    have hsin := (inIv_cosSin hphi hcsP_ok).2
    have hdL : inVec2 (dL_real sv) dLp := ⟨hsin, by unfold dL_real; dsimp only; rw [div_eq_mul_one_div]; exact inIv_mul hsin inv_sqrt3_in_INV_S3_IV⟩
    have hd := inIv_v2Dot (inVec2_sub hp (inVec2_L_real hsv hlPos_ok)) hdL
    refine ⟨hd, ?_⟩
    rcases hdenS_ne with hgt | hlt
    · exact ne_of_gt (lt_of_lt_of_le (div_pos (by exact_mod_cast hgt) hO) hd.1)
    · exact ne_of_lt (lt_of_le_of_lt hd.2 (div_neg_of_neg_of_pos (by exact_mod_cast hlt) hO))
  have hdenT_in : ∀ {p : Plane} {tv : ℝ}, inVec2 p pPosBox → inIv tv tBox →
      inIv (dot2 (p - N_real tv) uME_R) denT ∧ dot2 (p - N_real tv) uME_R ≠ 0 := by
    intro p tv hp htv
    have hd := inIv_v2Dot (inVec2_sub hp (inVec2_N_real htv)) inVec2_uME
    refine ⟨hd, ?_⟩
    rcases hdenT_ne with hgt | hlt
    · exact ne_of_gt (lt_of_lt_of_le (div_pos (by exact_mod_cast hgt) hO) hd.1)
    · exact ne_of_lt (lt_of_le_of_lt hd.2 (div_neg_of_neg_of_pos (by exact_mod_cast hlt) hO))
  have hs_dq : ∀ u v, u ∈ Icc lamA lamB → v ∈ Icc lamA lamB → u ≠ v →
      ∃ ξ : ℝ, ξ ∈ Icc (min (s_of_lam u) (s_of_lam v)) (max (s_of_lam u) (s_of_lam v)) ∧
        inIv ξ sBox ∧
        (s_of_lam v - s_of_lam u) / (v - u) =
          dot2 (p_lam ((u + v) / 2) - L_real (s_of_lam u)) vXT_R / dot2 (p_lam v - L_real ξ) (dL_real ξ) := by
    intro u v hu hv huv
    have hbu := hbox_u u hu; have hbv := hbox_u v hv
    have hsu := st_of_lam_spec hbu.1; have hsv := st_of_lam_spec hbv.1
    have hF_u : ‖p_lam u - L_real (s_of_lam u)‖ ^ 2 = 1 := by rw [hsu.2.2.1]; norm_num
    have hF_v : ‖p_lam v - L_real (s_of_lam v)‖ ^ 2 = 1 := by rw [hsv.2.2.1]; norm_num
    have hquad : ‖p_lam v - L_real (s_of_lam u)‖ ^ 2 - ‖p_lam u - L_real (s_of_lam u)‖ ^ 2 =
        2 * (v - u) * dot2 (p_lam ((u + v) / 2) - L_real (s_of_lam u)) vXT_R := by
      unfold p_lam dot2; rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring
    by_cases hseq : s_of_lam u = s_of_lam v
    · refine ⟨s_of_lam u, by simp [hseq], hbu.2.2.1, ?_⟩
      have hzero : 2 * (v - u) * dot2 (p_lam ((u + v) / 2) - L_real (s_of_lam u)) vXT_R = 0 := by
        rw [← hquad, hF_u, hseq, hF_v, sub_self]
      have hdot0 : dot2 (p_lam ((u + v) / 2) - L_real (s_of_lam u)) vXT_R = 0 := by
        have hne : 2 * (v - u) ≠ 0 := by intro h; exact huv (by linarith only [h])
        exact (mul_eq_zero.mp hzero).resolve_left hne
      rw [hdot0, zero_div, hseq, sub_self, zero_div]
    · have hlt : min (s_of_lam u) (s_of_lam v) < max (s_of_lam u) (s_of_lam v) := by
        rcases lt_or_gt_of_ne hseq with h | h
        · rw [min_eq_left h.le, max_eq_right h.le]; exact h
        · rw [min_eq_right h.le, max_eq_left h.le]; exact h
      have hderiv : ∀ w : ℝ, HasDerivAt (fun x => ‖p_lam v - L_real x‖ ^ 2) (-2 * dot2 (p_lam v - L_real w) (dL_real w)) w := by
        intro w
        have hL := hasDerivAt_L_real w
        have hsum := (HasDerivAt.pow ((hasDerivAt_const w (p_lam v).re).sub hL.1) 2).add
                     (HasDerivAt.pow ((hasDerivAt_const w (p_lam v).im).sub hL.2) 2)
        convert hsum using 1
        · funext x; rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
          simp only [Pi.add_apply, Pi.pow_apply, Pi.sub_apply]; ring
        · unfold dot2 dL_real; simp only [Complex.sub_re, Complex.sub_im]; norm_num; ring
      obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun x => ‖p_lam v - L_real x‖ ^ 2)
        (fun w => -2 * dot2 (p_lam v - L_real w) (dL_real w)) hlt
        (fun w _ => (hderiv w).continuousAt.continuousWithinAt) (fun w _ => hderiv w)
      have hξ_in : inIv ξ sBox :=
        ⟨le_trans (le_min hbu.2.2.1.1 hbv.2.2.1.1) hξ.1.le, le_trans hξ.2.le (max_le hbu.2.2.1.2 hbv.2.2.1.2)⟩
      have hdiff_s : ‖p_lam v - L_real (s_of_lam v)‖ ^ 2 - ‖p_lam v - L_real (s_of_lam u)‖ ^ 2 =
          (-2 * dot2 (p_lam v - L_real ξ) (dL_real ξ)) * (s_of_lam v - s_of_lam u) := by
        rcases lt_or_gt_of_ne hseq with h | h
        · simp only [min_eq_left h.le, max_eq_right h.le] at hξeq
          have hne : s_of_lam v - s_of_lam u ≠ 0 := by linarith only [h]
          exact ((eq_div_iff hne).mp hξeq).symm
        · simp only [min_eq_right h.le, max_eq_left h.le] at hξeq
          have hne : s_of_lam u - s_of_lam v ≠ 0 := by linarith only [h]
          have := (eq_div_iff hne).mp hξeq; linarith only [this]
      have hden_ne := (hdenS_in hbv.2.1 hξ_in).2
      have hv_ne : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
      refine ⟨ξ, Ioo_subset_Icc_self hξ, hξ_in, ?_⟩
      rw [div_eq_div_iff hv_ne hden_ne]
      have hsum0 : ‖p_lam v - L_real (s_of_lam v)‖ ^ 2 - ‖p_lam v - L_real (s_of_lam u)‖ ^ 2 +
          (‖p_lam v - L_real (s_of_lam u)‖ ^ 2 - ‖p_lam u - L_real (s_of_lam u)‖ ^ 2) = 0 := by
        rw [hF_v, hF_u]; ring
      rw [hdiff_s, hquad] at hsum0; linarith only [hsum0]
  have ht_dq : ∀ u v, u ∈ Icc lamA lamB → v ∈ Icc lamA lamB → u ≠ v →
      (t_of_lam v - t_of_lam u) / (v - u) =
        dot2 (p_lam ((u + v) / 2) - N_real (t_of_lam u)) vXT_R / dot2 (p_lam v - N_real ((t_of_lam u + t_of_lam v) / 2)) uME_R := by
    intro u v hu hv huv
    have hbu := hbox_u u hu; have hbv := hbox_u v hv
    have hsu := st_of_lam_spec hbu.1; have hsv := st_of_lam_spec hbv.1
    have hF_u : ‖p_lam u - N_real (t_of_lam u)‖ ^ 2 = 1 := by rw [hsu.2.2.2]; norm_num
    have hF_v : ‖p_lam v - N_real (t_of_lam v)‖ ^ 2 = 1 := by rw [hsv.2.2.2]; norm_num
    have hmid_in : inIv ((t_of_lam u + t_of_lam v) / 2) tBox :=
      ⟨by linarith only [hbu.2.2.2.1, hbv.2.2.2.1], by linarith only [hbu.2.2.2.2, hbv.2.2.2.2]⟩
    have hden_ne := (hdenT_in hbv.2.1 hmid_in).2
    have hv_ne : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
    rw [div_eq_div_iff hv_ne hden_ne]
    have hid : ‖p_lam v - N_real (t_of_lam v)‖ ^ 2 - ‖p_lam u - N_real (t_of_lam u)‖ ^ 2 =
        2 * (v - u) * dot2 (p_lam ((u + v) / 2) - N_real (t_of_lam u)) vXT_R -
        2 * (t_of_lam v - t_of_lam u) * dot2 (p_lam v - N_real ((t_of_lam u + t_of_lam v) / 2)) uME_R := by
      unfold p_lam N_real dot2; rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring
    rw [hF_v, hF_u, sub_self] at hid; linarith only [hid]
  have hs_lip : ∃ Ms : ℝ, 0 ≤ Ms ∧ ∀ u ∈ Icc lamA lamB, ∀ v ∈ Icc lamA lamB, |s_of_lam v - s_of_lam u| ≤ Ms * |v - u| := by
    set Ms : ℝ := max (|(dsd.1 : ℝ) / (ONE : ℝ)|) (|(dsd.2 : ℝ) / (ONE : ℝ)|)
    refine ⟨Ms, le_trans (abs_nonneg _) (le_max_left _ _), fun u hu v hv => ?_⟩
    by_cases huv : u = v
    · subst huv; simp
    · obtain ⟨ξ, _, hξ_in, hdq⟩ := hs_dq u v hu hv huv
      have hmid_in := (hbox_u ((u + v) / 2) ⟨by linarith only [hu.1, hv.1], by linarith only [hu.2, hv.2]⟩).2.1
      have hnum := inIv_v2Dot (inVec2_sub hmid_in (inVec2_L_real (hbox_u u hu).2.2.1 hlPos_ok)) inVec2_vXT
      have hq_in := inIv_div hnum (hdenS_in (hbox_u v hv).2.1 hξ_in).1 hdenS_ne
      rw [← hdq] at hq_in
      have habs : |(s_of_lam v - s_of_lam u) / (v - u)| ≤ Ms := by
        rw [abs_le]
        exact ⟨by linarith only [hq_in.1, neg_abs_le ((dsd.1 : ℝ) / (ONE : ℝ)), le_max_left (|(dsd.1 : ℝ) / (ONE : ℝ)|) (|(dsd.2 : ℝ) / (ONE : ℝ)|)],
               by linarith only [hq_in.2, le_abs_self ((dsd.2 : ℝ) / (ONE : ℝ)), le_max_right (|(dsd.1 : ℝ) / (ONE : ℝ)|) (|(dsd.2 : ℝ) / (ONE : ℝ)|)]⟩
      rw [abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm huv)))] at habs
      exact habs
  have ht_lip : ∃ Mt : ℝ, 0 ≤ Mt ∧ ∀ u ∈ Icc lamA lamB, ∀ v ∈ Icc lamA lamB, |t_of_lam v - t_of_lam u| ≤ Mt * |v - u| := by
    set Mt : ℝ := max (|(dtd.1 : ℝ) / (ONE : ℝ)|) (|(dtd.2 : ℝ) / (ONE : ℝ)|)
    refine ⟨Mt, le_trans (abs_nonneg _) (le_max_left _ _), fun u hu v hv => ?_⟩
    by_cases huv : u = v
    · subst huv; simp
    · have hdq := ht_dq u v hu hv huv
      have hmid_in := (hbox_u ((u + v) / 2) ⟨by linarith only [hu.1, hv.1], by linarith only [hu.2, hv.2]⟩).2.1
      have htm_in : inIv ((t_of_lam u + t_of_lam v) / 2) tBox :=
        ⟨by linarith only [(hbox_u u hu).2.2.2.1, (hbox_u v hv).2.2.2.1], by linarith only [(hbox_u u hu).2.2.2.2, (hbox_u v hv).2.2.2.2]⟩
      have hnum := inIv_v2Dot (inVec2_sub hmid_in (inVec2_N_real (hbox_u u hu).2.2.2)) inVec2_vXT
      have hq_in := inIv_div hnum (hdenT_in (hbox_u v hv).2.1 htm_in).1 hdenT_ne
      rw [← hdq] at hq_in
      have habs : |(t_of_lam v - t_of_lam u) / (v - u)| ≤ Mt := by
        rw [abs_le]
        exact ⟨by linarith only [hq_in.1, neg_abs_le ((dtd.1 : ℝ) / (ONE : ℝ)), le_max_left (|(dtd.1 : ℝ) / (ONE : ℝ)|) (|(dtd.2 : ℝ) / (ONE : ℝ)|)],
               by linarith only [hq_in.2, le_abs_self ((dtd.2 : ℝ) / (ONE : ℝ)), le_max_right (|(dtd.1 : ℝ) / (ONE : ℝ)|) (|(dtd.2 : ℝ) / (ONE : ℝ)|)]⟩
      rw [abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm huv)))] at habs
      exact habs
  have hs_cont : ContinuousOn s_of_lam (Icc lamA lamB) := by
    obtain ⟨Ms, hMs, hlip⟩ := hs_lip
    rw [Metric.continuousOn_iff]
    intro u hu ε hε
    refine ⟨ε / (Ms + 1), div_pos hε (by linarith only [hMs]), fun v hv hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have h1 := hlip u hu v hv
    have hdist' : |v - u| < ε / (Ms + 1) := by simpa [abs_sub_comm] using hdist
    have h2 : Ms * |v - u| < (Ms + 1) * (ε / (Ms + 1)) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdist'.le hMs) (mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith only [hMs])))
    have h3 : (Ms + 1) * (ε / (Ms + 1)) = ε := mul_div_cancel₀ ε (by linarith only [hMs])
    linarith only [h1, h2, h3]
  have ht_cont : ContinuousOn t_of_lam (Icc lamA lamB) := by
    obtain ⟨Mt, hMt, hlip⟩ := ht_lip
    rw [Metric.continuousOn_iff]
    intro u hu ε hε
    refine ⟨ε / (Mt + 1), div_pos hε (by linarith only [hMt]), fun v hv hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have h1 := hlip u hu v hv
    have hdist' : |v - u| < ε / (Mt + 1) := by simpa [abs_sub_comm] using hdist
    have h2 : Mt * |v - u| < (Mt + 1) * (ε / (Mt + 1)) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdist'.le hMt) (mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith only [hMt])))
    have h3 : (Mt + 1) * (ε / (Mt + 1)) = ε := mul_div_cancel₀ ε (by linarith only [hMt])
    linarith only [h1, h2, h3]
  have hq_cont : ContinuousOn (fun u => (q_L u).re) (Icc lamA lamB) ∧ ContinuousOn (fun u => (q_L u).im) (Icc lamA lamB) := by
    have hL_c : Continuous L_real := by
      have heq : L_real = fun s : ℝ => ((-(1 / 2 : ℝ) + Real.cos (-(Real.pi / 6) - s) : ℝ) : ℂ) +
          (((-(1 / 2 : ℝ) + Real.cos (-(Real.pi / 6) - s) - 1) / Real.sqrt 3 : ℝ) : ℂ) * Complex.I := by
        funext s; apply Complex.ext <;> (simp only [L_real, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring)
      rw [heq]; fun_prop
    have hN_c : Continuous N_real := by unfold N_real; exact continuous_const.add (continuous_id.smul continuous_const)
    have hα_c : ContinuousOn (fun u => L_real (-s_of_lam u)) (Icc lamA lamB) := hL_c.comp_continuousOn hs_cont.neg
    have hβ_c : ContinuousOn (fun u => N_real (-t_of_lam u)) (Icc lamA lamB) := hN_c.comp_continuousOn ht_cont.neg
    have hα_re : ContinuousOn (fun u => (L_real (-s_of_lam u)).re) (Icc lamA lamB) := Complex.continuous_re.comp_continuousOn hα_c
    have hα_im : ContinuousOn (fun u => (L_real (-s_of_lam u)).im) (Icc lamA lamB) := Complex.continuous_im.comp_continuousOn hα_c
    have hβ_re : ContinuousOn (fun u => (N_real (-t_of_lam u)).re) (Icc lamA lamB) := Complex.continuous_re.comp_continuousOn hβ_c
    have hβ_im : ContinuousOn (fun u => (N_real (-t_of_lam u)).im) (Icc lamA lamB) := Complex.continuous_im.comp_continuousOn hβ_c
    have hdx_c : ContinuousOn (fun u => (N_real (-t_of_lam u)).re - (L_real (-s_of_lam u)).re) (Icc lamA lamB) := hβ_re.sub hα_re
    have hdy_c : ContinuousOn (fun u => (N_real (-t_of_lam u)).im - (L_real (-s_of_lam u)).im) (Icc lamA lamB) := hβ_im.sub hα_im
    have hd2_c : ContinuousOn (fun u => ((N_real (-t_of_lam u)).re - (L_real (-s_of_lam u)).re) ^ 2 +
        ((N_real (-t_of_lam u)).im - (L_real (-s_of_lam u)).im) ^ 2) (Icc lamA lamB) :=
      (hdx_c.pow 2).add (hdy_c.pow 2)
    have hd_ne : ∀ u ∈ Icc lamA lamB, Real.sqrt (((N_real (-t_of_lam u)).re - (L_real (-s_of_lam u)).re) ^ 2 +
        ((N_real (-t_of_lam u)).im - (L_real (-s_of_lam u)).im) ^ 2) ≠ 0 := by
      intro u hu
      have hbu := hbox_u u hu; have hsp := st_of_lam_spec hbu.1
      have hg := stage2_global_props (s := -s_of_lam u) (t := -t_of_lam u)
        ⟨by linarith only [hsp.1.2], by linarith only [hsp.1.1]⟩
        ⟨by linarith only [hsp.2.1.2], by linarith only [hsp.2.1.1]⟩
      have hd2_eq : ((N_real (-t_of_lam u)).re - (L_real (-s_of_lam u)).re) ^ 2 +
          ((N_real (-t_of_lam u)).im - (L_real (-s_of_lam u)).im) ^ 2 = ‖N_real (-t_of_lam u) - L_real (-s_of_lam u)‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
      rw [hd2_eq]; exact (Real.sqrt_pos.mpr hg.1.1).ne'
    have hq_fac : ContinuousOn (fun u =>
        Real.sqrt (1 - (((N_real (-t_of_lam u)).re - (L_real (-s_of_lam u)).re) ^ 2 +
          ((N_real (-t_of_lam u)).im - (L_real (-s_of_lam u)).im) ^ 2) / 4) /
        Real.sqrt (((N_real (-t_of_lam u)).re - (L_real (-s_of_lam u)).re) ^ 2 +
          ((N_real (-t_of_lam u)).im - (L_real (-s_of_lam u)).im) ^ 2)) (Icc lamA lamB) :=
      ((continuousOn_const.sub (hd2_c.div_const 4)).sqrt).div hd2_c.sqrt hd_ne
    refine ⟨?_, ?_⟩
    · convert ((hα_re.add hβ_re).div_const 2).add (hq_fac.mul hdy_c) using 1
      funext u; simp [q_L, X_real, circleCircleReal]
    · convert ((hα_im.add hβ_im).div_const 2).sub (hq_fac.mul hdx_c) using 1
      funext u; simp [q_L, X_real, circleCircleReal]
  have hderiv_u : ∀ u ∈ Ioo lamA lamB, ∃ dqx dqy : ℝ,
      HasDerivAt (fun w => (q_L w).re) dqx u ∧
      HasDerivAt (fun w => (q_L w).im) dqy u ∧
      dqx < 0 ∧ dqy < 0 ∧
      inIv (dot2 (p_lam u - L_real (s_of_lam u)) vXT_R / dot2 (p_lam u - L_real (s_of_lam u)) (dL_real (s_of_lam u))) dsd ∧
      inIv (dot2 (p_lam u - N_real (t_of_lam u)) vXT_R / dot2 (p_lam u - N_real (t_of_lam u)) uME_R) dtd ∧
      dot2 (q_L u - L_real (-s_of_lam u)) ⟨dqx, dqy⟩ =
        -(dot2 (q_L u - L_real (-s_of_lam u)) (dL_real (-s_of_lam u)) *
          (dot2 (p_lam u - L_real (s_of_lam u)) vXT_R / dot2 (p_lam u - L_real (s_of_lam u)) (dL_real (s_of_lam u)))) ∧
      dot2 (q_L u - N_real (-t_of_lam u)) ⟨dqx, dqy⟩ =
        -(dot2 (q_L u - N_real (-t_of_lam u)) uME_R *
          (dot2 (p_lam u - N_real (t_of_lam u)) vXT_R / dot2 (p_lam u - N_real (t_of_lam u)) uME_R)) := by
    intro u hu
    have huI : u ∈ Icc lamA lamB := Ioo_subset_Icc_self hu
    have hbu := hbox_u u huI
    have hsp := st_of_lam_spec hbu.1
    set s' : ℝ := dot2 (p_lam u - L_real (s_of_lam u)) vXT_R / dot2 (p_lam u - L_real (s_of_lam u)) (dL_real (s_of_lam u))
    set t' : ℝ := dot2 (p_lam u - N_real (t_of_lam u)) vXT_R / dot2 (p_lam u - N_real (t_of_lam u)) uME_R
    have hs'_in : inIv s' dsd :=
      inIv_div (inIv_v2Dot (inVec2_sub hbu.2.1 (inVec2_L_real hbu.2.2.1 hlPos_ok)) inVec2_vXT)
        (hdenS_in hbu.2.1 hbu.2.2.1).1 hdenS_ne
    have ht'_in : inIv t' dtd :=
      inIv_div (inIv_v2Dot (inVec2_sub hbu.2.1 (inVec2_N_real hbu.2.2.2)) inVec2_vXT)
        (hdenT_in hbu.2.1 hbu.2.2.2).1 hdenT_ne
    have hIoo_nhds : Icc lamA lamB ∈ nhds u := Filter.mem_of_superset (Ioo_mem_nhds hu.1 hu.2) Ioo_subset_Icc_self
    have hs_hasD : HasDerivAt s_of_lam s' u := by
      rw [hasDerivAt_iff_tendsto_slope]
      have hp_c : Continuous p_lam := by unfold p_lam; exact continuous_const.add (continuous_id.smul continuous_const)
      have hL_c : Continuous L_real := by
        have heq : L_real = fun s : ℝ => ((-(1 / 2 : ℝ) + Real.cos (-(Real.pi / 6) - s) : ℝ) : ℂ) +
            (((-(1 / 2 : ℝ) + Real.cos (-(Real.pi / 6) - s) - 1) / Real.sqrt 3 : ℝ) : ℂ) * Complex.I := by
          funext s; apply Complex.ext <;> (simp only [L_real, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring)
        rw [heq]; fun_prop
      have hdL_c : Continuous dL_real := by
        have heq : dL_real = fun s : ℝ => ((Real.sin (-(Real.pi / 6) - s) : ℝ) : ℂ) +
            ((Real.sin (-(Real.pi / 6) - s) / Real.sqrt 3 : ℝ) : ℂ) * Complex.I := by
          funext s; apply Complex.ext <;> (simp only [dL_real, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring)
        rw [heq]; fun_prop
      have hcont_den : Continuous (fun pq : Plane × ℝ => dot2 (pq.1 - L_real pq.2) (dL_real pq.2)) := by
        have h1 : Continuous (fun pq : Plane × ℝ => (pq.1 - L_real pq.2).re * (dL_real pq.2).re +
            (pq.1 - L_real pq.2).im * (dL_real pq.2).im) := by
          have ha := Complex.continuous_re.comp (continuous_fst.sub (hL_c.comp continuous_snd))
          have hb := Complex.continuous_re.comp (hdL_c.comp (continuous_snd : Continuous (Prod.snd : Plane × ℝ → ℝ)))
          have hc := Complex.continuous_im.comp (continuous_fst.sub (hL_c.comp continuous_snd))
          have hd := Complex.continuous_im.comp (hdL_c.comp (continuous_snd : Continuous (Prod.snd : Plane × ℝ → ℝ)))
          exact (ha.mul hb).add (hc.mul hd)
        exact h1
      have hcont_num : Continuous (fun v : ℝ => dot2 (p_lam ((u + v) / 2) - L_real (s_of_lam u)) vXT_R) := by
        have hp2 : Continuous (fun v : ℝ => p_lam ((u + v) / 2) - L_real (s_of_lam u)) :=
          (hp_c.comp ((continuous_const.add continuous_id).div_const 2)).sub continuous_const
        exact ((Complex.continuous_re.comp hp2).mul continuous_const).add ((Complex.continuous_im.comp hp2).mul continuous_const)
      have hs_c_at : ContinuousAt s_of_lam u := hs_cont.continuousAt hIoo_nhds
      let ξf : ℝ → ℝ := fun v =>
        if h : v ∈ Icc lamA lamB ∧ u ≠ v then (hs_dq u v huI h.1 h.2).choose else s_of_lam u
      have hξ_tend : Filter.Tendsto ξf (nhdsWithin u {u}ᶜ) (nhds (s_of_lam u)) := by
        have hmin_t : Filter.Tendsto (fun v => min (s_of_lam u) (s_of_lam v)) (nhdsWithin u {u}ᶜ) (nhds (s_of_lam u)) := by
          simpa using ((tendsto_const_nhds (x := s_of_lam u)).min (hs_c_at.tendsto.mono_left nhdsWithin_le_nhds))
        have hmax_t : Filter.Tendsto (fun v => max (s_of_lam u) (s_of_lam v)) (nhdsWithin u {u}ᶜ) (nhds (s_of_lam u)) := by
          simpa using ((tendsto_const_nhds (x := s_of_lam u)).max (hs_c_at.tendsto.mono_left nhdsWithin_le_nhds))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin_t hmax_t ?_ ?_
        · filter_upwards [nhdsWithin_le_nhds hIoo_nhds, self_mem_nhdsWithin] with v hv hne
          have hne' : u ≠ v := Ne.symm (Set.mem_compl_singleton_iff.mp hne)
          dsimp only [ξf]; rw [dite_eq_left_of_eq_true (eq_true ⟨hv, hne'⟩)]
          exact (hs_dq u v huI hv hne').choose_spec.1.1
        · filter_upwards [nhdsWithin_le_nhds hIoo_nhds, self_mem_nhdsWithin] with v hv hne
          have hne' : u ≠ v := Ne.symm (Set.mem_compl_singleton_iff.mp hne)
          dsimp only [ξf]; rw [dite_eq_left_of_eq_true (eq_true ⟨hv, hne'⟩)]
          exact (hs_dq u v huI hv hne').choose_spec.1.2
      have hnum_t : Filter.Tendsto (fun v => dot2 (p_lam ((u + v) / 2) - L_real (s_of_lam u)) vXT_R)
          (nhdsWithin u {u}ᶜ) (nhds (dot2 (p_lam u - L_real (s_of_lam u)) vXT_R)) := by
        have := hcont_num.continuousAt (x := u)
        simpa [show (u + u) / 2 = u by ring] using this.tendsto.mono_left nhdsWithin_le_nhds
      have hden_t : Filter.Tendsto (fun v => dot2 (p_lam v - L_real (ξf v)) (dL_real (ξf v)))
          (nhdsWithin u {u}ᶜ) (nhds (dot2 (p_lam u - L_real (s_of_lam u)) (dL_real (s_of_lam u)))) :=
        (hcont_den.continuousAt (x := (p_lam u, s_of_lam u))).tendsto.comp
          ((hp_c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds hξ_tend)
      have hdiv_t := hnum_t.div hden_t (hdenS_in hbu.2.1 hbu.2.2.1).2
      refine hdiv_t.congr' ?_
      filter_upwards [nhdsWithin_le_nhds hIoo_nhds, self_mem_nhdsWithin] with v hv hne
      have hne' : u ≠ v := Ne.symm (Set.mem_compl_singleton_iff.mp hne)
      dsimp only [ξf, Pi.div_apply]; rw [dite_eq_left_of_eq_true (eq_true ⟨hv, hne'⟩), slope_def_field]
      exact (hs_dq u v huI hv hne').choose_spec.2.2.symm
    have ht_hasD : HasDerivAt t_of_lam t' u := by
      rw [hasDerivAt_iff_tendsto_slope]
      have hp_c : Continuous p_lam := by unfold p_lam; exact continuous_const.add (continuous_id.smul continuous_const)
      have hN_c : Continuous N_real := by unfold N_real; exact continuous_const.add (continuous_id.smul continuous_const)
      have hcont_num : Continuous (fun v : ℝ => dot2 (p_lam ((u + v) / 2) - N_real (t_of_lam u)) vXT_R) := by
        have hp2 : Continuous (fun v : ℝ => p_lam ((u + v) / 2) - N_real (t_of_lam u)) :=
          (hp_c.comp ((continuous_const.add continuous_id).div_const 2)).sub continuous_const
        exact ((Complex.continuous_re.comp hp2).mul continuous_const).add ((Complex.continuous_im.comp hp2).mul continuous_const)
      have hcont_den : Continuous (fun pq : Plane × ℝ => dot2 (pq.1 - N_real pq.2) uME_R) := by
        have hd := continuous_fst.sub (hN_c.comp continuous_snd)
        exact ((Complex.continuous_re.comp hd).mul continuous_const).add ((Complex.continuous_im.comp hd).mul continuous_const)
      have ht_c_at : ContinuousAt t_of_lam u := ht_cont.continuousAt hIoo_nhds
      have hmid_t : Filter.Tendsto (fun v => (t_of_lam u + t_of_lam v) / 2) (nhdsWithin u {u}ᶜ) (nhds (t_of_lam u)) := by
        simpa [show (t_of_lam u + t_of_lam u) / 2 = t_of_lam u by ring] using
          (((tendsto_const_nhds (x := t_of_lam u)).add (ht_c_at.tendsto.mono_left nhdsWithin_le_nhds)).div_const 2)
      have hnum_t : Filter.Tendsto (fun v => dot2 (p_lam ((u + v) / 2) - N_real (t_of_lam u)) vXT_R)
          (nhdsWithin u {u}ᶜ) (nhds (dot2 (p_lam u - N_real (t_of_lam u)) vXT_R)) := by
        simpa [show (u + u) / 2 = u by ring] using (hcont_num.continuousAt (x := u)).tendsto.mono_left nhdsWithin_le_nhds
      have hden_t : Filter.Tendsto (fun v => dot2 (p_lam v - N_real ((t_of_lam u + t_of_lam v) / 2)) uME_R)
          (nhdsWithin u {u}ᶜ) (nhds (dot2 (p_lam u - N_real (t_of_lam u)) uME_R)) :=
        (hcont_den.continuousAt (x := (p_lam u, t_of_lam u))).tendsto.comp
          ((hp_c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds hmid_t)
      have hdiv_t := hnum_t.div hden_t (hdenT_in hbu.2.1 hbu.2.2.2).2
      refine hdiv_t.congr' ?_
      filter_upwards [nhdsWithin_le_nhds hIoo_nhds, self_mem_nhdsWithin] with v hv hne
      have hne' : u ≠ v := Ne.symm (Set.mem_compl_singleton_iff.mp hne)
      rw [slope_def_field]; exact (ht_dq u v huI hv hne').symm
    have hL_d : HasDerivAt (fun w => (L_real (-s_of_lam w)).re) (-(dL_real (-s_of_lam u)).re * s') u ∧
        HasDerivAt (fun w => (L_real (-s_of_lam w)).im) (-(dL_real (-s_of_lam u)).im * s') u := by
      have hL := hasDerivAt_L_real (-s_of_lam u)
      refine ⟨?_, ?_⟩
      · convert hL.1.comp u hs_hasD.neg using 1
        · funext w; rfl
        · unfold dL_real; dsimp only; ring
      · convert hL.2.comp u hs_hasD.neg using 1
        · funext w; rfl
        · unfold dL_real; dsimp only; ring
    have hN_d : HasDerivAt (fun w => (N_real (-t_of_lam w)).re) (-uME_R.re * t') u ∧
        HasDerivAt (fun w => (N_real (-t_of_lam w)).im) (-uME_R.im * t') u := by
      have hN1 : HasDerivAt (fun w => (N_real (-t_of_lam w)).re) (0 + (-t') * uME_R.re) u := by
        convert (hasDerivAt_const u Mmid_R.re).add (ht_hasD.neg.mul_const uME_R.re) using 1
        funext w; unfold N_real; simp [Complex.add_re]
      have hN2 : HasDerivAt (fun w => (N_real (-t_of_lam w)).im) (0 + (-t') * uME_R.im) u := by
        convert (hasDerivAt_const u Mmid_R.im).add (ht_hasD.neg.mul_const uME_R.im) using 1
        funext w; unfold N_real; simp [Complex.add_im]
      exact ⟨by convert hN1 using 1; ring, by convert hN2 using 1; ring⟩
    have hg_neg := stage2_global_props (s := -s_of_lam u) (t := -t_of_lam u)
      ⟨by linarith only [hsp.1.2], by linarith only [hsp.1.1]⟩
      ⟨by linarith only [hsp.2.1.2], by linarith only [hsp.2.1.1]⟩
    have hq_diff := differentiableAt_circleCircleReal (α := fun w => L_real (-s_of_lam w))
      (β := fun w => N_real (-t_of_lam w)) hL_d.1.differentiableAt hL_d.2.differentiableAt
      hN_d.1.differentiableAt hN_d.2.differentiableAt hg_neg.1.1 hg_neg.1.2
    set dqx : ℝ := deriv (fun w => (q_L w).re) u
    set dqy : ℝ := deriv (fun w => (q_L w).im) u
    have hqx : HasDerivAt (fun w => (q_L w).re) dqx u := hq_diff.1.hasDerivAt
    have hqy : HasDerivAt (fun w => (q_L w).im) dqy u := hq_diff.2.hasDerivAt
    have heqL : dot2 (q_L u - L_real (-s_of_lam u)) ⟨dqx, dqy⟩ =
        -(dot2 (q_L u - L_real (-s_of_lam u)) (dL_real (-s_of_lam u)) * s') := by
      have hconst : ∀ᶠ w in nhds u, ((q_L w).re - (L_real (-s_of_lam w)).re) ^ 2 +
          ((q_L w).im - (L_real (-s_of_lam w)).im) ^ 2 = 1 := by
        filter_upwards [hIoo_nhds] with w hw
        have hbw := hbox_u w hw; have hspw := st_of_lam_spec hbw.1
        have hgw := stage2_global_props (s := -s_of_lam w) (t := -t_of_lam w)
          ⟨by linarith only [hspw.1.2], by linarith only [hspw.1.1]⟩
          ⟨by linarith only [hspw.2.1.2], by linarith only [hspw.2.1.1]⟩
        have hcc := (circleCircleReal_dist (c1 := L_real (-s_of_lam w)) (c2 := N_real (-t_of_lam w)) (flip := true) hgw.1.1 hgw.1.2.le).1
        have hsq : ‖q_L w - L_real (-s_of_lam w)‖ ^ 2 = 1 := by rw [q_L, X_real, hcc]; norm_num
        rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hsq; simpa only [sq] using hsq
      have hd0 : HasDerivAt (fun w => ((q_L w).re - (L_real (-s_of_lam w)).re) ^ 2 +
          ((q_L w).im - (L_real (-s_of_lam w)).im) ^ 2) 0 u :=
        (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq hconst
      have hd1 := (HasDerivAt.pow (hqx.sub hL_d.1) 2).add (HasDerivAt.pow (hqy.sub hL_d.2) 2)
      have huniq := hd1.unique hd0
      unfold dot2; simp only [Complex.sub_re, Complex.sub_im] at huniq ⊢; norm_num at huniq; linarith only [huniq]
    have heqN : dot2 (q_L u - N_real (-t_of_lam u)) ⟨dqx, dqy⟩ =
        -(dot2 (q_L u - N_real (-t_of_lam u)) uME_R * t') := by
      have hconst : ∀ᶠ w in nhds u, ((q_L w).re - (N_real (-t_of_lam w)).re) ^ 2 +
          ((q_L w).im - (N_real (-t_of_lam w)).im) ^ 2 = 1 := by
        filter_upwards [hIoo_nhds] with w hw
        have hbw := hbox_u w hw; have hspw := st_of_lam_spec hbw.1
        have hgw := stage2_global_props (s := -s_of_lam w) (t := -t_of_lam w)
          ⟨by linarith only [hspw.1.2], by linarith only [hspw.1.1]⟩
          ⟨by linarith only [hspw.2.1.2], by linarith only [hspw.2.1.1]⟩
        have hcc := (circleCircleReal_dist (c1 := L_real (-s_of_lam w)) (c2 := N_real (-t_of_lam w)) (flip := true) hgw.1.1 hgw.1.2.le).2
        have hsq : ‖q_L w - N_real (-t_of_lam w)‖ ^ 2 = 1 := by rw [q_L, X_real, hcc]; norm_num
        rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hsq; simpa only [sq] using hsq
      have hd0 : HasDerivAt (fun w => ((q_L w).re - (N_real (-t_of_lam w)).re) ^ 2 +
          ((q_L w).im - (N_real (-t_of_lam w)).im) ^ 2) 0 u :=
        (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq hconst
      have hd1 := (HasDerivAt.pow (hqx.sub hN_d.1) 2).add (HasDerivAt.pow (hqy.sub hN_d.2) 2)
      have huniq := hd1.unique hd0
      unfold dot2; simp only [Complex.sub_re, Complex.sub_im] at huniq ⊢; norm_num at huniq; linarith only [huniq]
    have hdet_ne : cross2 (q_L u - L_real (-s_of_lam u)) (q_L u - N_real (-t_of_lam u)) ≠ 0 := ne_of_lt hg_neg.2.2.2.2.1
    have hdq_eq : dqx = -(dXs_real (-s_of_lam u) (-t_of_lam u)).re * s' - (dXt_real (-s_of_lam u) (-t_of_lam u)).re * t' ∧
        dqy = -(dXs_real (-s_of_lam u) (-t_of_lam u)).im * s' - (dXt_real (-s_of_lam u) (-t_of_lam u)).im * t' := by
      dsimp only [dXs_real, dXt_real, q_L] at *
      unfold cross2 at hdet_ne ⊢; unfold dot2 at heqL heqN ⊢
      constructor
      · field_simp [hdet_ne]; linear_combination (X_real (-s_of_lam u) (-t_of_lam u) - N_real (-t_of_lam u)).im * heqL -
          (X_real (-s_of_lam u) (-t_of_lam u) - L_real (-s_of_lam u)).im * heqN
      · field_simp [hdet_ne]; linear_combination -(X_real (-s_of_lam u) (-t_of_lam u) - N_real (-t_of_lam u)).re * heqL +
          (X_real (-s_of_lam u) (-t_of_lam u) - L_real (-s_of_lam u)).re * heqN
    have hjm := inVec2_X_jac_mvf (inIv_neg hbu.2.2.1) (inIv_neg hbu.2.2.2) hjm0_ok
    have hdqx_in : inIv dqx dqx0 := by
      have h1 := inIv_neg (inIv_add (inIv_mul hjm.2.2.1.1 hs'_in) (inIv_mul hjm.2.2.2.1 ht'_in))
      convert h1 using 1; rw [hdq_eq.1]; ring
    have hdqy_in : inIv dqy dqy0 := by
      have h1 := inIv_neg (inIv_add (inIv_mul hjm.2.2.1.2 hs'_in) (inIv_mul hjm.2.2.2.2 ht'_in))
      convert h1 using 1; rw [hdq_eq.2]; ring
    have hdqx_neg : dqx < 0 := lt_of_le_of_lt hdqx_in.2 (div_neg_of_neg_of_pos (by exact_mod_cast hdqx0_neg) hO)
    have hdqy_neg : dqy < 0 := lt_of_le_of_lt hdqy_in.2 (div_neg_of_neg_of_pos (by exact_mod_cast hdqy0_neg) hO)
    exact ⟨dqx, dqy, hqx, hqy, hdqx_neg, hdqy_neg, hs'_in, ht'_in, heqL, heqN⟩
  have hq_re_anti : StrictAntiOn (fun w => (q_L w).re) (Icc lamA lamB) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc lamA lamB) hq_cont.1 ?_
    intro u hu; rw [interior_Icc] at hu
    obtain ⟨dqx, _, hqx, _, hdqx_neg, _⟩ := hderiv_u u hu
    rw [hqx.deriv]; exact hdqx_neg
  have hq_im_anti : StrictAntiOn (fun w => (q_L w).im) (Icc lamA lamB) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc lamA lamB) hq_cont.2 ?_
    intro u hu; rw [interior_Icc] at hu
    obtain ⟨_, dqy, _, hqy, _, hdqy_neg, _⟩ := hderiv_u u hu
    rw [hqy.deriv]; exact hdqy_neg
  refine ⟨hlamA_01.1, hlamAB, hlamB_01.2, hqa_in, hqb_in, hq_cont.1, hq_cont.2, ?_⟩
  intro u hu
  obtain ⟨dqx, dqy, hqx, hqy, hdqx_neg, hdqy_neg, hs'_in, ht'_in, heqL, heqN⟩ := hderiv_u u hu
  have huI : u ∈ Icc lamA lamB := Ioo_subset_Icc_self hu
  have hbu := hbox_u u huI
  have hq_in_negBox : inVec2 (q_L u) pNegBox := by
    have hre_lo : (q_L lamB).re ≤ (q_L u).re := hq_re_anti.antitoneOn huI ⟨hlamAB.le, le_refl _⟩ hu.2.le
    have hre_hi : (q_L u).re ≤ (q_L lamA).re := hq_re_anti.antitoneOn ⟨le_refl _, hlamAB.le⟩ huI hu.1.le
    have him_lo : (q_L lamB).im ≤ (q_L u).im := hq_im_anti.antitoneOn huI ⟨hlamAB.le, le_refl _⟩ hu.2.le
    have him_hi : (q_L u).im ≤ (q_L lamA).im := hq_im_anti.antitoneOn ⟨le_refl _, hlamAB.le⟩ huI hu.1.le
    have hu1 := ivUnion_bounds qa.1.1 qb.1.1
    have hu2 := ivUnion_bounds qa.1.2 qb.1.2
    unfold inVec2 inIv; dsimp only [pNegBox, v2Hull]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · have h1 : ((ivUnion qa.1.1 qb.1.1).1 : ℝ) / (ONE : ℝ) ≤ (qb.1.1.1 : ℝ) / (ONE : ℝ) := by
        rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast hu1.2.1
      linarith only [h1, hqb_in.1.1, hre_lo]
    · have h1 : (qa.1.1.2 : ℝ) / (ONE : ℝ) ≤ ((ivUnion qa.1.1 qb.1.1).2 : ℝ) / (ONE : ℝ) := by
        rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast hu1.2.2.1
      linarith only [h1, hqa_in.1.2, hre_hi]
    · have h1 : ((ivUnion qa.1.2 qb.1.2).1 : ℝ) / (ONE : ℝ) ≤ (qb.1.2.1 : ℝ) / (ONE : ℝ) := by
        rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast hu2.2.1
      linarith only [h1, hqb_in.2.1, him_lo]
    · have h1 : (qa.1.2.2 : ℝ) / (ONE : ℝ) ≤ ((ivUnion qa.1.2 qb.1.2).2 : ℝ) / (ONE : ℝ) := by
        rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast hu2.2.2.1
      linarith only [h1, hqa_in.2.2, him_hi]
  set s' : ℝ := dot2 (p_lam u - L_real (s_of_lam u)) vXT_R / dot2 (p_lam u - L_real (s_of_lam u)) (dL_real (s_of_lam u))
  set t' : ℝ := dot2 (p_lam u - N_real (t_of_lam u)) vXT_R / dot2 (p_lam u - N_real (t_of_lam u)) uME_R
  set rLmR := q_L u - L_real (-s_of_lam u)
  set rNmR := q_L u - N_real (-t_of_lam u)
  set AmR := dot2 rLmR (dL_real (-s_of_lam u)) * s'
  set BmR := dot2 rNmR uME_R * t'
  have hrLm_in : inVec2 rLmR rLm := inVec2_sub hq_in_negBox (inVec2_L_real (inIv_neg hbu.2.2.1) hlNeg_ok)
  have hrNm_in : inVec2 rNmR rNm := inVec2_sub hq_in_negBox (inVec2_N_real (inIv_neg hbu.2.2.2))
  have hphiM : inIv (-(Real.pi / 6) - (-s_of_lam u)) (ivAdd (ivNeg (ivDivNat PI_IV 6)) sBox) := by
    rw [sub_neg_eq_add]; exact inIv_add (inIv_neg (inIv_divNat pi_in_PI_IV (by decide : 0 < 6))) hbu.2.2.1
  have hsinM := (inIv_cosSin hphiM hcsM_ok).2
  have hdLm_in : inVec2 (dL_real (-s_of_lam u)) dLm :=
    ⟨hsinM, by unfold dL_real; dsimp only; rw [div_eq_mul_one_div]; exact inIv_mul hsinM inv_sqrt3_in_INV_S3_IV⟩
  have hAm_in : inIv AmR Am := inIv_mul (inIv_v2Dot hrLm_in hdLm_in) hs'_in
  have hBm_in : inIv BmR Bm := inIv_mul (inIv_v2Dot hrNm_in inVec2_uME) ht'_in
  have hBm_ne0 : BmR ≠ 0 := by
    rcases hBm_ne with hgt | hlt
    · exact ne_of_gt (lt_of_lt_of_le (div_pos (by exact_mod_cast hgt) hO) hBm_in.1)
    · exact ne_of_lt (lt_of_le_of_lt hBm_in.2 (div_neg_of_neg_of_pos (by exact_mod_cast hlt) hO))
  have hrRat_in : inIv (AmR / BmR) rRat := inIv_div hAm_in hBm_in hBm_ne
  have hslNum_in : inIv ((AmR / BmR) * rNmR.re - rLmR.re) slNum :=
    inIv_sub (inIv_mul hrRat_in hrNm_in.1) hrLm_in.1
  have hslDen_in : inIv (rLmR.im - (AmR / BmR) * rNmR.im) slDen :=
    inIv_sub hrLm_in.2 (inIv_mul hrRat_in hrNm_in.2)
  have hslDen_ne0 : rLmR.im - (AmR / BmR) * rNmR.im ≠ 0 := by
    rcases hslDen_ne with hgt | hlt
    · exact ne_of_gt (lt_of_lt_of_le (div_pos (by exact_mod_cast hgt) hO) hslDen_in.1)
    · exact ne_of_lt (lt_of_le_of_lt hslDen_in.2 (div_neg_of_neg_of_pos (by exact_mod_cast hlt) hO))
  have hslope_eq : dqy / dqx = ((AmR / BmR) * rNmR.re - rLmR.re) / (rLmR.im - (AmR / BmR) * rNmR.im) := by
    have hL' : rLmR.re * dqx + rLmR.im * dqy = -AmR := by simpa [dot2, rLmR, AmR, s'] using heqL
    have hN' : rNmR.re * dqx + rNmR.im * dqy = -BmR := by simpa [dot2, rNmR, BmR, t'] using heqN
    rw [div_eq_div_iff hdqx_neg.ne hslDen_ne0]
    field_simp [hBm_ne0]
    linear_combination BmR * hL' - AmR * hN'
  exact ⟨dqx, dqy, hqx, hqy, hdqx_neg, hdqy_neg, hslope_eq ▸ inIv_div hslNum_in hslDen_in hslDen_ne⟩

lemma evalGammaLPanel_chord_slack {ps : GammaLPanelSpec}
    (hdom : panelInDomain ps = true) (hok : (evalGammaLPanel ps).2 = true)
    {lam : ℝ} (hlam : lam ∈ Icc ((ps.1.1 : ℝ) / (ps.1.2 : ℝ)) ((ps.2.1.1 : ℝ) / (ps.2.1.2 : ℝ))) :
    let res := (evalGammaLPanel ps).1
    let sl := res.1; let qaIv := res.2.1; let qbIv := res.2.2
    let qa := q_L ((ps.1.1 : ℝ) / (ps.1.2 : ℝ))
    let qb := q_L ((ps.2.1.1 : ℝ) / (ps.2.1.2 : ℝ))
    let vsl := divCeil ((sl.2 - sl.1) * (qaIv.1.2 - qbIv.1.1)) / 4 + 2
    inVec2 qa qaIv ∧ inVec2 qb qbIv ∧
    ∃ θ ∈ Icc (0 : ℝ) 1,
      (q_L lam).re = (1 - θ) * qb.re + θ * qa.re ∧
      (1 - θ) * qb.im + θ * qa.im - (vsl : ℝ) / (ONE : ℝ) ≤ (q_L lam).im := by
  have hO := one_pos_R
  have hS := evalGammaLPanel_sound hdom hok
  dsimp only at hS ⊢
  obtain ⟨_, hlamAB, _, hqa_in, hqb_in, hcre, hcim, hder⟩ := hS
  set lamA : ℝ := (ps.1.1 : ℝ) / (ps.1.2 : ℝ)
  set lamB : ℝ := (ps.2.1.1 : ℝ) / (ps.2.1.2 : ℝ)
  set sl := (evalGammaLPanel ps).1.1
  set qaIv := (evalGammaLPanel ps).1.2.1
  set qbIv := (evalGammaLPanel ps).1.2.2
  set qa := q_L lamA; set qb := q_L lamB
  set vsl := divCeil ((sl.2 - sl.1) * (qaIv.1.2 - qbIv.1.1)) / 4 + 2
  have hre_anti : StrictAntiOn (fun w => (q_L w).re) (Icc lamA lamB) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc lamA lamB) hcre ?_
    intro u hu; rw [interior_Icc] at hu
    obtain ⟨dqx, _, hqx, _, hdqx_neg, _⟩ := hder u hu
    rw [hqx.deriv]; exact hdqx_neg
  have hdx_pos : 0 < qa.re - qb.re := sub_pos.mpr (hre_anti ⟨le_refl _, hlamAB.le⟩ ⟨hlamAB.le, le_refl _⟩ hlamAB)
  have hre_lo : qb.re ≤ (q_L lam).re := hre_anti.antitoneOn hlam ⟨hlamAB.le, le_refl _⟩ hlam.2
  have hre_hi : (q_L lam).re ≤ qa.re := hre_anti.antitoneOn ⟨le_refl _, hlamAB.le⟩ hlam hlam.1
  have hcmvt : ∀ {a b : ℝ}, lamA ≤ a → a < b → b ≤ lamB →
      ((sl.1 : ℝ) / (ONE : ℝ)) * ((q_L a).re - (q_L b).re) ≤ (q_L a).im - (q_L b).im ∧
      (q_L a).im - (q_L b).im ≤ ((sl.2 : ℝ) / (ONE : ℝ)) * ((q_L a).re - (q_L b).re) := by
    intro a b ha hab hb
    obtain ⟨c, hc, hce⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
      (f := fun w => (q_L w).re) (f' := fun w => deriv (fun z => (q_L z).re) w)
      (g := fun w => (q_L w).im) (g' := fun w => deriv (fun z => (q_L z).im) w)
      hab
      (hcre.mono (Icc_subset_Icc ha hb))
      (fun u hu => let ⟨_, _, hqx, _, _⟩ := hder u ⟨lt_of_le_of_lt ha hu.1, lt_of_lt_of_le hu.2 hb⟩; hqx.deriv ▸ hqx)
      (hcim.mono (Icc_subset_Icc ha hb))
      (fun u hu => let ⟨_, _, _, hqy, _⟩ := hder u ⟨lt_of_le_of_lt ha hu.1, lt_of_lt_of_le hu.2 hb⟩; hqy.deriv ▸ hqy)
    have hc_in : c ∈ Ioo lamA lamB := ⟨lt_of_le_of_lt ha hc.1, lt_of_lt_of_le hc.2 hb⟩
    obtain ⟨dqx, dqy, hqx, hqy, hdqx_neg, _, hsl_c⟩ := hder c hc_in
    rw [hqx.deriv, hqy.deriv] at hce
    have hdab : 0 < (q_L a).re - (q_L b).re :=
      sub_pos.mpr (hre_anti ⟨ha, le_trans hab.le hb⟩ ⟨le_trans ha hab.le, hb⟩ hab)
    have hslope_eq : ((q_L a).im - (q_L b).im) / ((q_L a).re - (q_L b).re) = dqy / dqx := by
      rw [div_eq_div_iff hdab.ne' hdqx_neg.ne]; linarith only [hce]
    constructor
    · have h1 := hsl_c.1; rw [← hslope_eq, le_div_iff₀ hdab] at h1; exact h1
    · have h2 := hsl_c.2; rw [← hslope_eq, div_le_iff₀ hdab] at h2; exact h2
  have hmid_in : (lamA + lamB) / 2 ∈ Ioo lamA lamB := ⟨by linarith only [hlamAB], by linarith only [hlamAB]⟩
  obtain ⟨_, _, _, _, _, _, hsl_mid⟩ := hder ((lamA + lamB) / 2) hmid_in
  have hsl_le : sl.1 ≤ sl.2 := inIv_le hsl_mid
  have hdx_le_iv : qa.re - qb.re ≤ ((qaIv.1.2 - qbIv.1.1 : Int) : ℝ) / (ONE : ℝ) := by
    rw [Int.cast_sub, sub_div]; linarith only [hqa_in.1.2, hqb_in.1.1]
  have hdm_le : ((sl.2 : ℝ) / (ONE : ℝ) - (sl.1 : ℝ) / (ONE : ℝ)) * (qa.re - qb.re) / 4 ≤ (vsl : ℝ) / (ONE : ℝ) := by
    have hdm_nn : 0 ≤ ((sl.2 - sl.1 : Int) : ℝ) / (ONE : ℝ) :=
      div_nonneg (by exact_mod_cast (show (0 : Int) ≤ sl.2 - sl.1 by omega)) hO.le
    have h1 : ((sl.2 : ℝ) / (ONE : ℝ) - (sl.1 : ℝ) / (ONE : ℝ)) * (qa.re - qb.re) ≤
        (((sl.2 - sl.1 : Int) : ℝ) / (ONE : ℝ)) * (((qaIv.1.2 - qbIv.1.1 : Int) : ℝ) / (ONE : ℝ)) := by
      rw [show (sl.2 : ℝ) / (ONE : ℝ) - (sl.1 : ℝ) / (ONE : ℝ) = ((sl.2 - sl.1 : Int) : ℝ) / (ONE : ℝ) by push_cast; ring]
      exact mul_le_mul_of_nonneg_left hdx_le_iv hdm_nn
    have h2 : (((sl.2 - sl.1 : Int) : ℝ) / (ONE : ℝ)) * (((qaIv.1.2 - qbIv.1.1 : Int) : ℝ) / (ONE : ℝ)) ≤
        ((divCeil ((sl.2 - sl.1) * (qaIv.1.2 - qbIv.1.1)) : Int) : ℝ) / (ONE : ℝ) := by
      have hc := le_divCeil ((sl.2 - sl.1) * (qaIv.1.2 - qbIv.1.1))
      rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hO hO) hO]
      push_cast at hc ⊢; nlinarith only [hc, hO]
    have h3 : ((divCeil ((sl.2 - sl.1) * (qaIv.1.2 - qbIv.1.1)) : Int) : ℝ) / 4 ≤ (vsl : ℝ) := by
      set k := divCeil ((sl.2 - sl.1) * (qaIv.1.2 - qbIv.1.1))
      have hk : k ≤ 4 * (k / 4 + 2) := by omega
      have hkR : (k : ℝ) ≤ 4 * ((k / 4 + 2 : Int) : ℝ) := by exact_mod_cast hk
      dsimp only [vsl]; linarith only [hkR]
    have h4 : (((divCeil ((sl.2 - sl.1) * (qaIv.1.2 - qbIv.1.1)) : Int) : ℝ) / (ONE : ℝ)) / 4 ≤ (vsl : ℝ) / (ONE : ℝ) := by
      rw [div_right_comm]; exact (div_le_div_iff_of_pos_right hO).mpr h3
    linarith only [h1, h2, h4]
  set θ : ℝ := ((q_L lam).re - qb.re) / (qa.re - qb.re)
  have hθ : θ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith only [hre_lo]) hdx_pos.le,
     (div_le_one hdx_pos).mpr (by linarith only [hre_hi])⟩
  have hθ_re : (q_L lam).re = (1 - θ) * qb.re + θ * qa.re := by
    dsimp only [θ]; field_simp [hdx_pos.ne']; ring
  refine ⟨hqa_in, hqb_in, θ, hθ, hθ_re, ?_⟩
  have h1 : (q_L lam).im - qa.im ≥ -((sl.2 : ℝ) / (ONE : ℝ)) * (qa.re - (q_L lam).re) := by
    rcases eq_or_lt_of_le hlam.1 with rfl | hlt
    · simp [qa]
    · have := (hcmvt (le_refl lamA) hlt hlam.2).2; linarith only [this]
  have h2 : (q_L lam).im - qb.im ≥ ((sl.1 : ℝ) / (ONE : ℝ)) * ((q_L lam).re - qb.re) := by
    rcases eq_or_lt_of_le hlam.2 with rfl | hlt
    · simp [qb]
    · have := (hcmvt hlam.1 hlt (le_refl lamB)).1; linarith only [this]
  have hqa_diff : qa.re - (q_L lam).re = (1 - θ) * (qa.re - qb.re) := by rw [hθ_re]; ring
  have hqb_diff : (q_L lam).re - qb.re = θ * (qa.re - qb.re) := by rw [hθ_re]; ring
  have hcomb : (q_L lam).im - ((1 - θ) * qb.im + θ * qa.im) ≥
      -(θ * (1 - θ)) * (((sl.2 : ℝ) / (ONE : ℝ) - (sl.1 : ℝ) / (ONE : ℝ)) * (qa.re - qb.re)) := by
    rw [hqa_diff] at h1; rw [hqb_diff] at h2
    have hm1 := mul_le_mul_of_nonneg_left h1 hθ.1
    have hm2 := mul_le_mul_of_nonneg_left h2 (by linarith only [hθ.2] : 0 ≤ 1 - θ)
    linarith only [hm1, hm2]
  have h4th : θ * (1 - θ) ≤ 1 / 4 := by nlinarith only [sq_nonneg (2 * θ - 1)]
  have hdm_dx_nn : 0 ≤ ((sl.2 : ℝ) / (ONE : ℝ) - (sl.1 : ℝ) / (ONE : ℝ)) * (qa.re - qb.re) :=
    mul_nonneg (by rw [← sub_div]; exact div_nonneg (by exact_mod_cast (show (0 : Int) ≤ sl.2 - sl.1 by omega)) hO.le) hdx_pos.le
  nlinarith only [hcomb, h4th, hdm_dx_nn, hdm_le]

lemma evalGammaLPanel_tent_roof {ps : GammaLPanelSpec} {p : ExactPlane}
    (hdom : panelInDomain ps = true) (hok : (evalGammaLPanel ps).2 = true)
    (hny : p.2.1 > 0)
    (hpan :
      let pan := (evalGammaLPanel ps).1
      let sl := pan.1; let qa := pan.2.1; let qb := pan.2.2
      let nx := p.1; let ny := p.2.1; let d := p.2.2
      let mIv := ivDiv (-nx, -nx) (ny, ny)
      let uPt : Vec2Iv := ((nx, nx), (ny, ny))
      let da := (v2Dot uPt qa).2; let db := (v2Dot uPt qb).2
      (if sl.2 ≤ mIv.1 then decide (db ≤ d)
       else if sl.1 ≥ mIv.2 then decide (da ≤ d)
       else
         let dx := qa.1.2 - qb.1.1
         let dmA := if mIv.2 > sl.1 then mIv.2 - sl.1 else 0
         let dmB := if sl.2 > mIv.1 then sl.2 - mIv.1 else 0
         let A := divCeil (divCeil (ny * dmA) * dx)
         let Bv := divCeil (divCeil (ny * dmB) * dx)
         let val := if A + Bv == 0 then (if da ≥ db then da else db)
                    else divCeilNat (Bv * da + A * db + A * Bv) (A + Bv).natAbs
         decide (val ≤ d)) = true)
    {lam : ℝ} (hlam : lam ∈ Icc ((ps.1.1 : ℝ) / (ps.1.2 : ℝ)) ((ps.2.1.1 : ℝ) / (ps.2.1.2 : ℝ))) :
    dot2 (planeVec p) (q_L lam) ≤ planeOff p := by
  have hO := one_pos_R
  have hS := evalGammaLPanel_sound hdom hok
  dsimp only at hS hpan
  obtain ⟨_, hlamAB, _, hqa_in, hqb_in, hcre, hcim, hder⟩ := hS
  set lamA : ℝ := (ps.1.1 : ℝ) / (ps.1.2 : ℝ)
  set lamB : ℝ := (ps.2.1.1 : ℝ) / (ps.2.1.2 : ℝ)
  set sl := (evalGammaLPanel ps).1.1
  set qaIv := (evalGammaLPanel ps).1.2.1
  set qbIv := (evalGammaLPanel ps).1.2.2
  set nx := p.1; set ny := p.2.1; set d := p.2.2
  set mIv := ivDiv (-nx, -nx) (ny, ny)
  set uPt : Vec2Iv := ((nx, nx), (ny, ny))
  set da := (v2Dot uPt qaIv).2; set db := (v2Dot uPt qbIv).2
  set g : ℝ → ℝ := fun w => dot2 (planeVec p) (q_L w)
  have hnyR : (0 : ℝ) < (ny : ℝ) / (ONE : ℝ) := div_pos (by exact_mod_cast hny) hO
  have hm_in : inIv (-((nx : ℝ) / (ONE : ℝ)) / ((ny : ℝ) / (ONE : ℝ))) mIv :=
    inIv_div (inIv_neg (planeVec_inVec2 p).1) (planeVec_inVec2 p).2 (Or.inl hny)
  set mp : ℝ := -((nx : ℝ) / (ONE : ℝ)) / ((ny : ℝ) / (ONE : ℝ))
  have hg_cont : ContinuousOn g (Icc lamA lamB) := by
    have heq : g = fun w => ((nx : ℝ) / (ONE : ℝ)) * (q_L w).re + ((ny : ℝ) / (ONE : ℝ)) * (q_L w).im := by
      funext w; rfl
    rw [heq]; exact (continuousOn_const.mul hcre).add (continuousOn_const.mul hcim)
  have hg_da : g lamA ≤ (da : ℝ) / (ONE : ℝ) := (inIv_v2Dot (planeVec_inVec2 p) hqa_in).2
  have hg_db : g lamB ≤ (db : ℝ) / (ONE : ℝ) := (inIv_v2Dot (planeVec_inVec2 p) hqb_in).2
  have hre_anti : StrictAntiOn (fun w => (q_L w).re) (Icc lamA lamB) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc lamA lamB) hcre ?_
    intro u hu; rw [interior_Icc] at hu
    obtain ⟨dqx, _, hqx, _, hdqx_neg, _⟩ := hder u hu; rw [hqx.deriv]; exact hdqx_neg
  have hcmvt : ∀ {a b : ℝ}, lamA ≤ a → a < b → b ≤ lamB →
      ((sl.1 : ℝ) / (ONE : ℝ)) * ((q_L a).re - (q_L b).re) ≤ (q_L a).im - (q_L b).im ∧
      (q_L a).im - (q_L b).im ≤ ((sl.2 : ℝ) / (ONE : ℝ)) * ((q_L a).re - (q_L b).re) := by
    intro a b ha hab hb
    obtain ⟨c, hc, hce⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
      (f := fun w => (q_L w).re) (f' := fun w => deriv (fun z => (q_L z).re) w)
      (g := fun w => (q_L w).im) (g' := fun w => deriv (fun z => (q_L z).im) w)
      hab (hcre.mono (Icc_subset_Icc ha hb))
      (fun u hu => let ⟨_, _, hqx, _, _⟩ := hder u ⟨lt_of_le_of_lt ha hu.1, lt_of_lt_of_le hu.2 hb⟩; hqx.deriv ▸ hqx)
      (hcim.mono (Icc_subset_Icc ha hb))
      (fun u hu => let ⟨_, _, _, hqy, _⟩ := hder u ⟨lt_of_le_of_lt ha hu.1, lt_of_lt_of_le hu.2 hb⟩; hqy.deriv ▸ hqy)
    obtain ⟨dqx, dqy, hqx, hqy, hdqx_neg, _, hsl_c⟩ := hder c ⟨lt_of_le_of_lt ha hc.1, lt_of_lt_of_le hc.2 hb⟩
    rw [hqx.deriv, hqy.deriv] at hce
    have hdab : 0 < (q_L a).re - (q_L b).re :=
      sub_pos.mpr (hre_anti ⟨ha, le_trans hab.le hb⟩ ⟨le_trans ha hab.le, hb⟩ hab)
    have hslope_eq : ((q_L a).im - (q_L b).im) / ((q_L a).re - (q_L b).re) = dqy / dqx := by
      rw [div_eq_div_iff hdab.ne' hdqx_neg.ne]; linarith only [hce]
    exact ⟨by have h1 := hsl_c.1; rw [← hslope_eq, le_div_iff₀ hdab] at h1; exact h1,
           by have h2 := hsl_c.2; rw [← hslope_eq, div_le_iff₀ hdab] at h2; exact h2⟩
  have hnx_eq : (nx : ℝ) / (ONE : ℝ) = -(((ny : ℝ) / (ONE : ℝ)) * mp) := by
    dsimp only [mp]; field_simp [hnyR.ne']
  have hg_diff : ∀ a b : ℝ, g b - g a =
      ((ny : ℝ) / (ONE : ℝ)) * (mp * ((q_L a).re - (q_L b).re) - ((q_L a).im - (q_L b).im)) := by
    intro a b; dsimp only [g, dot2, planeVec]; rw [hnx_eq]; ring
  by_cases hc1 : sl.2 ≤ mIv.1
  · simp only [hc1, ↓reduceIte, decide_eq_true_eq] at hpan
    have hle : g lam ≤ g lamB := by
      rcases eq_or_lt_of_le hlam.2 with rfl | hlt
      · exact le_refl _
      · have h1 := (hcmvt hlam.1 hlt (le_refl lamB)).2
        have hdx : 0 < (q_L lam).re - (q_L lamB).re :=
          sub_pos.mpr (hre_anti hlam ⟨hlamAB.le, le_refl _⟩ hlt)
        have hsm : (sl.2 : ℝ) / (ONE : ℝ) ≤ mp :=
          le_trans (by rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast hc1) hm_in.1
        have h2 := hg_diff lam lamB
        have h3 : 0 ≤ mp * ((q_L lam).re - (q_L lamB).re) - ((q_L lam).im - (q_L lamB).im) := by
          nlinarith only [h1, hdx, hsm]
        have h4 := mul_nonneg hnyR.le h3
        linarith only [h2, h4]
    have hdR : (db : ℝ) / (ONE : ℝ) ≤ planeOff p := by
      unfold planeOff; rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast hpan
    linarith only [hle, hg_db, hdR]
  · simp only [hc1, ↓reduceIte] at hpan
    by_cases hc2 : sl.1 ≥ mIv.2
    · simp only [hc2, ↓reduceIte, decide_eq_true_eq] at hpan
      have hle : g lam ≤ g lamA := by
        rcases eq_or_lt_of_le hlam.1 with rfl | hlt
        · exact le_refl _
        · have h1 := (hcmvt (le_refl lamA) hlt hlam.2).1
          have hdx : 0 < (q_L lamA).re - (q_L lam).re :=
            sub_pos.mpr (hre_anti ⟨le_refl _, hlamAB.le⟩ hlam hlt)
          have hsm : mp ≤ (sl.1 : ℝ) / (ONE : ℝ) :=
            le_trans hm_in.2 (by rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast hc2)
          have h2 := hg_diff lamA lam
          have h3 : mp * ((q_L lamA).re - (q_L lam).re) - ((q_L lamA).im - (q_L lam).im) ≤ 0 := by
            nlinarith only [h1, hdx, hsm]
          have h4 := mul_nonpos_of_nonneg_of_nonpos hnyR.le h3
          linarith only [h2, h4]
      have hdR : (da : ℝ) / (ONE : ℝ) ≤ planeOff p := by
        unfold planeOff; rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast hpan
      linarith only [hle, hg_da, hdR]
    · simp only [hc2, ↓reduceIte] at hpan
      set dx := qaIv.1.2 - qbIv.1.1
      set dmA := if mIv.2 > sl.1 then mIv.2 - sl.1 else 0
      set dmB := if sl.2 > mIv.1 then sl.2 - mIv.1 else 0
      set A := divCeil (divCeil (ny * dmA) * dx)
      set Bv := divCeil (divCeil (ny * dmB) * dx)
      have hdx_pos : 0 < (q_L lamA).re - (q_L lamB).re :=
        sub_pos.mpr (hre_anti ⟨le_refl _, hlamAB.le⟩ ⟨hlamAB.le, le_refl _⟩ hlamAB)
      have hdx_le : (q_L lamA).re - (q_L lamB).re ≤ (dx : ℝ) / (ONE : ℝ) := by
        dsimp only [dx]; rw [Int.cast_sub, sub_div]; linarith only [hqa_in.1.2, hqb_in.1.1]
      have hdx_nn : (0 : Int) ≤ dx := by
        have h1 : (0 : ℝ) < (dx : ℝ) / (ONE : ℝ) := lt_of_lt_of_le hdx_pos hdx_le
        have h2 : (0 : ℝ) < (dx : ℝ) := (div_pos_iff_of_pos_right hO).mp h1
        exact_mod_cast h2.le
      have hdmA_nn : (0 : Int) ≤ dmA := by dsimp only [dmA]; split_ifs <;> omega
      have hdmB_nn : (0 : Int) ≤ dmB := by dsimp only [dmB]; split_ifs <;> omega
      have hA_nn : (0 : Int) ≤ A := by
        have h1 : 0 ≤ ny * dmA := mul_nonneg hny.le hdmA_nn
        have h2 : (0 : ℝ) ≤ ((divCeil (ny * dmA) : Int) : ℝ) * (ONE : ℝ) :=
          le_trans (by exact_mod_cast h1) (le_divCeil (ny * dmA))
        have h3 : (0 : Int) ≤ divCeil (ny * dmA) := by
          exact_mod_cast (nonneg_of_mul_nonneg_left h2 hO)
        have h4 : 0 ≤ divCeil (ny * dmA) * dx := mul_nonneg h3 hdx_nn
        have h5 : (0 : ℝ) ≤ (A : ℝ) * (ONE : ℝ) := le_trans (by exact_mod_cast h4) (le_divCeil _)
        exact_mod_cast (nonneg_of_mul_nonneg_left h5 hO)
      have hB_nn : (0 : Int) ≤ Bv := by
        have h1 : 0 ≤ ny * dmB := mul_nonneg hny.le hdmB_nn
        have h2 : (0 : ℝ) ≤ ((divCeil (ny * dmB) : Int) : ℝ) * (ONE : ℝ) :=
          le_trans (by exact_mod_cast h1) (le_divCeil (ny * dmB))
        have h3 : (0 : Int) ≤ divCeil (ny * dmB) := by
          exact_mod_cast (nonneg_of_mul_nonneg_left h2 hO)
        have h4 : 0 ≤ divCeil (ny * dmB) * dx := mul_nonneg h3 hdx_nn
        have h5 : (0 : ℝ) ≤ (Bv : ℝ) * (ONE : ℝ) := le_trans (by exact_mod_cast h4) (le_divCeil _)
        exact_mod_cast (nonneg_of_mul_nonneg_left h5 hO)
      have hA_bound : ((ny : ℝ) / (ONE : ℝ)) * ((dmA : ℝ) / (ONE : ℝ)) * ((q_L lamA).re - (q_L lamB).re) ≤ (A : ℝ) / (ONE : ℝ) := by
        have h1 : ((ny : ℝ) / (ONE : ℝ)) * ((dmA : ℝ) / (ONE : ℝ)) ≤ ((divCeil (ny * dmA) : Int) : ℝ) / (ONE : ℝ) := by
          rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hO hO) hO]
          have := le_divCeil (ny * dmA); push_cast at this ⊢; nlinarith only [this, hO]
        have h2 : (((divCeil (ny * dmA) : Int) : ℝ) / (ONE : ℝ)) * ((dx : ℝ) / (ONE : ℝ)) ≤ (A : ℝ) / (ONE : ℝ) := by
          rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hO hO) hO]
          have := le_divCeil (divCeil (ny * dmA) * dx); push_cast at this ⊢; nlinarith only [this, hO]
        have hnydm_nn : 0 ≤ ((ny : ℝ) / (ONE : ℝ)) * ((dmA : ℝ) / (ONE : ℝ)) :=
          mul_nonneg hnyR.le (div_nonneg (by exact_mod_cast hdmA_nn) hO.le)
        nlinarith only [h1, h2, hdx_pos, hdx_le, hnydm_nn]
      have hB_bound : ((ny : ℝ) / (ONE : ℝ)) * ((dmB : ℝ) / (ONE : ℝ)) * ((q_L lamA).re - (q_L lamB).re) ≤ (Bv : ℝ) / (ONE : ℝ) := by
        have h1 : ((ny : ℝ) / (ONE : ℝ)) * ((dmB : ℝ) / (ONE : ℝ)) ≤ ((divCeil (ny * dmB) : Int) : ℝ) / (ONE : ℝ) := by
          rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hO hO) hO]
          have := le_divCeil (ny * dmB); push_cast at this ⊢; nlinarith only [this, hO]
        have h2 : (((divCeil (ny * dmB) : Int) : ℝ) / (ONE : ℝ)) * ((dx : ℝ) / (ONE : ℝ)) ≤ (Bv : ℝ) / (ONE : ℝ) := by
          rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hO hO) hO]
          have := le_divCeil (divCeil (ny * dmB) * dx); push_cast at this ⊢; nlinarith only [this, hO]
        have hnydm_nn : 0 ≤ ((ny : ℝ) / (ONE : ℝ)) * ((dmB : ℝ) / (ONE : ℝ)) :=
          mul_nonneg hnyR.le (div_nonneg (by exact_mod_cast hdmB_nn) hO.le)
        nlinarith only [h1, h2, hdx_pos, hdx_le, hnydm_nn]
      set θ : ℝ := ((q_L lam).re - (q_L lamB).re) / ((q_L lamA).re - (q_L lamB).re)
      have hre_lo : (q_L lamB).re ≤ (q_L lam).re := hre_anti.antitoneOn hlam ⟨hlamAB.le, le_refl _⟩ hlam.2
      have hre_hi : (q_L lam).re ≤ (q_L lamA).re := hre_anti.antitoneOn ⟨le_refl _, hlamAB.le⟩ hlam hlam.1
      have hθ : θ ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith only [hre_lo]) hdx_pos.le,
         (div_le_one hdx_pos).mpr (by linarith only [hre_hi])⟩
      have h1mθ : (q_L lamA).re - (q_L lam).re = (1 - θ) * ((q_L lamA).re - (q_L lamB).re) := by
        dsimp only [θ]; field_simp [hdx_pos.ne']; ring
      have hθd : (q_L lam).re - (q_L lamB).re = θ * ((q_L lamA).re - (q_L lamB).re) := by
        dsimp only [θ]; field_simp [hdx_pos.ne']
      have hmp_sub_sl1 : mp - (sl.1 : ℝ) / (ONE : ℝ) ≤ (dmA : ℝ) / (ONE : ℝ) := by
        have hle : mIv.2 - sl.1 ≤ dmA := by dsimp only [dmA]; split_ifs <;> omega
        have hR : ((mIv.2 - sl.1 : Int) : ℝ) / (ONE : ℝ) ≤ (dmA : ℝ) / (ONE : ℝ) := by
          rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast hle
        rw [Int.cast_sub, sub_div] at hR; linarith only [hm_in.2, hR]
      have hsl2_sub_mp : (sl.2 : ℝ) / (ONE : ℝ) - mp ≤ (dmB : ℝ) / (ONE : ℝ) := by
        have hle : sl.2 - mIv.1 ≤ dmB := by dsimp only [dmB]; split_ifs <;> omega
        have hR : ((sl.2 - mIv.1 : Int) : ℝ) / (ONE : ℝ) ≤ (dmB : ℝ) / (ONE : ℝ) := by
          rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast hle
        rw [Int.cast_sub, sub_div] at hR; linarith only [hm_in.1, hR]
      have hboundA : g lam ≤ (da : ℝ) / (ONE : ℝ) + (1 - θ) * ((A : ℝ) / (ONE : ℝ)) := by
        have hstep : g lam - g lamA ≤ (1 - θ) * ((A : ℝ) / (ONE : ℝ)) := by
          rcases eq_or_lt_of_le hlam.1 with rfl | hlt
          · have hA_R : (0 : ℝ) ≤ (A : ℝ) / (ONE : ℝ) := div_nonneg (by exact_mod_cast hA_nn) hO.le
            nlinarith only [hθ.2, hA_R]
          · have h1 := (hcmvt (le_refl lamA) hlt hlam.2).1
            have h2 := hg_diff lamA lam
            have hdx1 : 0 ≤ (q_L lamA).re - (q_L lam).re := by linarith only [hre_hi]
            have h3 : g lam - g lamA ≤ ((ny : ℝ) / (ONE : ℝ)) * ((dmA : ℝ) / (ONE : ℝ)) * ((q_L lamA).re - (q_L lam).re) := by
              have hbr : mp * ((q_L lamA).re - (q_L lam).re) - ((q_L lamA).im - (q_L lam).im) ≤
                  ((dmA : ℝ) / (ONE : ℝ)) * ((q_L lamA).re - (q_L lam).re) := by
                nlinarith only [h1, hmp_sub_sl1, hdx1]
              have hm := mul_le_mul_of_nonneg_left hbr hnyR.le
              linarith only [h2, hm]
            rw [h1mθ] at h3
            nlinarith only [h3, hA_bound, hθ.2]
        linarith only [hstep, hg_da]
      have hboundB : g lam ≤ (db : ℝ) / (ONE : ℝ) + θ * ((Bv : ℝ) / (ONE : ℝ)) := by
        have hstep : g lam - g lamB ≤ θ * ((Bv : ℝ) / (ONE : ℝ)) := by
          rcases eq_or_lt_of_le hlam.2 with rfl | hlt
          · have hB_R : (0 : ℝ) ≤ (Bv : ℝ) / (ONE : ℝ) := div_nonneg (by exact_mod_cast hB_nn) hO.le
            nlinarith only [hθ.1, hB_R]
          · have h1 := (hcmvt hlam.1 hlt (le_refl lamB)).2
            have h2 := hg_diff lam lamB
            have hdx2 : 0 ≤ (q_L lam).re - (q_L lamB).re := by linarith only [hre_lo]
            have h3 : g lam - g lamB ≤ ((ny : ℝ) / (ONE : ℝ)) * ((dmB : ℝ) / (ONE : ℝ)) * ((q_L lam).re - (q_L lamB).re) := by
              have hbr : ((q_L lam).im - (q_L lamB).im) - mp * ((q_L lam).re - (q_L lamB).re) ≤
                  ((dmB : ℝ) / (ONE : ℝ)) * ((q_L lam).re - (q_L lamB).re) := by
                nlinarith only [h1, hsl2_sub_mp, hdx2]
              have hm := mul_le_mul_of_nonneg_left hbr hnyR.le
              linarith only [h2, hm]
            rw [hθd] at h3
            nlinarith only [h3, hB_bound, hθ.1]
        linarith only [hstep, hg_db]
      by_cases hAB0 : A + Bv = 0
      · have hAB_beq : (A + Bv == 0) = true := beq_iff_eq.mpr hAB0
        simp only [hAB_beq, ↓reduceIte, decide_eq_true_eq] at hpan
        have hA0 : A = 0 := by omega
        have hB0 : Bv = 0 := by omega
        rw [hA0] at hboundA; rw [hB0] at hboundB; simp at hboundA hboundB
        by_cases hda_ge : da ≥ db
        · simp only [hda_ge, ↓reduceIte] at hpan
          have hR : (da : ℝ) / (ONE : ℝ) ≤ planeOff p := by unfold planeOff; rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast hpan
          linarith only [hboundA, hR]
        · simp only [hda_ge, ↓reduceIte] at hpan
          have hR : (db : ℝ) / (ONE : ℝ) ≤ planeOff p := by unfold planeOff; rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast hpan
          linarith only [hboundB, hR]
      · have hAB_pos : 0 < A + Bv := by omega
        have hAB_beq : (A + Bv == 0) = false := beq_false_of_ne hAB0
        simp only [hAB_beq, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hpan
        have hnat_pos : 0 < (A + Bv).natAbs := by omega
        have hnat_eq : ((A + Bv).natAbs : Int) = A + Bv := Int.natAbs_of_nonneg hAB_pos.le
        have hcomb : ((A + Bv : Int) : ℝ) * g lam ≤
            (((Bv * da + A * db + A * Bv : Int) : ℝ)) / (ONE : ℝ) := by
          have hAR : (0 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_nn
          have hBR : (0 : ℝ) ≤ (Bv : ℝ) := by exact_mod_cast hB_nn
          have hm1 := mul_le_mul_of_nonneg_left hboundA hBR
          have hm2 := mul_le_mul_of_nonneg_left hboundB hAR
          have hsum : ((Bv : ℝ) + (A : ℝ)) * g lam ≤
              ((Bv : ℝ) * (da : ℝ) + (A : ℝ) * (db : ℝ) + (A : ℝ) * (Bv : ℝ)) / (ONE : ℝ) := by
            have h1 : (Bv : ℝ) * ((da : ℝ) / (ONE : ℝ) + (1 - θ) * ((A : ℝ) / (ONE : ℝ))) +
                (A : ℝ) * ((db : ℝ) / (ONE : ℝ) + θ * ((Bv : ℝ) / (ONE : ℝ))) =
                ((Bv : ℝ) * (da : ℝ) + (A : ℝ) * (db : ℝ) + (A : ℝ) * (Bv : ℝ)) / (ONE : ℝ) := by
              field_simp [hO.ne']; ring
            linarith only [hm1, hm2, h1]
          push_cast; linarith only [hsum]
        have hceil := le_divCeilNat (Bv * da + A * db + A * Bv) hnat_pos
        have hnatR : ((A + Bv).natAbs : ℝ) = ((A + Bv : Int) : ℝ) := by rw [← Int.cast_natCast, hnat_eq]
        have hceilR : ((Bv * da + A * db + A * Bv : Int) : ℝ) ≤
            ((divCeilNat (Bv * da + A * db + A * Bv) (A + Bv).natAbs : Int) : ℝ) * ((A + Bv : Int) : ℝ) := by
          rw [← hnatR]; exact hceil
        have hAB_R : (0 : ℝ) < ((A + Bv : Int) : ℝ) := by exact_mod_cast hAB_pos
        have hdR : ((divCeilNat (Bv * da + A * db + A * Bv) (A + Bv).natAbs : Int) : ℝ) / (ONE : ℝ) ≤ planeOff p := by
          unfold planeOff; rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast hpan
        have h1 : ((A + Bv : Int) : ℝ) * g lam ≤
            ((divCeilNat (Bv * da + A * db + A * Bv) (A + Bv).natAbs : Int) : ℝ) / (ONE : ℝ) * ((A + Bv : Int) : ℝ) := by
          have h2 : (((Bv * da + A * db + A * Bv : Int) : ℝ)) / (ONE : ℝ) ≤
              (((divCeilNat (Bv * da + A * db + A * Bv) (A + Bv).natAbs : Int) : ℝ) * ((A + Bv : Int) : ℝ)) / (ONE : ℝ) :=
            (div_le_div_iff_of_pos_right hO).mpr hceilR
          rw [mul_div_right_comm] at h2; linarith only [hcomb, h2]
        nlinarith only [h1, hAB_R, hdR]

private lemma checkRatEq_div_eq {a b : RatPair} (h : checkRatEq a b = true) :
    (a.1 : ℝ) / (a.2 : ℝ) = (b.1 : ℝ) / (b.2 : ℝ) := by
  have hs := checkRatEq_sound h
  have hpi : Real.pi / 180 ≠ 0 := div_ne_zero Real.pi_ne_zero (by norm_num)
  have hdeg := hs.2.2; unfold degToRad at hdeg
  exact mul_right_cancel₀ hpi hdeg

lemma checkGammaLPanelsTiling_cover {panels : List GammaLPanelSpec}
    (htile : checkGammaLPanelsTiling panels = true)
    (hdom : ∀ ps ∈ panels, panelInDomain ps = true)
    {lam : ℝ} (hlo : (lamQLIv.1 : ℝ) / (ONE : ℝ) ≤ lam) (hhi : lam ≤ 1) :
    ∃ ps ∈ panels, lam ∈ Icc ((ps.1.1 : ℝ) / (ps.1.2 : ℝ)) ((ps.2.1.1 : ℝ) / (ps.2.1.2 : ℝ)) := by
  have hO := one_pos_R
  cases panels with
  | nil => simp [checkGammaLPanelsTiling] at htile
  | cons p0 rest =>
    unfold checkGammaLPanelsTiling at htile
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at htile
    obtain ⟨⟨hp0_ne, hr0_le⟩, hgo⟩ := htile
    have hp0_pos : 0 < p0.1.2 := Nat.pos_of_ne_zero hp0_ne
    have hlam0_le : (p0.1.1 : ℝ) / (p0.1.2 : ℝ) ≤ lam := by
      have hin := inIv_rat p0.1.1 hp0_pos
      have hR : ((ivRat p0.1.1 p0.1.2).2 : ℝ) / (ONE : ℝ) ≤ (lamQLIv.1 : ℝ) / (ONE : ℝ) := by
        rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast hr0_le
      linarith only [hin.2, hR, hlo]
    have hrec : ∀ (prevB : RatPair) (l : List GammaLPanelSpec),
        checkGammaLPanelsTiling.go prevB l = true →
        (prevB.1 : ℝ) / (prevB.2 : ℝ) < lam →
        ∃ ps ∈ l, lam ∈ Icc ((ps.1.1 : ℝ) / (ps.1.2 : ℝ)) ((ps.2.1.1 : ℝ) / (ps.2.1.2 : ℝ)) := by
      intro prevB l
      induction l generalizing prevB with
      | nil =>
        intro hgo_nil hgt
        unfold checkGammaLPanelsTiling.go at hgo_nil
        have h1 : (prevB.1 : ℝ) / (prevB.2 : ℝ) = 1 := by simpa using checkRatEq_div_eq hgo_nil
        linarith only [h1, hgt, hhi]
      | cons pn tl ih =>
        intro hgo_c hgt
        unfold checkGammaLPanelsTiling.go at hgo_c
        simp only [Bool.and_eq_true] at hgo_c
        have heq_prev : (prevB.1 : ℝ) / (prevB.2 : ℝ) = (pn.1.1 : ℝ) / (pn.1.2 : ℝ) :=
          checkRatEq_div_eq hgo_c.1
        by_cases hle : lam ≤ (pn.2.1.1 : ℝ) / (pn.2.1.2 : ℝ)
        · exact ⟨pn, List.mem_cons_self .., ⟨by linarith only [heq_prev, hgt], hle⟩⟩
        · push Not at hle
          obtain ⟨ps, hps, hmem⟩ := ih pn.2.1 hgo_c.2 hle
          exact ⟨ps, List.mem_cons_of_mem _ hps, hmem⟩
    by_cases hle0 : lam ≤ (p0.2.1.1 : ℝ) / (p0.2.1.2 : ℝ)
    · exact ⟨p0, List.mem_cons_self .., ⟨hlam0_le, hle0⟩⟩
    · push Not at hle0
      obtain ⟨ps, hps, hmem⟩ := hrec p0.2.1 rest hgo hle0
      exact ⟨ps, List.mem_cons_of_mem _ hps, hmem⟩


private def s5_pan1 : GammaLPanelSpec :=
  ((0, 16), (1, 16), (-50000, 50000), (-50000, 50000),
   (31880442367, 31880642367), (76369867446, 76370067446),
   (-50000, 31880650000), (-50000, 76370100000))
private def s5_pan2 : GammaLPanelSpec :=
  ((1, 16), (2, 16), (31880442367, 31880642367), (76369867446, 76370067446),
   (60273142853, 60273342853), (154953368425, 154953568425),
   (31880400000, 60273400000), (76369800000, 154953600000))
private def s5_pan3 : GammaLPanelSpec :=
  ((2, 16), (3, 16), (60273142853, 60273342853), (154953368425, 154953568425),
   (85513717563, 85513917563), (235885343196, 235885543196),
   (60273100000, 85514000000), (154953300000, 235885600000))
private def s5_pan4 : GammaLPanelSpec :=
  ((3, 16), (216582, 1000000), (85513717563, 85513917563), (235885343196, 235885543196),
   (96265533931, 96265583931), (274385975894, 274385985894),
   (85513700000, 96265600000), (235885300000, 274386050000))
private def s5_pan5 : GammaLPanelSpec :=
  ((216582, 1000000), (216591, 1000000),
   (96265533931, 96265583931), (274385975894, 274385985894),
   (96268767983, 96268817983), (274397975982, 274397985982),
   (96265528931, 96268822983), (274385970894, 274397990982))

private theorem s5_pans_dom :
    panelInDomain s5_pan1 = true ∧ panelInDomain s5_pan2 = true ∧ panelInDomain s5_pan3 = true ∧
    panelInDomain s5_pan4 = true ∧ panelInDomain s5_pan5 = true := by decide +kernel
private theorem s5_pans_ok :
    (evalGammaLPanel s5_pan1).2 = true ∧ (evalGammaLPanel s5_pan2).2 = true ∧
    (evalGammaLPanel s5_pan3).2 = true ∧ (evalGammaLPanel s5_pan4).2 = true ∧
    (evalGammaLPanel s5_pan5).2 = true := by decide +kernel

def s5_mStarHi : Int := (ivDiv (ivNeg NSTAR_IV.1) NSTAR_IV.2).2
private theorem s5_pan12_nStar_pos :
    let e1 := (evalGammaLPanel s5_pan1).1; let e2 := (evalGammaLPanel s5_pan2).1
    let v1 := divCeil ((e1.1.2 - e1.1.1) * (e1.2.1.1.2 - e1.2.2.1.1)) / 4 + 2
    let v2 := divCeil ((e2.1.2 - e2.1.1) * (e2.2.1.1.2 - e2.2.2.1.1)) / 4 + 2
    (v2Dot NSTAR_IV e1.2.1).1 - divCeil (NSTAR_IV.2.2 * v1) > CSTAR_IV.2 ∧
    (v2Dot NSTAR_IV e1.2.2).1 - divCeil (NSTAR_IV.2.2 * v1) > CSTAR_IV.2 ∧
    (v2Dot NSTAR_IV e2.2.1).1 - divCeil (NSTAR_IV.2.2 * v2) > CSTAR_IV.2 ∧
    (v2Dot NSTAR_IV e2.2.2).1 - divCeil (NSTAR_IV.2.2 * v2) > CSTAR_IV.2 := by decide +kernel
private theorem s5_pan345_slopes :
    (evalGammaLPanel s5_pan3).1.1.1 > s5_mStarHi ∧
    (evalGammaLPanel s5_pan4).1.1.1 > s5_mStarHi ∧
    (evalGammaLPanel s5_pan5).1.1.1 > s5_mStarHi ∧
    (v2Dot NSTAR_IV (evalGammaLPanel s5_pan5).1.2.1).1 > CSTAR_IV.2 ∧
    (v2Dot NSTAR_IV (evalGammaLPanel s5_pan5).1.2.2).2 < CSTAR_IV.1 := by decide +kernel
private theorem s5_pan5_in_QLIv :
    let e5 := (evalGammaLPanel s5_pan5).1
    QLIv.1.1 ≤ e5.2.2.1.1 ∧ e5.2.1.1.2 ≤ QLIv.1.2 ∧
    QLIv.2.1 ≤ e5.2.2.2.1 ∧ e5.2.1.2.2 ≤ QLIv.2.2 ∧
    (ivRat 216582 1000000).2 < lamQLIv.1 ∧ lamQLIv.2 < (ivRat 216591 1000000).1 := by decide +kernel

private lemma dot2_nStar_qL_strictAnti_of_panel {ps : GammaLPanelSpec}
    (hdom : panelInDomain ps = true) (hok : (evalGammaLPanel ps).2 = true)
    (hsl : (evalGammaLPanel ps).1.1.1 > s5_mStarHi) :
    StrictAntiOn (fun u => dot2 nStar_R (q_L u))
      (Icc ((ps.1.1 : ℝ) / (ps.1.2 : ℝ)) ((ps.2.1.1 : ℝ) / (ps.2.1.2 : ℝ))) := by
  have hO := one_pos_R
  have hS := evalGammaLPanel_sound hdom hok; dsimp only at hS
  obtain ⟨_, _, _, _, _, hcre, hcim, hder⟩ := hS
  have hcont : ContinuousOn (fun u => dot2 nStar_R (q_L u)) (Icc ((ps.1.1 : ℝ) / (ps.1.2 : ℝ)) ((ps.2.1.1 : ℝ) / (ps.2.1.2 : ℝ))) := by
    have heq : (fun u => dot2 nStar_R (q_L u)) = fun u => nStar_R.re * (q_L u).re + nStar_R.im * (q_L u).im := by funext u; rfl
    rw [heq]; exact (continuousOn_const.mul hcre).add (continuousOn_const.mul hcim)
  have hny_pos : (0 : ℝ) < nStar_R.im := by unfold nStar_R; norm_num
  have hny_iv : NSTAR_IV.2.1 > 0 := by decide +kernel
  have hm_in : inIv (-nStar_R.re / nStar_R.im) (ivDiv (ivNeg NSTAR_IV.1) NSTAR_IV.2) :=
    inIv_div (inIv_neg inVec2_nStar.1) inVec2_nStar.2 (Or.inl hny_iv)
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont ?_
  intro u hu; rw [interior_Icc] at hu
  obtain ⟨dqx, dqy, hqx, hqy, hdqx_neg, _, hsl_u⟩ := hder u hu
  have hd : HasDerivAt (fun w => dot2 nStar_R (q_L w)) (nStar_R.re * dqx + nStar_R.im * dqy) u := by
    have heq : (fun w => dot2 nStar_R (q_L w)) = fun w => nStar_R.re * (q_L w).re + nStar_R.im * (q_L w).im := by funext w; rfl
    rw [heq]; exact (hqx.const_mul nStar_R.re).add (hqy.const_mul nStar_R.im)
  rw [hd.deriv]
  have hR : (s5_mStarHi : ℝ) / (ONE : ℝ) < ((evalGammaLPanel ps).1.1.1 : ℝ) / (ONE : ℝ) := by
    rw [div_lt_div_iff_of_pos_right hO]; exact_mod_cast hsl
  have hgt : -nStar_R.re / nStar_R.im < dqy / dqx := lt_of_le_of_lt hm_in.2 (lt_of_lt_of_le hR hsl_u.1)
  have h1 : dqy / dqx * dqx < (-nStar_R.re / nStar_R.im) * dqx := mul_lt_mul_of_neg_right hgt hdqx_neg
  rw [div_mul_cancel₀ _ hdqx_neg.ne] at h1
  have h2 := mul_lt_mul_of_pos_left h1 hny_pos
  have h3 : nStar_R.im * (-nStar_R.re / nStar_R.im * dqx) = -nStar_R.re * dqx := by field_simp [hny_pos.ne']
  linarith only [h2, h3]

lemma exists_unique_lamQL :
    ∃! lam : ℝ, lam ∈ Icc (216582 / 1000000 : ℝ) (216591 / 1000000) ∧ dot2 nStar_R (q_L lam) = cStar_R := by
  have hO := one_pos_R
  have hS5 := evalGammaLPanel_sound s5_pans_dom.2.2.2.2 s5_pans_ok.2.2.2.2
  dsimp only at hS5
  have hA5 : (s5_pan5.1.1 : ℝ) / (s5_pan5.1.2 : ℝ) = (216582 / 1000000 : ℝ) := by unfold s5_pan5; norm_num
  have hB5 : (s5_pan5.2.1.1 : ℝ) / (s5_pan5.2.1.2 : ℝ) = (216591 / 1000000 : ℝ) := by unfold s5_pan5; norm_num
  rw [hA5, hB5] at hS5
  have hanti : StrictAntiOn (fun u => dot2 nStar_R (q_L u)) (Icc (216582 / 1000000 : ℝ) (216591 / 1000000)) := by
    have := dot2_nStar_qL_strictAnti_of_panel s5_pans_dom.2.2.2.2 s5_pans_ok.2.2.2.2 s5_pan345_slopes.2.2.1
    rwa [hA5, hB5] at this
  have hcont : ContinuousOn (fun u => dot2 nStar_R (q_L u)) (Icc (216582 / 1000000 : ℝ) (216591 / 1000000)) := by
    have heq : (fun u => dot2 nStar_R (q_L u)) = fun u => nStar_R.re * (q_L u).re + nStar_R.im * (q_L u).im := by funext u; rfl
    rw [heq]; exact (continuousOn_const.mul hS5.2.2.2.2.2.1).add (continuousOn_const.mul hS5.2.2.2.2.2.2.1)
  have hgt : cStar_R < dot2 nStar_R (q_L (216582 / 1000000)) := by
    have h1 := (inIv_v2Dot inVec2_nStar hS5.2.2.2.1).1
    have hR : (CSTAR_IV.2 : ℝ) / (ONE : ℝ) < ((v2Dot NSTAR_IV (evalGammaLPanel s5_pan5).1.2.1).1 : ℝ) / (ONE : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hO]; exact_mod_cast s5_pan345_slopes.2.2.2.1
    linarith only [inIv_cStar.2, h1, hR]
  have hlt : dot2 nStar_R (q_L (216591 / 1000000)) < cStar_R := by
    have h1 := (inIv_v2Dot inVec2_nStar hS5.2.2.2.2.1).2
    have hR : ((v2Dot NSTAR_IV (evalGammaLPanel s5_pan5).1.2.2).2 : ℝ) / (ONE : ℝ) < (CSTAR_IV.1 : ℝ) / (ONE : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hO]; exact_mod_cast s5_pan345_slopes.2.2.2.2
    linarith only [inIv_cStar.1, h1, hR]
  obtain ⟨lam, hlam, heq⟩ := intermediate_value_Icc' (by norm_num) hcont ⟨hlt.le, hgt.le⟩
  refine ⟨lam, ⟨hlam, heq⟩, fun l' ⟨hl', heq'⟩ => ?_⟩
  rcases lt_trichotomy l' lam with h | h | h
  · exact False.elim (ne_of_gt (hanti hl' hlam h) (by dsimp only at *; rw [heq', heq]))
  · exact h
  · exact False.elim (ne_of_lt (hanti hlam hl' h) (by dsimp only at *; rw [heq', heq]))

noncomputable def lamQL_R : ℝ := exists_unique_lamQL.exists.choose
noncomputable def QL_R : Plane := q_L lamQL_R
noncomputable def sQL_R : ℝ := s_of_lam lamQL_R
noncomputable def tQL_R : ℝ := t_of_lam lamQL_R

lemma lamQL_R_spec : lamQL_R ∈ Icc (216582 / 1000000 : ℝ) (216591 / 1000000) ∧ dot2 nStar_R QL_R = cStar_R :=
  exists_unique_lamQL.exists.choose_spec

lemma inVec2_qL_pan5 {lam : ℝ} (hlam : lam ∈ Icc (216582 / 1000000 : ℝ) (216591 / 1000000)) :
    inVec2 (q_L lam) QLIv := by
  have hO := one_pos_R
  have hS5 := evalGammaLPanel_sound s5_pans_dom.2.2.2.2 s5_pans_ok.2.2.2.2
  dsimp only at hS5
  have hA5 : (s5_pan5.1.1 : ℝ) / (s5_pan5.1.2 : ℝ) = (216582 / 1000000 : ℝ) := by unfold s5_pan5; norm_num
  have hB5 : (s5_pan5.2.1.1 : ℝ) / (s5_pan5.2.1.2 : ℝ) = (216591 / 1000000 : ℝ) := by unfold s5_pan5; norm_num
  rw [hA5, hB5] at hS5
  have hre_anti : StrictAntiOn (fun w => (q_L w).re) (Icc (216582 / 1000000 : ℝ) (216591 / 1000000)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hS5.2.2.2.2.2.1 ?_
    intro u hu; rw [interior_Icc] at hu
    obtain ⟨dqx, _, hqx, _, hdqx, _⟩ := hS5.2.2.2.2.2.2.2 u hu; rw [hqx.deriv]; exact hdqx
  have him_anti : StrictAntiOn (fun w => (q_L w).im) (Icc (216582 / 1000000 : ℝ) (216591 / 1000000)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hS5.2.2.2.2.2.2.1 ?_
    intro u hu; rw [interior_Icc] at hu
    obtain ⟨_, dqy, _, hqy, _, hdqy, _⟩ := hS5.2.2.2.2.2.2.2 u hu; rw [hqy.deriv]; exact hdqy
  have hre_lo := hre_anti.antitoneOn hlam ⟨by norm_num, le_refl _⟩ hlam.2
  have hre_hi := hre_anti.antitoneOn ⟨le_refl _, by norm_num⟩ hlam hlam.1
  have him_lo := him_anti.antitoneOn hlam ⟨by norm_num, le_refl _⟩ hlam.2
  have him_hi := him_anti.antitoneOn ⟨le_refl _, by norm_num⟩ hlam hlam.1
  have hp5 := s5_pan5_in_QLIv; dsimp only at hp5
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have hR : (QLIv.1.1 : ℝ) / (ONE : ℝ) ≤ ((evalGammaLPanel s5_pan5).1.2.2.1.1 : ℝ) / (ONE : ℝ) := by
      rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast hp5.1
    linarith only [hR, hS5.2.2.2.2.1.1.1, hre_lo]
  · have hR : ((evalGammaLPanel s5_pan5).1.2.1.1.2 : ℝ) / (ONE : ℝ) ≤ (QLIv.1.2 : ℝ) / (ONE : ℝ) := by
      rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast hp5.2.1
    linarith only [hR, hS5.2.2.2.1.1.2, hre_hi]
  · have hR : (QLIv.2.1 : ℝ) / (ONE : ℝ) ≤ ((evalGammaLPanel s5_pan5).1.2.2.2.1 : ℝ) / (ONE : ℝ) := by
      rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast hp5.2.2.1
    linarith only [hR, hS5.2.2.2.1.2.1, hS5.2.2.2.2.1.2.1, him_lo]
  · have hR : ((evalGammaLPanel s5_pan5).1.2.1.2.2 : ℝ) / (ONE : ℝ) ≤ (QLIv.2.2 : ℝ) / (ONE : ℝ) := by
      rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast hp5.2.2.2.1
    linarith only [hR, hS5.2.2.2.1.2.2, him_hi]

lemma inVec2_QL : inVec2 QL_R QLIv := inVec2_qL_pan5 lamQL_R_spec.1

lemma dot2_nStar_qL_ge_left {lam : ℝ} (h0 : 0 ≤ lam) (hle : lam ≤ lamQL_R) :
    cStar_R ≤ dot2 nStar_R (q_L lam) := by
  have hO := one_pos_R
  have hny_pos : (0 : ℝ) < nStar_R.im := by unfold nStar_R; norm_num
  have hchk_panel : ∀ (ps : GammaLPanelSpec) (hd : panelInDomain ps = true) (ho : (evalGammaLPanel ps).2 = true),
      ((v2Dot NSTAR_IV (evalGammaLPanel ps).1.2.1).1 -
        divCeil (NSTAR_IV.2.2 * (divCeil (((evalGammaLPanel ps).1.1.2 - (evalGammaLPanel ps).1.1.1) *
          ((evalGammaLPanel ps).1.2.1.1.2 - (evalGammaLPanel ps).1.2.2.1.1)) / 4 + 2)) > CSTAR_IV.2) →
      ((v2Dot NSTAR_IV (evalGammaLPanel ps).1.2.2).1 -
        divCeil (NSTAR_IV.2.2 * (divCeil (((evalGammaLPanel ps).1.1.2 - (evalGammaLPanel ps).1.1.1) *
          ((evalGammaLPanel ps).1.2.1.1.2 - (evalGammaLPanel ps).1.2.2.1.1)) / 4 + 2)) > CSTAR_IV.2) →
      lam ∈ Icc ((ps.1.1 : ℝ) / (ps.1.2 : ℝ)) ((ps.2.1.1 : ℝ) / (ps.2.1.2 : ℝ)) →
      cStar_R ≤ dot2 nStar_R (q_L lam) := by
    intro ps hd ho h1 h2 hmem
    obtain ⟨hqa, hqb, θ, hθ, hre, him⟩ := evalGammaLPanel_chord_slack hd ho hmem
    set v := divCeil (((evalGammaLPanel ps).1.1.2 - (evalGammaLPanel ps).1.1.1) *
      ((evalGammaLPanel ps).1.2.1.1.2 - (evalGammaLPanel ps).1.2.2.1.1)) / 4 + 2
    have hdot_ge : (1 - θ) * dot2 nStar_R (q_L ((ps.2.1.1 : ℝ) / (ps.2.1.2 : ℝ))) +
        θ * dot2 nStar_R (q_L ((ps.1.1 : ℝ) / (ps.1.2 : ℝ))) -
        nStar_R.im * ((v : ℝ) / (ONE : ℝ)) ≤ dot2 nStar_R (q_L lam) := by
      unfold dot2; rw [hre]; nlinarith only [him, hny_pos]
    have hv_le : nStar_R.im * ((v : ℝ) / (ONE : ℝ)) ≤ ((divCeil (NSTAR_IV.2.2 * v) : Int) : ℝ) / (ONE : ℝ) := by
      have hv_nn : (0 : ℝ) ≤ (v : ℝ) / (ONE : ℝ) := by
        have hsl := evalGammaLPanel_sound hd ho; dsimp only at hsl
        have hmid := hsl.2.2.2.2.2.2.2 (((ps.1.1 : ℝ) / (ps.1.2 : ℝ) + (ps.2.1.1 : ℝ) / (ps.2.1.2 : ℝ)) / 2)
          ⟨by linarith only [hsl.2.1], by linarith only [hsl.2.1]⟩
        obtain ⟨_, _, _, _, _, _, hslm⟩ := hmid
        have hdm : 0 ≤ (evalGammaLPanel ps).1.1.2 - (evalGammaLPanel ps).1.1.1 := by have := inIv_le hslm; omega
        have hre_a : (q_L ((ps.2.1.1 : ℝ) / (ps.2.1.2 : ℝ))).re ≤ (q_L ((ps.1.1 : ℝ) / (ps.1.2 : ℝ))).re := by
          have hanti : StrictAntiOn (fun w => (q_L w).re) (Icc ((ps.1.1 : ℝ) / (ps.1.2 : ℝ)) ((ps.2.1.1 : ℝ) / (ps.2.1.2 : ℝ))) :=
            strictAntiOn_of_deriv_neg (convex_Icc _ _) hsl.2.2.2.2.2.1 fun u hu => by
              rw [interior_Icc] at hu; obtain ⟨dqx, _, hqx, _, hneg, _⟩ := hsl.2.2.2.2.2.2.2 u hu; rw [hqx.deriv]; exact hneg
          exact (hanti ⟨le_refl _, hsl.2.1.le⟩ ⟨hsl.2.1.le, le_refl _⟩ hsl.2.1).le
        have hdx : (0 : Int) ≤ (evalGammaLPanel ps).1.2.1.1.2 - (evalGammaLPanel ps).1.2.2.1.1 := by
          have hR : (0 : ℝ) ≤ (((evalGammaLPanel ps).1.2.1.1.2 - (evalGammaLPanel ps).1.2.2.1.1 : Int) : ℝ) / (ONE : ℝ) := by
            rw [Int.cast_sub, sub_div]; linarith only [hqa.1.2, hqb.1.1, hre_a]
          exact_mod_cast ((div_nonneg_iff.mp hR).elim (fun h => h.1) (fun h => by linarith only [h.2, hO]))
        have hpr : 0 ≤ ((evalGammaLPanel ps).1.1.2 - (evalGammaLPanel ps).1.1.1) *
            ((evalGammaLPanel ps).1.2.1.1.2 - (evalGammaLPanel ps).1.2.2.1.1) := mul_nonneg hdm hdx
        set prod := ((evalGammaLPanel ps).1.1.2 - (evalGammaLPanel ps).1.1.1) *
            ((evalGammaLPanel ps).1.2.1.1.2 - (evalGammaLPanel ps).1.2.2.1.1)
        have hce : (0 : Int) ≤ divCeil prod := by
          have h1 : (0 : ℝ) ≤ ((divCeil prod : Int) : ℝ) * (ONE : ℝ) := le_trans (by exact_mod_cast hpr) (le_divCeil prod)
          exact_mod_cast nonneg_of_mul_nonneg_left h1 hO
        have hv0 : (0 : Int) ≤ v := by change (0 : Int) ≤ divCeil prod / 4 + 2; omega
        exact div_nonneg (by exact_mod_cast hv0) hO.le
      have h1 : nStar_R.im * ((v : ℝ) / (ONE : ℝ)) ≤ ((NSTAR_IV.2.2 : ℝ) / (ONE : ℝ)) * ((v : ℝ) / (ONE : ℝ)) :=
        mul_le_mul_of_nonneg_right inVec2_nStar.2.2 hv_nn
      have h2 : ((NSTAR_IV.2.2 : ℝ) / (ONE : ℝ)) * ((v : ℝ) / (ONE : ℝ)) ≤ ((divCeil (NSTAR_IV.2.2 * v) : Int) : ℝ) / (ONE : ℝ) := by
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hO hO) hO]
        have := le_divCeil (NSTAR_IV.2.2 * v); push_cast at this ⊢; nlinarith only [this, hO]
      linarith only [h1, h2]
    have hda : cStar_R < dot2 nStar_R (q_L ((ps.1.1 : ℝ) / (ps.1.2 : ℝ))) - ((divCeil (NSTAR_IV.2.2 * v) : Int) : ℝ) / (ONE : ℝ) := by
      have hR : (CSTAR_IV.2 : ℝ) / (ONE : ℝ) <
          (((v2Dot NSTAR_IV (evalGammaLPanel ps).1.2.1).1 - divCeil (NSTAR_IV.2.2 * v) : Int) : ℝ) / (ONE : ℝ) := by
        rw [div_lt_div_iff_of_pos_right hO]; exact_mod_cast h1
      rw [Int.cast_sub, sub_div] at hR; linarith only [inIv_cStar.2, (inIv_v2Dot inVec2_nStar hqa).1, hR]
    have hdb : cStar_R < dot2 nStar_R (q_L ((ps.2.1.1 : ℝ) / (ps.2.1.2 : ℝ))) - ((divCeil (NSTAR_IV.2.2 * v) : Int) : ℝ) / (ONE : ℝ) := by
      have hR : (CSTAR_IV.2 : ℝ) / (ONE : ℝ) <
          (((v2Dot NSTAR_IV (evalGammaLPanel ps).1.2.2).1 - divCeil (NSTAR_IV.2.2 * v) : Int) : ℝ) / (ONE : ℝ) := by
        rw [div_lt_div_iff_of_pos_right hO]; exact_mod_cast h2
      rw [Int.cast_sub, sub_div] at hR; linarith only [inIv_cStar.2, (inIv_v2Dot inVec2_nStar hqb).1, hR]
    nlinarith only [hdot_ge, hv_le, hda, hdb, hθ.1, hθ.2]
  by_cases h1 : lam ≤ 1 / 16
  · exact hchk_panel s5_pan1 s5_pans_dom.1 s5_pans_ok.1 s5_pan12_nStar_pos.1 s5_pan12_nStar_pos.2.1
      ⟨by simpa [s5_pan1] using h0, by simpa [s5_pan1] using h1⟩
  · push Not at h1
    by_cases h2 : lam ≤ 2 / 16
    · exact hchk_panel s5_pan2 s5_pans_dom.2.1 s5_pans_ok.2.1 s5_pan12_nStar_pos.2.2.1 s5_pan12_nStar_pos.2.2.2
        ⟨by simpa [s5_pan2] using h1.le, by simpa [s5_pan2] using h2⟩
    · push Not at h2
      have ha3 := dot2_nStar_qL_strictAnti_of_panel s5_pans_dom.2.2.1 s5_pans_ok.2.2.1 s5_pan345_slopes.1
      have ha4 := dot2_nStar_qL_strictAnti_of_panel s5_pans_dom.2.2.2.1 s5_pans_ok.2.2.2.1 s5_pan345_slopes.2.1
      have ha5 := dot2_nStar_qL_strictAnti_of_panel s5_pans_dom.2.2.2.2 s5_pans_ok.2.2.2.2 s5_pan345_slopes.2.2.1
      have h3A : (s5_pan3.1.1 : ℝ) / (s5_pan3.1.2 : ℝ) = 2 / 16 := by unfold s5_pan3; norm_num
      have h3B : (s5_pan3.2.1.1 : ℝ) / (s5_pan3.2.1.2 : ℝ) = 3 / 16 := by unfold s5_pan3; norm_num
      have h4A : (s5_pan4.1.1 : ℝ) / (s5_pan4.1.2 : ℝ) = 3 / 16 := by unfold s5_pan4; norm_num
      have h4B : (s5_pan4.2.1.1 : ℝ) / (s5_pan4.2.1.2 : ℝ) = 216582 / 1000000 := by unfold s5_pan4; norm_num
      have h5A : (s5_pan5.1.1 : ℝ) / (s5_pan5.1.2 : ℝ) = 216582 / 1000000 := by unfold s5_pan5; norm_num
      have h5B : (s5_pan5.2.1.1 : ℝ) / (s5_pan5.2.1.2 : ℝ) = 216591 / 1000000 := by unfold s5_pan5; norm_num
      rw [h3A, h3B] at ha3; rw [h4A, h4B] at ha4; rw [h5A, h5B] at ha5
      have hQL_mem := lamQL_R_spec.1
      have hQL_eq : dot2 nStar_R (q_L lamQL_R) = cStar_R := lamQL_R_spec.2
      have h5_ge : cStar_R ≤ dot2 nStar_R (q_L (216582 / 1000000)) := by
        rw [← hQL_eq]
        exact ha5.antitoneOn ⟨le_refl _, by norm_num⟩ hQL_mem hQL_mem.1
      have h4_ge : dot2 nStar_R (q_L (216582 / 1000000)) ≤ dot2 nStar_R (q_L (3 / 16)) :=
        ha4.antitoneOn ⟨le_refl _, by norm_num⟩ ⟨by norm_num, le_refl _⟩ (by norm_num)
      by_cases h3 : lam ≤ 3 / 16
      · have hle3 := ha3.antitoneOn ⟨h2.le, h3⟩ ⟨by norm_num, le_refl _⟩ h3
        linarith only [hle3, h4_ge, h5_ge]
      · push Not at h3
        by_cases h4 : lam ≤ 216582 / 1000000
        · have hle4 := ha4.antitoneOn ⟨h3.le, h4⟩ ⟨by norm_num, le_refl _⟩ h4
          linarith only [hle4, h5_ge]
        · push Not at h4
          rw [← hQL_eq]
          exact ha5.antitoneOn ⟨h4.le, le_trans hle hQL_mem.2⟩ hQL_mem hle

lemma qL_right_props {panels : List GammaLPanelSpec}
    (htile : checkGammaLPanelsTiling panels = true)
    (hdom : ∀ ps ∈ panels, panelInDomain ps = true)
    (hok : ∀ ps ∈ panels, (evalGammaLPanel ps).2 = true)
    (hsl : ∀ ps ∈ panels, (evalGammaLPanel ps).1.1.1 > s5_mStarHi) :
    ContinuousOn (fun u => (q_L u).re) (Icc lamQL_R 1) ∧
    (∀ lam ∈ Icc lamQL_R 1, dot2 nStar_R (q_L lam) ≤ cStar_R) := by
  have hO := one_pos_R
  have hQL_mem := lamQL_R_spec.1
  have hS5 := evalGammaLPanel_sound s5_pans_dom.2.2.2.2 s5_pans_ok.2.2.2.2
  dsimp only at hS5
  have hA5 : (s5_pan5.1.1 : ℝ) / (s5_pan5.1.2 : ℝ) = (216582 / 1000000 : ℝ) := by unfold s5_pan5; norm_num
  have hB5 : (s5_pan5.2.1.1 : ℝ) / (s5_pan5.2.1.2 : ℝ) = (216591 / 1000000 : ℝ) := by unfold s5_pan5; norm_num
  rw [hA5, hB5] at hS5
  have hlamQL_in_5 : lamQL_R ∈ Icc (216582 / 1000000 : ℝ) (216591 / 1000000) := hQL_mem
  have hnormA : ((216582 : Int) : ℝ) / ((1000000 : Nat) : ℝ) = (216582 / 1000000 : ℝ) := by norm_num
  have hnormB : ((216591 : Int) : ℝ) / ((1000000 : Nat) : ℝ) = (216591 / 1000000 : ℝ) := by norm_num
  have hlo5 : (216582 / 1000000 : ℝ) < (lamQLIv.1 : ℝ) / (ONE : ℝ) := by
    have hin := inIv_rat 216582 (by decide : 0 < 1000000)
    have hR : ((ivRat 216582 1000000).2 : ℝ) / (ONE : ℝ) < (lamQLIv.1 : ℝ) / (ONE : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hO]; exact_mod_cast s5_pan5_in_QLIv.2.2.2.2.1
    rw [hnormA] at hin; linarith only [hin.2, hR]
  have hhi5 : (lamQLIv.2 : ℝ) / (ONE : ℝ) < (216591 / 1000000 : ℝ) := by
    have hin := inIv_rat 216591 (by decide : 0 < 1000000)
    have hR : (lamQLIv.2 : ℝ) / (ONE : ℝ) < ((ivRat 216591 1000000).1 : ℝ) / (ONE : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hO]; exact_mod_cast s5_pan5_in_QLIv.2.2.2.2.2
    rw [hnormB] at hin; linarith only [hin.1, hR]
  have hcover_all : ∀ a b : ℝ, (216582 / 1000000 : ℝ) ≤ a → a ≤ b → b ≤ 1 →
      ContinuousOn (fun u => (q_L u).re) (Icc a b) ∧ dot2 nStar_R (q_L b) ≤ dot2 nStar_R (q_L a) := by
    have hstep_list : ∀ (l : List GammaLPanelSpec) (prevB : RatPair),
        checkGammaLPanelsTiling.go prevB l = true →
        (∀ ps ∈ l, panelInDomain ps = true) →
        (∀ ps ∈ l, (evalGammaLPanel ps).2 = true) →
        (∀ ps ∈ l, (evalGammaLPanel ps).1.1.1 > s5_mStarHi) →
        ContinuousOn (fun u => (q_L u).re) (Icc ((prevB.1 : ℝ) / (prevB.2 : ℝ)) 1) ∧
        AntitoneOn (fun u => dot2 nStar_R (q_L u)) (Icc ((prevB.1 : ℝ) / (prevB.2 : ℝ)) 1) := by
      intro l
      induction l with
      | nil =>
        intro prevB hgo _ _ _
        unfold checkGammaLPanelsTiling.go at hgo
        have h1 : (prevB.1 : ℝ) / (prevB.2 : ℝ) = 1 := by simpa using checkRatEq_div_eq hgo
        rw [h1, Set.Icc_self]
        exact ⟨continuousOn_singleton _ _, fun x hx y hy _ => by rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]⟩
      | cons pn tl ih =>
        intro prevB hgo hd ho hs
        unfold checkGammaLPanelsTiling.go at hgo; simp only [Bool.and_eq_true] at hgo
        have heq := checkRatEq_div_eq hgo.1
        have hSpn := evalGammaLPanel_sound (hd pn (List.mem_cons_self ..)) (ho pn (List.mem_cons_self ..))
        dsimp only at hSpn
        have hapn := dot2_nStar_qL_strictAnti_of_panel (hd pn (List.mem_cons_self ..)) (ho pn (List.mem_cons_self ..)) (hs pn (List.mem_cons_self ..))
        have htl := ih pn.2.1 hgo.2 (fun q hq => hd q (List.mem_cons_of_mem _ hq))
          (fun q hq => ho q (List.mem_cons_of_mem _ hq)) (fun q hq => hs q (List.mem_cons_of_mem _ hq))
        rw [heq]
        set a := (pn.1.1 : ℝ) / (pn.1.2 : ℝ); set m := (pn.2.1.1 : ℝ) / (pn.2.1.2 : ℝ)
        have hsub : Icc a 1 = Icc a m ∪ Icc m 1 := (Set.Icc_union_Icc_eq_Icc hSpn.2.1.le hSpn.2.2.1).symm
        constructor
        · rw [hsub]
          exact hSpn.2.2.2.2.2.1.union_of_isClosed htl.1 isClosed_Icc isClosed_Icc
        · intro x hx y hy hxy
          rcases le_or_gt x m with hxm | hxm
          · rcases le_or_gt y m with hym | hym
            · exact hapn.antitoneOn ⟨hx.1, hxm⟩ ⟨hy.1, hym⟩ hxy
            · exact le_trans (htl.2 ⟨le_refl m, hSpn.2.2.1⟩ ⟨hym.le, hy.2⟩ hym.le)
                (hapn.antitoneOn ⟨hx.1, hxm⟩ ⟨hSpn.2.1.le, le_refl m⟩ hxm)
          · exact htl.2 ⟨hxm.le, hx.2⟩ ⟨le_trans hxm.le hxy, hy.2⟩ hxy
    cases hpl : panels with
    | nil => simp [checkGammaLPanelsTiling, hpl] at htile
    | cons p0 rest =>
      rw [hpl] at htile hdom hok hsl
      unfold checkGammaLPanelsTiling at htile; simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at htile
      have hSp0 := evalGammaLPanel_sound (hdom p0 (List.mem_cons_self ..)) (hok p0 (List.mem_cons_self ..))
      dsimp only at hSp0
      have hap0 := dot2_nStar_qL_strictAnti_of_panel (hdom p0 (List.mem_cons_self ..)) (hok p0 (List.mem_cons_self ..)) (hsl p0 (List.mem_cons_self ..))
      have hrest := hstep_list rest p0.2.1 htile.2 (fun q hq => hdom q (List.mem_cons_of_mem _ hq))
        (fun q hq => hok q (List.mem_cons_of_mem _ hq)) (fun q hq => hsl q (List.mem_cons_of_mem _ hq))
      set a0 := (p0.1.1 : ℝ) / (p0.1.2 : ℝ); set m0 := (p0.2.1.1 : ℝ) / (p0.2.1.2 : ℝ)
      have ha0_le : a0 ≤ (lamQLIv.1 : ℝ) / (ONE : ℝ) := by
        have hin := inIv_rat p0.1.1 (Nat.pos_of_ne_zero htile.1.1)
        have hR : ((ivRat p0.1.1 p0.1.2).2 : ℝ) / (ONE : ℝ) ≤ (lamQLIv.1 : ℝ) / (ONE : ℝ) := by
          rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast htile.1.2
        linarith only [hin.2, hR]
      have h01_full : ContinuousOn (fun u => (q_L u).re) (Icc a0 1) ∧ AntitoneOn (fun u => dot2 nStar_R (q_L u)) (Icc a0 1) := by
        have hsub : Icc a0 1 = Icc a0 m0 ∪ Icc m0 1 := (Set.Icc_union_Icc_eq_Icc hSp0.2.1.le hSp0.2.2.1).symm
        constructor
        · rw [hsub]; exact hSp0.2.2.2.2.2.1.union_of_isClosed hrest.1 isClosed_Icc isClosed_Icc
        · intro x hx y hy hxy
          rcases le_or_gt x m0 with hxm | hxm
          · rcases le_or_gt y m0 with hym | hym
            · exact hap0.antitoneOn ⟨hx.1, hxm⟩ ⟨hy.1, hym⟩ hxy
            · exact le_trans (hrest.2 ⟨le_refl m0, hSp0.2.2.1⟩ ⟨hym.le, hy.2⟩ hym.le)
                (hap0.antitoneOn ⟨hx.1, hxm⟩ ⟨hSp0.2.1.le, le_refl m0⟩ hxm)
          · exact hrest.2 ⟨hxm.le, hx.2⟩ ⟨le_trans hxm.le hxy, hy.2⟩ hxy
      have ha5 := dot2_nStar_qL_strictAnti_of_panel s5_pans_dom.2.2.2.2 s5_pans_ok.2.2.2.2 s5_pan345_slopes.2.2.1
      rw [hA5, hB5] at ha5
      have ha0_lt_b5 : a0 ≤ (216591 / 1000000 : ℝ) := by
        have h12 : lamQLIv.1 ≤ lamQLIv.2 := by decide +kernel
        have h12R : (lamQLIv.1 : ℝ) / (ONE : ℝ) ≤ (lamQLIv.2 : ℝ) / (ONE : ℝ) := by
          rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast h12
        linarith only [ha0_le, h12R, hhi5]
      have hfull_c : ContinuousOn (fun u => (q_L u).re) (Icc (216582 / 1000000 : ℝ) 1) := by
        have hsub : Icc (216582 / 1000000 : ℝ) 1 ⊆ Icc (216582 / 1000000 : ℝ) (216591 / 1000000) ∪ Icc a0 1 := by
          intro x hx
          by_cases h : x ≤ 216591 / 1000000
          · exact Or.inl ⟨hx.1, h⟩
          · exact Or.inr ⟨by linarith only [h, ha0_lt_b5], hx.2⟩
        exact (hS5.2.2.2.2.2.1.union_of_isClosed h01_full.1 isClosed_Icc isClosed_Icc).mono hsub
      have hfull_anti : AntitoneOn (fun u => dot2 nStar_R (q_L u)) (Icc (216582 / 1000000 : ℝ) 1) := by
        intro x hx y hy hxy
        by_cases hy5 : y ≤ 216591 / 1000000
        · exact ha5.antitoneOn ⟨hx.1, le_trans hxy hy5⟩ ⟨hy.1, hy5⟩ hxy
        · push Not at hy5
          by_cases hx5 : x ≤ 216591 / 1000000
          · exact le_trans (h01_full.2 ⟨ha0_lt_b5, by norm_num⟩ ⟨by linarith only [ha0_lt_b5, hy5], hy.2⟩ hy5.le)
              (ha5.antitoneOn ⟨hx.1, hx5⟩ ⟨by norm_num, le_refl _⟩ hx5)
          · exact h01_full.2 ⟨by linarith only [ha0_lt_b5, hx5], hx.2⟩ ⟨by linarith only [ha0_lt_b5, hy5], hy.2⟩ hxy
      intro a b ha hab hb
      exact ⟨hfull_c.mono (Icc_subset_Icc ha hb), hfull_anti ⟨ha, le_trans hab hb⟩ ⟨le_trans ha hab, hb⟩ hab⟩
  have hmain := hcover_all lamQL_R 1 hQL_mem.1 (by linarith only [hQL_mem.2]) (le_refl 1)
  refine ⟨hmain.1, fun lam hlam => ?_⟩
  rw [← lamQL_R_spec.2]
  exact (hcover_all lamQL_R lam hQL_mem.1 hlam.1 hlam.2).2


private theorem s5_re_mono_grid :
    (checkAllRange 4 fun ks =>
      let k0 := Int.ofNat ks - 2
      let sB := ((ivDivNat (ivScaleInt thIv k0) 2).1, (ivDivNat (ivScaleInt thIv (k0 + 1)) 2).2)
      checkAllRange 4 fun kt =>
        let j0 := Int.ofNat kt - 2
        let tB := ((ivDivNat (ivScaleInt tauIv j0) 2).1, (ivDivNat (ivScaleInt tauIv (j0 + 1)) 2).2)
        let jac := X_jac_mvf_iv sB tB
        jac.2 && (L_iv sB).2 && decide (jac.1.2.2.1.1 > 0 &&
          (v2Dot jac.1.2.2 uDCIv).1 > 0 && (v2Cross nBaseIv jac.1.2.2).2 < 0 &&
          jac.1.1.2.1 > (L_iv sB).1.2.2 && jac.1.1.2.1 > (N_iv tB).2.2)) = true := by decide +kernel

private theorem s5_nStar_neg_grid :
    (checkAllRange 4 fun ks =>
      let k0 := Int.ofNat ks - 2
      let sB := ((ivDivNat (ivScaleInt thIv k0) 2).1, (ivDivNat (ivScaleInt thIv (k0 + 1)) 2).2)
      checkAllRange 4 fun kt =>
        let j0 := Int.ofNat kt - 4
        let tB := ((ivDivNat (ivScaleInt tauIv j0) 4).1, (ivDivNat (ivScaleInt tauIv (j0 + 1)) 4).2)
        let jac := X_jac_mvf_iv sB tB
        jac.2 && (L_iv sB).2 && decide (
          (v2Cross (v2Sub jac.1.1 (L_iv sB).1) NSTAR_IV).2 < 0 &&
          (v2Dot (v2Sub jac.1.1 (N_iv tB)) uMEIv).1 > 0)) = true := by decide +kernel

private theorem s5_pN0_vXT_pos : (v2Dot (v2Sub s5_pSegBox (N_iv ZERO_IV)) vXTIv).1 > 0 := by decide +kernel
private theorem s5_L0_ok : (L_iv ZERO_IV).2 = true := by decide +kernel
private theorem s5_pL0_vXT_neg : (v2Dot (v2Sub s5_pSegBox (L_iv ZERO_IV).1) vXTIv).2 < 0 := by decide +kernel
private theorem s5_X0tau_ok : (X_iv ZERO_IV tauIv).2 = true := by decide +kernel
private theorem s5_X0tau_nStar_gt : (v2Dot NSTAR_IV (X_iv ZERO_IV tauIv).1).1 > CSTAR_IV.2 := by decide +kernel
private theorem s5_X00_nStar_gt : (v2Dot NSTAR_IV X00Iv).1 > CSTAR_IV.2 := by decide +kernel

private lemma s5_grid4_props {s t : ℝ} (hs : s ∈ Icc (-th_R) th_R) (ht : t ∈ Icc (-tau_R) tau_R) :
    0 < (dXt_real s t).re ∧ 0 < dot2 (dXt_real s t) uDC_R ∧
    cross2 nBase_R (dXt_real s t) < 0 ∧
    (L_real s).im < (X_real s t).im ∧ (N_real t).im < (X_real s t).im := by
  have hO := one_pos_R
  have hex4 : ∀ (x R : ℝ) (RIv : Iv), 0 < R → inIv R RIv → x ∈ Icc (-R) R →
      ∃ k < 4, inIv x ((ivDivNat (ivScaleInt RIv (Int.ofNat k - 2)) 2).1,
                        (ivDivNat (ivScaleInt RIv (Int.ofNat k - 2 + 1)) 2).2) := by
    intro x R RIv hRp hR hx
    have hidx : ∃ k < 4, (((Int.ofNat k - 2 : Int) : ℝ) / 2) * R ≤ x ∧
        x ≤ (((Int.ofNat k - 2 + 1 : Int) : ℝ) / 2) * R := by
      set u : ℝ := (x / R + 1) * 2
      have hu0 : 0 ≤ u := by
        have h1 : -1 ≤ x / R := by rw [le_div_iff₀ hRp]; linarith only [hx.1]
        dsimp only [u]; linarith only [h1]
      have hu4 : u ≤ 4 := by
        have h1 : x / R ≤ 1 := by rw [div_le_iff₀ hRp]; linarith only [hx.2]
        dsimp only [u]; linarith only [h1]
      by_cases htop : u = 4
      · refine ⟨3, by decide, ?_, ?_⟩
        · have hxR : x = R := by
            have h1 : x / R = 1 := by dsimp only [u] at htop; linarith only [htop]
            simpa using (div_eq_iff hRp.ne').mp h1
          simp only [Int.ofNat_eq_natCast]; push_cast; linarith only [hxR, hRp]
        · simp only [Int.ofNat_eq_natCast]; push_cast; linarith only [hx.2]
      · set k : Nat := Nat.floor u
        have hk_lt : k < 4 := (Nat.floor_lt hu0).mpr (lt_of_le_of_ne hu4 htop)
        have hk_le : (k : ℝ) ≤ u := Nat.floor_le hu0
        have hk_gt : u < (k : ℝ) + 1 := Nat.lt_floor_add_one u
        refine ⟨k, hk_lt, ?_, ?_⟩
        · have h1 : ((k : ℝ) - 2) / 2 ≤ x / R := by dsimp only [u] at hk_le; linarith only [hk_le]
          have := (le_div_iff₀ hRp).mp h1; simp only [Int.ofNat_eq_natCast]; push_cast; linarith only [this]
        · have h1 : x / R ≤ ((k : ℝ) - 2 + 1) / 2 := by dsimp only [u] at hk_gt; linarith only [hk_gt]
          have := (div_le_iff₀ hRp).mp h1; simp only [Int.ofNat_eq_natCast]; push_cast; linarith only [this]
    obtain ⟨k, hk, hlo, hhi⟩ := hidx
    refine ⟨k, hk, ?_, ?_⟩
    · have hsc := inIv_divNat (inIv_scaleInt hR (Int.ofNat k - 2)) (by decide : 0 < 2)
      have h1 : (R * ((Int.ofNat k - 2 : Int) : ℝ)) / ((2 : Nat) : ℝ) = (((Int.ofNat k - 2 : Int) : ℝ) / 2) * R := by push_cast; ring
      rw [h1] at hsc; exact le_trans hsc.1 hlo
    · have hsc := inIv_divNat (inIv_scaleInt hR (Int.ofNat k - 2 + 1)) (by decide : 0 < 2)
      have h1 : (R * ((Int.ofNat k - 2 + 1 : Int) : ℝ)) / ((2 : Nat) : ℝ) = (((Int.ofNat k - 2 + 1 : Int) : ℝ) / 2) * R := by push_cast; ring
      rw [h1] at hsc; exact le_trans hhi hsc.2
  obtain ⟨ks, hks, hs_in⟩ := hex4 s th_R thIv th_R_pos inIv_th hs
  obtain ⟨kt, hkt, ht_in⟩ := hex4 t tau_R tauIv tau_R_pos inIv_tau ht
  have hc := checkAllRange_sound (checkAllRange_sound s5_re_mono_grid ks hks) kt hkt
  dsimp only at hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have hJ := inVec2_X_jac_mvf hs_in ht_in hc.1.1
  have hL_in := inVec2_L_real hs_in hc.1.2
  have hN_in := inVec2_N_real ht_in
  refine ⟨lt_of_lt_of_le (div_pos (by exact_mod_cast hc.2.1.1.1.1) hO) hJ.2.2.2.1.1,
    lt_of_lt_of_le (div_pos (by exact_mod_cast hc.2.1.1.1.2) hO) (inIv_v2Dot hJ.2.2.2 inVec2_uDC).1,
    lt_of_le_of_lt (inIv_v2Cross inVec2_nBase hJ.2.2.2).2 (div_neg_of_neg_of_pos (by exact_mod_cast hc.2.1.1.2) hO),
    ?_, ?_⟩
  · set sB : Iv := ((ivDivNat (ivScaleInt thIv (Int.ofNat ks - 2)) 2).1, (ivDivNat (ivScaleInt thIv (Int.ofNat ks - 2 + 1)) 2).2)
    set tB : Iv := ((ivDivNat (ivScaleInt tauIv (Int.ofNat kt - 2)) 2).1, (ivDivNat (ivScaleInt tauIv (Int.ofNat kt - 2 + 1)) 2).2)
    have hR : ((L_iv sB).1.2.2 : ℝ) / (ONE : ℝ) < ((X_jac_mvf_iv sB tB).1.1.2.1 : ℝ) / (ONE : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hO]; exact_mod_cast hc.2.1.2
    linarith only [hL_in.2.2, hR, hJ.2.1.2.1]
  · set sB : Iv := ((ivDivNat (ivScaleInt thIv (Int.ofNat ks - 2)) 2).1, (ivDivNat (ivScaleInt thIv (Int.ofNat ks - 2 + 1)) 2).2)
    set tB : Iv := ((ivDivNat (ivScaleInt tauIv (Int.ofNat kt - 2)) 2).1, (ivDivNat (ivScaleInt tauIv (Int.ofNat kt - 2 + 1)) 2).2)
    have hR : ((N_iv tB).2.2 : ℝ) / (ONE : ℝ) < ((X_jac_mvf_iv sB tB).1.1.2.1 : ℝ) / (ONE : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hO]; exact_mod_cast hc.2.2
    linarith only [hN_in.2.2, hR, hJ.2.1.2.1]

private lemma dot2_X_sub_L_uDC_nonneg {s t : ℝ} (hs : s ∈ Icc (-th_R) th_R) (ht : t ∈ Icc (-tau_R) tau_R) :
    0 ≤ dot2 (X_real s t - L_real s) uDC_R := by
  set g : ℝ → ℝ := fun w => dot2 (X_real w t - L_real w) uDC_R
  have hg_deriv : ∀ w ∈ Icc (-th_R) th_R, HasDerivAt g (dot2 (dXs_real w t - dL_real w) uDC_R) w := by
    intro w hw
    have hg := stage2_global_props hw ht
    have hX := hasDerivAt_X_real_s hg.1.1 hg.1.2 (ne_of_lt hg.2.2.2.2.1)
    have hL := hasDerivAt_L_real w
    have h1 := ((hX.1.sub hL.1).mul_const uDC_R.re).add ((hX.2.sub hL.2).mul_const uDC_R.im)
    convert h1 using 1
    · funext x; dsimp only [g, Pi.add_apply, Pi.sub_apply]; unfold dot2; simp only [Complex.sub_re, Complex.sub_im]
    · unfold dot2 dL_real; simp only [Complex.sub_re, Complex.sub_im]
  have hg_neg_th : 0 ≤ g (-th_R) := by
    have hP0 : dot2 (X_real (-th_R) (-tau_R) - L_real (-th_R)) uDC_R = 0 := by
      rw [X_real_neg_th_neg_tau_eq_P, L_real_neg_th_eq_G]
      have hsub : P_R - G_R = nFA_R := by unfold P_R; ring
      rw [hsub]; unfold nFA_R uDC_R unitVec dot2; dsimp only
      have hc : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
        have h1 : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
        rw [h1, Real.cos_pi_sub, Real.cos_pi_div_three]
      have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
        have h1 : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
        rw [h1, Real.sin_pi_sub, Real.sin_pi_div_three]
      rw [hc, hs]; ring
    have hmono_t : StrictMonoOn (fun v => dot2 (X_real (-th_R) v - L_real (-th_R)) uDC_R) (Icc (-tau_R) tau_R) := by
      refine strictMonoOn_of_hasDerivAt_pos (f' := fun v => dot2 (dXt_real (-th_R) v) uDC_R) ?_ ?_
      · intro v hv
        have hg := stage2_global_props ⟨le_refl _, by linarith only [th_R_pos]⟩ hv
        have hX := hasDerivAt_X_real_t hg.1.1 hg.1.2 (ne_of_lt hg.2.2.2.2.1)
        have h1 := ((hX.1.sub_const (L_real (-th_R)).re).mul_const uDC_R.re).add
          ((hX.2.sub_const (L_real (-th_R)).im).mul_const uDC_R.im)
        convert h1 using 1
        · funext x; dsimp only [Pi.add_apply]; unfold dot2; simp only [Complex.sub_re, Complex.sub_im]
        · unfold dot2; ring
      · intro v hv; exact (s5_grid4_props ⟨le_refl _, by linarith only [th_R_pos]⟩ (Ioo_subset_Icc_self hv)).2.1
    have := hmono_t.monotoneOn ⟨le_refl _, by linarith only [tau_R_pos]⟩ ht ht.1
    dsimp only [g]; linarith only [hP0, this]
  by_contra hneg; push Not at hneg
  set S : Set ℝ := {w ∈ Icc (-th_R) s | 0 ≤ g w}
  have hS_ne : S.Nonempty := ⟨-th_R, ⟨le_refl _, hs.1⟩, hg_neg_th⟩
  have hS_bdd : BddAbove S := ⟨s, fun w hw => hw.1.2⟩
  set w0 : ℝ := sSup S
  have hw0_ge : -th_R ≤ w0 := le_csSup hS_bdd ⟨⟨le_refl _, hs.1⟩, hg_neg_th⟩
  have hw0_le : w0 ≤ s := csSup_le hS_ne (fun w hw => hw.1.2)
  have hw0_in : w0 ∈ Icc (-th_R) th_R := ⟨hw0_ge, le_trans hw0_le hs.2⟩
  have hg_cont : ContinuousOn g (Icc (-th_R) s) :=
    fun w hw => (hg_deriv w ⟨hw.1, le_trans hw.2 hs.2⟩).continuousAt.continuousWithinAt
  have hS_closed : IsClosed S := hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hw0_memS : w0 ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hw0_lt : w0 < s := lt_of_le_of_ne hw0_le (fun heq => by rw [heq] at hw0_memS; linarith only [hw0_memS.2, hneg])
  have hg_w0_le : g w0 ≤ 0 := by
    by_contra hpos; push Not at hpos
    have hnhds : ∀ᶠ w in nhds w0, 0 < g w :=
      (hg_deriv w0 hw0_in).continuousAt.eventually (Ioi_mem_nhds hpos)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
    set w1 : ℝ := min s (w0 + ε / 2)
    have hw1_gt : w0 < w1 := lt_min hw0_lt (by linarith only [hε])
    have hw1_dist : dist w1 w0 < ε := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hw1_gt)]
      have : w1 ≤ w0 + ε / 2 := min_le_right _ _
      linarith only [this, hε]
    have hw1_inS : w1 ∈ S := ⟨⟨le_trans hw0_ge hw1_gt.le, min_le_left _ _⟩, (hball hw1_dist).le⟩
    linarith only [le_csSup hS_bdd hw1_inS, hw1_gt]
  have hg_w0_eq : g w0 = 0 := le_antisymm hg_w0_le hw0_memS.2
  have hdXs0 : dXs_real w0 t = 0 := by
    unfold dXs_real; dsimp only
    have hdot0 : dot2 (X_real w0 t - L_real w0) (dL_real w0) = 0 := by
      rw [dL_real_eq_smul_uDC, dot2_smul_right]; change _ * g w0 = 0; rw [hg_w0_eq, mul_zero]
    rw [hdot0]; apply Complex.ext <;> simp
  have hg'_pos : 0 < dot2 (dXs_real w0 t - dL_real w0) uDC_R := by
    rw [hdXs0, zero_sub, dot2_neg_left, dL_real_eq_smul_uDC, dot2_smul_left]
    have hu1 : dot2 uDC_R uDC_R = 1 := by
      unfold uDC_R dot2; dsimp only
      have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      nlinarith only [hs3]
    rw [hu1, mul_one]
    have hsin : Real.sin (-(Real.pi / 6) - w0) < 0 := (stage2_global_props hw0_in ht).2.1
    have hfac : (2 / Real.sqrt 3) * Real.sin (-(Real.pi / 6) - w0) < 0 :=
      mul_neg_of_pos_of_neg (div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))) hsin
    linarith only [hfac]
  have hslope := (hasDerivAt_iff_tendsto_slope.mp (hg_deriv w0 hw0_in))
  have hpos_ev : {w : ℝ | 0 < slope g w0 w} ∈ nhdsWithin w0 {w0}ᶜ :=
    hslope.eventually (Ioi_mem_nhds (show (0 : ℝ) < dot2 (dXs_real w0 t - dL_real w0) uDC_R from hg'_pos))
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.mem_nhdsWithin_iff.mp hpos_ev
  set w1 : ℝ := min s (w0 + δ / 2)
  have hw1_gt : w0 < w1 := lt_min hw0_lt (by linarith only [hδ])
  have hw1_dist : dist w1 w0 < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hw1_gt)]
    have : w1 ≤ w0 + δ / 2 := min_le_right _ _
    linarith only [this, hδ]
  have h1 : 0 < slope g w0 w1 := hδ_prop ⟨hw1_dist, Set.mem_compl_singleton_iff.mpr (ne_of_gt hw1_gt)⟩
  rw [slope_def_field, hg_w0_eq, sub_zero] at h1
  have hgw1_pos : 0 < g w1 := by
    have hsub : 0 < w1 - w0 := sub_pos.mpr hw1_gt
    have := mul_pos h1 hsub; rwa [div_mul_cancel₀ _ hsub.ne'] at this
  have hw1_inS : w1 ∈ S := ⟨⟨le_trans hw0_ge hw1_gt.le, min_le_left _ _⟩, hgw1_pos.le⟩
  linarith only [le_csSup hS_bdd hw1_inS, hw1_gt]

lemma X_real_re_mono_s {t : ℝ} (ht : t ∈ Icc (-tau_R) tau_R) :
    MonotoneOn (fun s => (X_real s t).re) (Icc (-th_R) th_R) := by
  refine monotoneOn_of_hasDerivAt_nonneg (f' := fun s => (dXs_real s t).re)
    (fun s hs => let hg := stage2_global_props hs ht; (hasDerivAt_X_real_s hg.1.1 hg.1.2 (ne_of_lt hg.2.2.2.2.1)).1) ?_
  intro s hs
  have hsI := Ioo_subset_Icc_self hs
  have hg := stage2_global_props hsI ht
  have hdet_neg : cross2 (X_real s t - L_real s) (X_real s t - N_real t) < 0 := hg.2.2.2.2.1
  have hsin_neg : Real.sin (-(Real.pi / 6) - s) < 0 := hg.2.1
  have hy_pos : 0 < (X_real s t - N_real t).im := by
    rw [Complex.sub_im]; linarith only [(s5_grid4_props hsI ht).2.2.2.2]
  have hdot_nn : 0 ≤ dot2 (X_real s t - L_real s) uDC_R := dot2_X_sub_L_uDC_nonneg hsI ht
  unfold dXs_real; dsimp only; rw [dL_real_eq_smul_uDC, dot2_smul_right]
  have hre : (2 / Real.sqrt 3) * Real.sin (-(Real.pi / 6) - s) * dot2 (X_real s t - L_real s) uDC_R *
      (X_real s t - N_real t).im / cross2 (X_real s t - L_real s) (X_real s t - N_real t) =
      (((2 / Real.sqrt 3) * Real.sin (-(Real.pi / 6) - s)) /
      cross2 (X_real s t - L_real s) (X_real s t - N_real t)) *
      dot2 (X_real s t - L_real s) uDC_R * (X_real s t - N_real t).im := by ring
  rw [hre]
  have hfac : 0 < ((2 / Real.sqrt 3) * Real.sin (-(Real.pi / 6) - s)) /
      cross2 (X_real s t - L_real s) (X_real s t - N_real t) :=
    div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))) hsin_neg) hdet_neg
  exact mul_nonneg (mul_nonneg hfac.le hdot_nn) hy_pos.le

lemma X_real_re_strictMono_t {s : ℝ} (hs : s ∈ Icc (-th_R) th_R) :
    StrictMonoOn (fun t => (X_real s t).re) (Icc (-tau_R) tau_R) :=
  strictMonoOn_of_hasDerivAt_pos (f' := fun t => (dXt_real s t).re)
    (fun _ ht => let hg := stage2_global_props hs ht; (hasDerivAt_X_real_t hg.1.1 hg.1.2 (ne_of_lt hg.2.2.2.2.1)).1)
    (fun _ ht => (s5_grid4_props hs (Ioo_subset_Icc_self ht)).1)

lemma dot2_nStar_X_strictMono_t_neg {s : ℝ} (hs : s ∈ Icc (-th_R) th_R) :
    StrictMonoOn (fun t => dot2 nStar_R (X_real s t)) (Icc (-tau_R) 0) := by
  have hO := one_pos_R
  refine strictMonoOn_of_hasDerivAt_pos (f' := fun t => dot2 nStar_R (dXt_real s t))
    (fun t ht => let ht' : t ∈ Icc (-tau_R) tau_R := ⟨ht.1, le_trans ht.2 tau_R_pos.le⟩
      let hg := stage2_global_props hs ht'
      let hX := hasDerivAt_X_real_t hg.1.1 hg.1.2 (ne_of_lt hg.2.2.2.2.1)
      hasDerivAt_dot2_const (f := fun w => X_real s w) nStar_R hX.1 hX.2) ?_
  intro t ht
  have htI : t ∈ Icc (-tau_R) 0 := Ioo_subset_Icc_self ht
  have ht' : t ∈ Icc (-tau_R) tau_R := ⟨htI.1, le_trans htI.2 tau_R_pos.le⟩
  have hks_ex : ∃ ks < 4, inIv s ((ivDivNat (ivScaleInt thIv (Int.ofNat ks - 2)) 2).1,
      (ivDivNat (ivScaleInt thIv (Int.ofNat ks - 2 + 1)) 2).2) := by
    set u : ℝ := (s / th_R + 1) * 2
    have hu0 : 0 ≤ u := by
      have h1 : -1 ≤ s / th_R := by rw [le_div_iff₀ th_R_pos]; linarith only [hs.1]
      dsimp only [u]; linarith only [h1]
    have hu4 : u ≤ 4 := by
      have h1 : s / th_R ≤ 1 := by rw [div_le_iff₀ th_R_pos]; linarith only [hs.2]
      dsimp only [u]; linarith only [h1]
    have hidx : ∃ k < 4, (((Int.ofNat k - 2 : Int) : ℝ) / 2) * th_R ≤ s ∧ s ≤ (((Int.ofNat k - 2 + 1 : Int) : ℝ) / 2) * th_R := by
      by_cases htop : u = 4
      · refine ⟨3, by decide, ?_, ?_⟩
        · have hsR : s = th_R := by
            have h1 : s / th_R = 1 := by dsimp only [u] at htop; linarith only [htop]
            simpa using (div_eq_iff th_R_pos.ne').mp h1
          simp only [Int.ofNat_eq_natCast]; push_cast; linarith only [hsR, th_R_pos]
        · simp only [Int.ofNat_eq_natCast]; push_cast; linarith only [hs.2]
      · set k : Nat := Nat.floor u
        refine ⟨k, (Nat.floor_lt hu0).mpr (lt_of_le_of_ne hu4 htop), ?_, ?_⟩
        · have h1 : ((k : ℝ) - 2) / 2 ≤ s / th_R := by have := Nat.floor_le hu0; dsimp only [u] at this; linarith only [this]
          have := (le_div_iff₀ th_R_pos).mp h1; simp only [Int.ofNat_eq_natCast]; push_cast; linarith only [this]
        · have h1 : s / th_R ≤ ((k : ℝ) - 2 + 1) / 2 := by have := Nat.lt_floor_add_one u; dsimp only [u] at this; linarith only [this]
          have := (div_le_iff₀ th_R_pos).mp h1; simp only [Int.ofNat_eq_natCast]; push_cast; linarith only [this]
    obtain ⟨k, hk, hlo, hhi⟩ := hidx
    refine ⟨k, hk, ?_, ?_⟩
    · have hsc := inIv_divNat (inIv_scaleInt inIv_th (Int.ofNat k - 2)) (by decide : 0 < 2)
      have h1 : (th_R * ((Int.ofNat k - 2 : Int) : ℝ)) / ((2 : Nat) : ℝ) = (((Int.ofNat k - 2 : Int) : ℝ) / 2) * th_R := by push_cast; ring
      rw [h1] at hsc; exact le_trans hsc.1 hlo
    · have hsc := inIv_divNat (inIv_scaleInt inIv_th (Int.ofNat k - 2 + 1)) (by decide : 0 < 2)
      have h1 : (th_R * ((Int.ofNat k - 2 + 1 : Int) : ℝ)) / ((2 : Nat) : ℝ) = (((Int.ofNat k - 2 + 1 : Int) : ℝ) / 2) * th_R := by push_cast; ring
      rw [h1] at hsc; exact le_trans hhi hsc.2
  have hkt_ex : ∃ kt < 4, inIv t ((ivDivNat (ivScaleInt tauIv (Int.ofNat kt - 4)) 4).1,
      (ivDivNat (ivScaleInt tauIv (Int.ofNat kt - 4 + 1)) 4).2) := by
    set u : ℝ := (t / tau_R + 1) * 4
    have hu0 : 0 ≤ u := by
      have h1 : -1 ≤ t / tau_R := by rw [le_div_iff₀ tau_R_pos]; linarith only [htI.1]
      dsimp only [u]; linarith only [h1]
    have hu4 : u < 4 := by have h1 : t / tau_R < 0 := div_neg_of_neg_of_pos ht.2 tau_R_pos; dsimp only [u]; linarith only [h1]
    set k : Nat := Nat.floor u
    have hk_lt : k < 4 := (Nat.floor_lt hu0).mpr hu4
    have hlo : (((Int.ofNat k - 4 : Int) : ℝ) / 4) * tau_R ≤ t := by
      have h1 : ((k : ℝ) - 4) / 4 ≤ t / tau_R := by have := Nat.floor_le hu0; dsimp only [u] at this; linarith only [this]
      have := (le_div_iff₀ tau_R_pos).mp h1; simp only [Int.ofNat_eq_natCast]; push_cast; linarith only [this]
    have hhi : t ≤ (((Int.ofNat k - 4 + 1 : Int) : ℝ) / 4) * tau_R := by
      have h1 : t / tau_R ≤ ((k : ℝ) - 4 + 1) / 4 := by have := Nat.lt_floor_add_one u; dsimp only [u] at this; linarith only [this]
      have := (div_le_iff₀ tau_R_pos).mp h1; simp only [Int.ofNat_eq_natCast]; push_cast; linarith only [this]
    refine ⟨k, hk_lt, ?_, ?_⟩
    · have hsc := inIv_divNat (inIv_scaleInt inIv_tau (Int.ofNat k - 4)) (by decide : 0 < 4)
      have h1 : (tau_R * ((Int.ofNat k - 4 : Int) : ℝ)) / ((4 : Nat) : ℝ) = (((Int.ofNat k - 4 : Int) : ℝ) / 4) * tau_R := by push_cast; ring
      rw [h1] at hsc; exact le_trans hsc.1 hlo
    · have hsc := inIv_divNat (inIv_scaleInt inIv_tau (Int.ofNat k - 4 + 1)) (by decide : 0 < 4)
      have h1 : (tau_R * ((Int.ofNat k - 4 + 1 : Int) : ℝ)) / ((4 : Nat) : ℝ) = (((Int.ofNat k - 4 + 1 : Int) : ℝ) / 4) * tau_R := by push_cast; ring
      rw [h1] at hsc; exact le_trans hhi hsc.2
  obtain ⟨ks, hks, hs_in⟩ := hks_ex
  obtain ⟨kt, hkt, ht_in⟩ := hkt_ex
  have hc := checkAllRange_sound (checkAllRange_sound s5_nStar_neg_grid ks hks) kt hkt
  dsimp only at hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have hJ := inVec2_X_jac_mvf hs_in ht_in hc.1.1
  have hL_in := inVec2_L_real hs_in hc.1.2
  have hN_in := inVec2_N_real ht_in
  have hcr_neg : cross2 (X_real s t - L_real s) nStar_R < 0 :=
    lt_of_le_of_lt (inIv_v2Cross (inVec2_sub hJ.2.1 hL_in) inVec2_nStar).2
      (div_neg_of_neg_of_pos (by exact_mod_cast hc.2.1) hO)
  have hdn_pos : 0 < dot2 (X_real s t - N_real t) uME_R :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast hc.2.2) hO)
      (inIv_v2Dot (inVec2_sub hJ.2.1 hN_in) inVec2_uME).1
  have hdet_neg : cross2 (X_real s t - L_real s) (X_real s t - N_real t) < 0 := hJ.1
  have hid : dot2 nStar_R (dXt_real s t) =
      (dot2 (X_real s t - N_real t) uME_R / cross2 (X_real s t - L_real s) (X_real s t - N_real t)) *
      cross2 (X_real s t - L_real s) nStar_R := by
    dsimp only [dXt_real, dot2, cross2]; ring
  rw [hid]
  exact mul_pos_of_neg_of_neg (div_neg_of_pos_of_neg hdn_pos hdet_neg) hcr_neg

lemma dot2_nStar_X_zero_gt_cStar {t : ℝ} (ht : t ∈ Icc (0 : ℝ) tau_R) :
    cStar_R < dot2 nStar_R (X_real 0 t) := by
  have hO := one_pos_R
  have hs0 : (0 : ℝ) ∈ Icc (-th_R) th_R := ⟨by linarith only [th_R_pos], th_R_pos.le⟩
  have ht0 : (0 : ℝ) ∈ Icc (-tau_R) tau_R := ⟨by linarith only [tau_R_pos], tau_R_pos.le⟩
  have ht1 : tau_R ∈ Icc (-tau_R) tau_R := ⟨by linarith only [tau_R_pos], le_refl _⟩
  have ht_mem : t ∈ Icc (-tau_R) tau_R := ⟨by linarith only [ht.1, tau_R_pos], ht.2⟩
  set A := X_real 0 0; set B := X_real 0 tau_R; set z := X_real 0 t; set C := L_real 0
  have hA_c : ‖A - C‖ = 1 :=
    (circleCircleReal_dist (c1 := L_real 0) (c2 := N_real 0) (flip := true)
      (stage2_global_props hs0 ht0).1.1 (stage2_global_props hs0 ht0).1.2.le).1
  have hB_c : ‖B - C‖ = 1 :=
    (circleCircleReal_dist (c1 := L_real 0) (c2 := N_real tau_R) (flip := true)
      (stage2_global_props hs0 ht1).1.1 (stage2_global_props hs0 ht1).1.2.le).1
  have hz_c : ‖z - C‖ = 1 :=
    (circleCircleReal_dist (c1 := L_real 0) (c2 := N_real t) (flip := true)
      (stage2_global_props hs0 ht_mem).1.1 (stage2_global_props hs0 ht_mem).1.2.le).1
  have hAB_lt : A.re < B.re := X_real_re_strictMono_t hs0 ht0 ht1 tau_R_pos
  have hAz : A.re ≤ z.re := (X_real_re_strictMono_t hs0).monotoneOn ht0 ht_mem ht.1
  have hzB : z.re ≤ B.re := (X_real_re_strictMono_t hs0).monotoneOn ht_mem ht1 ht.2
  have hAy : C.im < A.im := (s5_grid4_props hs0 ht0).2.2.2.1
  have hBy : C.im < B.im := (s5_grid4_props hs0 ht1).2.2.2.1
  have hzy : C.im < z.im := (s5_grid4_props hs0 ht_mem).2.2.2.1
  set u : ℝ := (z.re - A.re) / (B.re - A.re)
  have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hAz) (sub_pos.mpr hAB_lt).le
  have hu1 : u ≤ 1 := (div_le_one (sub_pos.mpr hAB_lt)).mpr (by linarith only [hzB])
  set w : Plane := (1 - u) • A + u • B
  have hw_re : w.re = z.re := by
    dsimp only [w, u]; simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
    have hne : B.re - A.re ≠ 0 := (sub_pos.mpr hAB_lt).ne'
    field_simp [hne]; ring
  have hw_im_gt : C.im < w.im := by
    dsimp only [w]; simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
    by_cases h0 : u = 0
    · rw [h0]; linarith only [hAy]
    · have hp : 0 < u := lt_of_le_of_ne hu0 (Ne.symm h0)
      nlinarith only [hp, hu1, hAy, hBy]
  have hw_norm : ‖w - C‖ ≤ 1 := by
    have hsp : w - C = (1 - u) • (A - C) + u • (B - C) := by dsimp only [w]; module
    rw [hsp]
    calc ‖(1 - u) • (A - C) + u • (B - C)‖
        ≤ ‖(1 - u) • (A - C)‖ + ‖u • (B - C)‖ := norm_add_le _ _
      _ = (1 - u) * ‖A - C‖ + u * ‖B - C‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith only [hu1]), Real.norm_of_nonneg hu0]
      _ = 1 := by rw [hA_c, hB_c]; ring
  have hw_im_le : w.im ≤ z.im := by
    have h1 : ‖w - C‖ ^ 2 ≤ ‖z - C‖ ^ 2 := by rw [hz_c]; nlinarith only [hw_norm, norm_nonneg (w - C)]
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
        Complex.sub_re, Complex.sub_im, Complex.sub_re, Complex.sub_im, hw_re] at h1
    nlinarith only [h1, hw_im_gt, hzy]
  have hny_pos : (0 : ℝ) < nStar_R.im := by unfold nStar_R; norm_num
  have hA_gt : cStar_R < dot2 nStar_R A := by
    change cStar_R < dot2 nStar_R X00_R
    have hR : (CSTAR_IV.2 : ℝ) / (ONE : ℝ) < ((v2Dot NSTAR_IV X00Iv).1 : ℝ) / (ONE : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hO]; exact_mod_cast s5_X00_nStar_gt
    linarith only [inIv_cStar.2, hR, (inIv_v2Dot inVec2_nStar inVec2_X00).1]
  have hB_gt : cStar_R < dot2 nStar_R B := by
    have h0iv : inIv (0 : ℝ) ZERO_IV := ⟨by unfold ZERO_IV; norm_num, by unfold ZERO_IV; norm_num⟩
    have hB_in : inVec2 B (X_iv ZERO_IV tauIv).1 := inVec2_X_real h0iv inIv_tau s5_X0tau_ok
    have hR : (CSTAR_IV.2 : ℝ) / (ONE : ℝ) < ((v2Dot NSTAR_IV (X_iv ZERO_IV tauIv).1).1 : ℝ) / (ONE : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hO]; exact_mod_cast s5_X0tau_nStar_gt
    linarith only [inIv_cStar.2, hR, (inIv_v2Dot inVec2_nStar hB_in).1]
  have hdw : dot2 nStar_R w = (1 - u) * dot2 nStar_R A + u * dot2 nStar_R B := by
    dsimp only [w]; unfold dot2; simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring
  have hdw_gt : cStar_R < dot2 nStar_R w := by
    rw [hdw]
    by_cases h0 : u = 0
    · rw [h0]; linarith only [hA_gt]
    · have hp : 0 < u := lt_of_le_of_ne hu0 (Ne.symm h0)
      nlinarith only [hp, hu1, hA_gt, hB_gt]
  have hdz_ge : dot2 nStar_R w ≤ dot2 nStar_R z := by
    unfold dot2; rw [hw_re]; nlinarith only [hny_pos, hw_im_le]
  linarith only [hdw_gt, hdz_ge]

lemma t_of_lam_nonneg {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) : 0 ≤ t_of_lam lam := by
  have hO := one_pos_R
  have hsp := st_of_lam_spec hlam
  have hge1 : 1 ≤ ‖p_lam lam - N_real 0‖ ^ 2 := by
    have hmono : StrictMonoOn (fun u => ‖p_lam u - N_real 0‖ ^ 2) (Icc (0 : ℝ) 1) := by
      refine strictMonoOn_of_hasDerivAt_pos (f' := fun u => 2 * dot2 (p_lam u - N_real 0) vXT_R) ?_ ?_
      · intro u _
        have hre : HasDerivAt (fun x => (p_lam x).re - (N_real 0).re) vXT_R.re u := by
          have h1 := ((hasDerivAt_const u X00_R.re).add ((hasDerivAt_id u).mul_const vXT_R.re)).sub_const (N_real 0).re
          convert h1 using 1
          · funext x; unfold p_lam; simp [Complex.add_re]
          · ring
        have him : HasDerivAt (fun x => (p_lam x).im - (N_real 0).im) vXT_R.im u := by
          have h1 := ((hasDerivAt_const u X00_R.im).add ((hasDerivAt_id u).mul_const vXT_R.im)).sub_const (N_real 0).im
          convert h1 using 1
          · funext x; unfold p_lam; simp [Complex.add_im]
          · ring
        convert (hre.pow 2).add (him.pow 2) using 1
        · funext x; rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
          simp only [Pi.add_apply, Pi.pow_apply]; ring
        · unfold dot2; simp only [Complex.sub_re, Complex.sub_im]; norm_num; ring
      · intro u hu
        have hp := inVec2_p_lam (Ioo_subset_Icc_self hu)
        have hN0 : inVec2 (N_real 0) (N_iv ZERO_IV) := inVec2_N_real ⟨by unfold ZERO_IV; norm_num, by unfold ZERO_IV; norm_num⟩
        have hpos : 0 < dot2 (p_lam u - N_real 0) vXT_R :=
          lt_of_lt_of_le (div_pos (by exact_mod_cast s5_pN0_vXT_pos) hO) (inIv_v2Dot (inVec2_sub hp hN0) inVec2_vXT).1
        linarith only [hpos]
    have h0eq : ‖p_lam 0 - N_real 0‖ ^ 2 = 1 := by
      have h0 := st_of_lam_spec ⟨le_refl (0 : ℝ), zero_le_one⟩
      rw [st_of_lam_zero.2] at h0; rw [h0.2.2.2]; norm_num
    have := hmono.monotoneOn ⟨le_refl _, zero_le_one⟩ hlam hlam.1
    linarith only [h0eq, this]
  by_contra hlt; push Not at hlt
  have hanti := norm_p_lam_N_strictAnti hlam hsp.2.1 ⟨by linarith only [tau_R_pos], tau_R_pos.le⟩ hlt
  have heq1 : ‖p_lam lam - N_real (t_of_lam lam)‖ ^ 2 = 1 := by rw [hsp.2.2.2]; norm_num
  linarith only [hanti, heq1, hge1]

lemma s_of_lam_nonneg {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) : 0 ≤ s_of_lam lam := by
  have hO := one_pos_R
  have hsp := st_of_lam_spec hlam
  have hle1 : ‖p_lam lam - L_real 0‖ ^ 2 ≤ 1 := by
    have hanti : StrictAntiOn (fun u => ‖p_lam u - L_real 0‖ ^ 2) (Icc (0 : ℝ) 1) := by
      refine strictAntiOn_of_hasDerivAt_neg (f' := fun u => 2 * dot2 (p_lam u - L_real 0) vXT_R) ?_ ?_
      · intro u _
        have hre : HasDerivAt (fun x => (p_lam x).re - (L_real 0).re) vXT_R.re u := by
          have h1 := ((hasDerivAt_const u X00_R.re).add ((hasDerivAt_id u).mul_const vXT_R.re)).sub_const (L_real 0).re
          convert h1 using 1
          · funext x; unfold p_lam; simp [Complex.add_re]
          · ring
        have him : HasDerivAt (fun x => (p_lam x).im - (L_real 0).im) vXT_R.im u := by
          have h1 := ((hasDerivAt_const u X00_R.im).add ((hasDerivAt_id u).mul_const vXT_R.im)).sub_const (L_real 0).im
          convert h1 using 1
          · funext x; unfold p_lam; simp [Complex.add_im]
          · ring
        convert (hre.pow 2).add (him.pow 2) using 1
        · funext x; rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
          simp only [Pi.add_apply, Pi.pow_apply]; ring
        · unfold dot2; simp only [Complex.sub_re, Complex.sub_im]; norm_num; ring
      · intro u hu
        have hp := inVec2_p_lam (Ioo_subset_Icc_self hu)
        have hL0 : inVec2 (L_real 0) (L_iv ZERO_IV).1 := inVec2_L_real ⟨by unfold ZERO_IV; norm_num, by unfold ZERO_IV; norm_num⟩ s5_L0_ok
        have hneg : dot2 (p_lam u - L_real 0) vXT_R < 0 :=
          lt_of_le_of_lt (inIv_v2Dot (inVec2_sub hp hL0) inVec2_vXT).2 (div_neg_of_neg_of_pos (by exact_mod_cast s5_pL0_vXT_neg) hO)
        linarith only [hneg]
    have h0eq : ‖p_lam 0 - L_real 0‖ ^ 2 = 1 := by
      have h0 := st_of_lam_spec ⟨le_refl (0 : ℝ), zero_le_one⟩
      rw [st_of_lam_zero.1] at h0; rw [h0.2.2.1]; norm_num
    have := hanti.antitoneOn ⟨le_refl _, zero_le_one⟩ hlam hlam.1
    linarith only [h0eq, this]
  by_contra hlt; push Not at hlt
  have hmono := norm_p_lam_L_strictMono hlam hsp.1 ⟨by linarith only [th_R_pos], th_R_pos.le⟩ hlt
  have heq1 : ‖p_lam lam - L_real (s_of_lam lam)‖ ^ 2 = 1 := by rw [hsp.2.2.1]; norm_num
  linarith only [hmono, heq1, hle1]

lemma dot2_nStar_X_ge_cStar_of_t_ge {s t0 t : ℝ}
    (hs : s ∈ Icc (-th_R) 0) (ht0 : t0 ∈ Icc (-tau_R) 0) (ht : t ∈ Icc (-tau_R) tau_R)
    (hle : t0 ≤ t) (h0 : cStar_R ≤ dot2 nStar_R (X_real s t0)) :
    cStar_R ≤ dot2 nStar_R (X_real s t) := by
  have hsI : s ∈ Icc (-th_R) th_R := ⟨hs.1, le_trans hs.2 th_R_pos.le⟩
  by_cases ht_le : t ≤ 0
  · exact le_trans h0 ((dot2_nStar_X_strictMono_t_neg hsI).monotoneOn ht0 ⟨ht.1, ht_le⟩ hle)
  · push Not at ht_le
    exact le_trans (dot2_nStar_X_zero_gt_cStar ⟨ht_le.le, ht.2⟩).le
      (dot2_nStar_X_anti_s ht hsI ⟨by linarith only [th_R_pos], th_R_pos.le⟩ hs.2)

lemma dot2_nStar_X_gt_cStar_of_t_gt {s t0 t : ℝ}
    (hs : s ∈ Icc (-th_R) 0) (ht0 : t0 ∈ Icc (-tau_R) 0) (ht : t ∈ Icc (-tau_R) tau_R)
    (hlt : t0 < t) (h0 : cStar_R ≤ dot2 nStar_R (X_real s t0)) :
    cStar_R < dot2 nStar_R (X_real s t) := by
  have hsI : s ∈ Icc (-th_R) th_R := ⟨hs.1, le_trans hs.2 th_R_pos.le⟩
  by_cases ht_le : t ≤ 0
  · exact lt_of_le_of_lt h0 (dot2_nStar_X_strictMono_t_neg hsI ht0 ⟨ht.1, ht_le⟩ hlt)
  · push Not at ht_le
    exact lt_of_lt_of_le (dot2_nStar_X_zero_gt_cStar ⟨ht_le.le, ht.2⟩)
      (dot2_nStar_X_anti_s ht hsI ⟨by linarith only [th_R_pos], th_R_pos.le⟩ hs.2)

lemma cross2_vLT_X_strictAnti_t {s : ℝ} (hs : s ∈ Icc (-th_R) th_R) :
    StrictAntiOn (fun t => cross2 vLT_R (X_real s t - Lth_R)) (Icc (-tau_R) tau_R) := by
  refine strictAntiOn_of_hasDerivAt_neg (f' := fun t => cross2 vLT_R (dXt_real s t)) ?_ ?_
  · intro t ht
    have hg := stage2_global_props hs ht
    have hX := hasDerivAt_X_real_t hg.1.1 hg.1.2 (ne_of_lt hg.2.2.2.2.1)
    have h1 := ((hX.2.sub_const Lth_R.im).const_mul vLT_R.re).sub ((hX.1.sub_const Lth_R.re).const_mul vLT_R.im)
    convert h1 using 1
    · funext w; unfold cross2; simp [Complex.sub_re, Complex.sub_im]
    · unfold cross2; ring
  · intro t ht; exact (s5_grid4_props hs (Ioo_subset_Icc_self ht)).2.2.1

private lemma norm_X_sub_L_gt_one_of_lt {s t w : ℝ}
    (hs : s ∈ Icc (-th_R) th_R) (ht : t ∈ Icc (-tau_R) tau_R) (hw : w ∈ Icc (-th_R) th_R)
    (hlt : s < w) : 1 < ‖X_real s t - L_real w‖ ^ 2 := by
  have hL_anti_uDC : StrictAntiOn (fun u => dot2 (L_real u) uDC_R) (Icc (-th_R) th_R) := by
    refine strictAntiOn_of_hasDerivAt_neg (f' := fun u => dot2 (dL_real u) uDC_R) ?_ ?_
    · intro u _
      have hL := hasDerivAt_L_real u
      convert (hL.1.mul_const uDC_R.re).add (hL.2.mul_const uDC_R.im) using 1
      · funext x; dsimp only [Pi.add_apply]; unfold dot2; ring
      · unfold dot2 dL_real; dsimp only
    · intro u hu; exact (stage2_global_props (Ioo_subset_Icc_self hu) ht).2.2.1
  have hL_mono : StrictMonoOn (fun u => ‖X_real s t - L_real u‖ ^ 2) (Icc s w) := by
    refine strictMonoOn_of_hasDerivAt_pos (f' := fun u => -2 * dot2 (X_real s t - L_real u) (dL_real u)) ?_ ?_
    · intro u _
      have hL := hasDerivAt_L_real u
      have hsum := (HasDerivAt.pow ((hasDerivAt_const u (X_real s t).re).sub hL.1) 2).add
                   (HasDerivAt.pow ((hasDerivAt_const u (X_real s t).im).sub hL.2) 2)
      convert hsum using 1
      · funext x; rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
        simp only [Pi.add_apply, Pi.pow_apply, Pi.sub_apply]; ring
      · unfold dot2 dL_real; simp only [Complex.sub_re, Complex.sub_im]; norm_num; ring
    · intro u hu
      have huI : u ∈ Icc (-th_R) th_R := ⟨le_trans hs.1 hu.1.le, le_trans hu.2.le hw.2⟩
      have h1 : 0 ≤ dot2 (X_real s t - L_real s) uDC_R := dot2_X_sub_L_uDC_nonneg hs ht
      have h2 : 0 < dot2 (L_real s - L_real u) uDC_R := by
        rw [dot2_sub_left]; linarith only [hL_anti_uDC hs huI hu.1]
      have hsp : X_real s t - L_real u = (X_real s t - L_real s) + (L_real s - L_real u) := by ring
      have huDC_pos : 0 < dot2 (X_real s t - L_real u) uDC_R := by
        rw [hsp, dot2_add_left]; linarith only [h1, h2]
      have hsin := (stage2_global_props huI ht).2.1
      rw [dL_real_eq_smul_uDC, dot2_smul_right]
      have hfac : (2 / Real.sqrt 3) * Real.sin (-(Real.pi / 6) - u) < 0 :=
        mul_neg_of_pos_of_neg (div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))) hsin
      nlinarith only [huDC_pos, hfac]
  have hg := stage2_global_props hs ht
  have h1eq : ‖X_real s t - L_real s‖ ^ 2 = 1 := by
    have hcc := (circleCircleReal_dist (c1 := L_real s) (c2 := N_real t) (flip := true) hg.1.1 hg.1.2.le).1
    unfold X_real; rw [hcc]; norm_num
  have hlt2 := hL_mono ⟨le_refl _, hlt.le⟩ ⟨hlt.le, le_refl _⟩ hlt
  dsimp only at hlt2; linarith only [h1eq, hlt2]

private lemma Lth_im_lt_X_im {s t : ℝ} (hs : s ∈ Icc (-th_R) th_R) (ht : t ∈ Icc (-tau_R) tau_R) :
    Lth_R.im < (X_real s t).im := by
  have hL_im_anti : StrictAntiOn (fun u => (L_real u).im) (Icc (-th_R) th_R) := by
    refine strictAntiOn_of_hasDerivAt_neg (f' := fun u => (dL_real u).im) (fun u _ => (hasDerivAt_L_real u).2) ?_
    intro u hu
    have hsin := (stage2_global_props (Ioo_subset_Icc_self hu) ht).2.1
    unfold dL_real; dsimp only
    exact div_neg_of_neg_of_pos hsin (Real.sqrt_pos.mpr (by norm_num))
  have h1 : Lth_R.im ≤ (L_real s).im := hL_im_anti.antitoneOn hs ⟨by linarith only [th_R_pos], le_refl _⟩ hs.2
  have h2 : (L_real s).im < (X_real s t).im := (s5_grid4_props hs ht).2.2.2.1
  linarith only [h1, h2]

lemma vertical_st_mono {s1 t1 s2 t2 : ℝ}
    (hs1 : s1 ∈ Icc (-th_R) th_R) (ht1 : t1 ∈ Icc (-tau_R) tau_R)
    (hs2 : s2 ∈ Icc (-th_R) th_R) (ht2 : t2 ∈ Icc (-tau_R) tau_R)
    (hre : (X_real s1 t1).re = (X_real s2 t2).re)
    (him : (X_real s1 t1).im < (X_real s2 t2).im) :
    s2 < s1 ∧ t1 < t2 := by
  have hg1 := stage2_global_props hs1 ht1
  have hg2 := stage2_global_props hs2 ht2
  have hcc1 := circleCircleReal_dist (c1 := L_real s1) (c2 := N_real t1) (flip := true) hg1.1.1 hg1.1.2.le
  have hcc2 := circleCircleReal_dist (c1 := L_real s2) (c2 := N_real t2) (flip := true) hg2.1.1 hg2.1.2.le
  have hy1 := (s5_grid4_props hs1 ht1).2.2.2
  have hL_gt : 1 < ‖X_real s2 t2 - L_real s1‖ ^ 2 := by
    have heq1 : ‖X_real s1 t1 - L_real s1‖ ^ 2 = 1 := by rw [X_real, hcc1.1]; norm_num
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at heq1 ⊢
    rw [← hre]; nlinarith only [heq1, him, hy1.1]
  have hs2_lt : s2 < s1 := by
    by_contra hle; push Not at hle
    have hL_anti_uDC : StrictAntiOn (fun s => dot2 (L_real s) uDC_R) (Icc (-th_R) th_R) := by
      refine strictAntiOn_of_hasDerivAt_neg (f' := fun s => dot2 (dL_real s) uDC_R) ?_ ?_
      · intro s _
        have hL := hasDerivAt_L_real s
        convert (hL.1.mul_const uDC_R.re).add (hL.2.mul_const uDC_R.im) using 1
        · funext x; dsimp only [Pi.add_apply]; unfold dot2; ring
        · unfold dot2 dL_real; dsimp only
      · intro s hs; exact (stage2_global_props (Ioo_subset_Icc_self hs) ht2).2.2.1
    have hL_mono : StrictMonoOn (fun s => ‖X_real s2 t2 - L_real s‖ ^ 2) (Icc s1 s2) := by
      refine strictMonoOn_of_hasDerivAt_pos (f' := fun s => -2 * dot2 (X_real s2 t2 - L_real s) (dL_real s)) ?_ ?_
      · intro s _
        have hL := hasDerivAt_L_real s
        have hsum := (HasDerivAt.pow ((hasDerivAt_const s (X_real s2 t2).re).sub hL.1) 2).add
                     (HasDerivAt.pow ((hasDerivAt_const s (X_real s2 t2).im).sub hL.2) 2)
        convert hsum using 1
        · funext x; rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
          simp only [Pi.add_apply, Pi.pow_apply, Pi.sub_apply]; ring
        · unfold dot2 dL_real; simp only [Complex.sub_re, Complex.sub_im]; norm_num; ring
      · intro s hs
        have hsI : s ∈ Icc (-th_R) th_R := ⟨le_trans hs1.1 hs.1.le, le_trans hs.2.le hs2.2⟩
        have h1 : 0 ≤ dot2 (X_real s1 t1 - L_real s1) uDC_R := dot2_X_sub_L_uDC_nonneg hs1 ht1
        have h2 : 0 ≤ dot2 (L_real s1 - L_real s) uDC_R := by
          rw [dot2_sub_left]; linarith only [hL_anti_uDC.antitoneOn hs1 hsI hs.1.le]
        have h3 : dot2 (X_real s2 t2 - X_real s1 t1) uDC_R = ((X_real s2 t2).im - (X_real s1 t1).im) / 2 := by
          unfold dot2 uDC_R; simp only [Complex.sub_re, Complex.sub_im]; rw [hre]; ring
        have hsp : X_real s2 t2 - L_real s = (X_real s1 t1 - L_real s1) + (X_real s2 t2 - X_real s1 t1) + (L_real s1 - L_real s) := by ring
        have huDC_pos : 0 < dot2 (X_real s2 t2 - L_real s) uDC_R := by
          rw [hsp, dot2_add_left, dot2_add_left, h3]; linarith only [h1, h2, him]
        have hsin := (stage2_global_props hsI ht2).2.1
        rw [dL_real_eq_smul_uDC, dot2_smul_right]
        have hfac : (2 / Real.sqrt 3) * Real.sin (-(Real.pi / 6) - s) < 0 :=
          mul_neg_of_pos_of_neg (div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))) hsin
        nlinarith only [huDC_pos, hfac]
    have h1 := hL_mono.monotoneOn ⟨le_refl _, hle⟩ ⟨hle, le_refl _⟩ hle
    have heq2 : ‖X_real s2 t2 - L_real s2‖ ^ 2 = 1 := by rw [X_real, hcc2.1]; norm_num
    linarith only [h1, hL_gt, heq2]
  have hN_gt : 1 < ‖X_real s2 t2 - N_real t1‖ ^ 2 := by
    have heq1 : ‖X_real s1 t1 - N_real t1‖ ^ 2 = 1 := by rw [X_real, hcc1.2]; norm_num
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at heq1 ⊢
    rw [← hre]; nlinarith only [heq1, him, hy1.2]
  have hN_anti : StrictAntiOn (fun t => ‖X_real s2 t2 - N_real t‖ ^ 2) (Icc (-tau_R) tau_R) := by
    refine strictAntiOn_of_hasDerivAt_neg (f' := fun t => -2 * dot2 (X_real s2 t2 - N_real t) uME_R) ?_ ?_
    · intro t _
      have hN_re : HasDerivAt (fun x => (N_real x).re) uME_R.re t := by
        convert (hasDerivAt_const t Mmid_R.re).add ((hasDerivAt_id t).mul_const uME_R.re) using 1
        · funext x; unfold N_real; simp [Complex.add_re]
        · ring
      have hN_im : HasDerivAt (fun x => (N_real x).im) uME_R.im t := by
        convert (hasDerivAt_const t Mmid_R.im).add ((hasDerivAt_id t).mul_const uME_R.im) using 1
        · funext x; unfold N_real; simp [Complex.add_im]
        · ring
      have hsum := (HasDerivAt.pow ((hasDerivAt_const t (X_real s2 t2).re).sub hN_re) 2).add
                   (HasDerivAt.pow ((hasDerivAt_const t (X_real s2 t2).im).sub hN_im) 2)
      convert hsum using 1
      · funext x; rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
        simp only [Pi.add_apply, Pi.pow_apply, Pi.sub_apply]; ring
      · unfold dot2; simp only [Complex.sub_re, Complex.sub_im]; norm_num; ring
    · intro t ht; linarith only [hg2.2.2.2.1 t (Ioo_subset_Icc_self ht)]
  have ht1_lt : t1 < t2 := by
    by_contra hle; push Not at hle
    have h1 := hN_anti.antitoneOn ht2 ht1 hle
    have heq2 : ‖X_real s2 t2 - N_real t2‖ ^ 2 = 1 := by rw [X_real, hcc2.2]; norm_num
    linarith only [h1, hN_gt, heq2]
  exact ⟨hs2_lt, ht1_lt⟩

lemma inAH_st_neg_iff_of_lam {s t lam : ℝ}
    (hs : s ∈ Icc (-th_R) th_R) (hs_neg : s < 0) (ht : t ∈ Icc (-tau_R) tau_R)
    (hlam : lam ∈ Icc (0 : ℝ) 1) (hseq : s_of_lam lam = -s) :
    inAH_st s t ↔ -t_of_lam lam < t := by
  have hsp := st_of_lam_spec hlam
  have hpX : p_lam lam = X_real (-s) (t_of_lam lam) := by rw [← hseq]; exact p_lam_eq_X hlam
  have hnb_eq : dot2 nBase_R (X_real (-s) (t_of_lam lam)) = cBase_R := by
    rw [← hpX]
    have hsp : p_lam lam = Tah_R + (1 - lam) • (X00_R - Tah_R) := by unfold p_lam vXT_R; module
    rw [hsp, dot2_add_right, dot2_smul_right, dot2_nBase_Tah]
    have hp : dot2 nBase_R (X00_R - Tah_R) = 0 := Tah_dist_and_perp.2
    rw [hp]; ring
  have hcr_nn : 0 ≤ cross2 vLT_R (X_real (-s) (t_of_lam lam) - Lth_R) := by
    rw [← hpX]; unfold p_lam
    have hsplit : X00_R + lam • vXT_R - Lth_R = (1 - lam) • (X00_R - Tah_R) + (Tah_R - Lth_R) := by
      unfold vXT_R; module
    have hvLT_eq : vLT_R = Tah_R - Lth_R := rfl
    have hcr_self : cross2 vLT_R (Tah_R - Lth_R) = 0 := by rw [← hvLT_eq]; exact cross2_self vLT_R
    have hcr_X00 : 0 < cross2 vLT_R (X00_R - Tah_R) := by
      have hp : (v2Cross vLTIv (v2Sub X00Iv TahIv)).1 > 0 := by decide +kernel
      exact lt_of_lt_of_le (div_pos (by exact_mod_cast hp) one_pos_R)
        (inIv_v2Cross inVec2_vLT (inVec2_sub inVec2_X00 inVec2_Tah)).1
    have hlin : cross2 vLT_R ((1 - lam) • (X00_R - Tah_R) + (Tah_R - Lth_R)) =
        (1 - lam) * cross2 vLT_R (X00_R - Tah_R) + cross2 vLT_R (Tah_R - Lth_R) := by
      unfold cross2; simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring
    rw [hsplit, hlin, hcr_self, add_zero]
    exact mul_nonneg (by linarith only [hlam.2]) hcr_X00.le
  have hms : -s ∈ Icc (-th_R) th_R := ⟨by linarith only [hs.2], by linarith only [hs.1]⟩
  have hmt : -t ∈ Icc (-tau_R) tau_R := ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
  unfold inAH_st; simp only [not_lt.mpr hs_neg.le, hs_neg, ↓reduceIte]
  constructor
  · intro hbel
    by_contra hle; push Not at hle
    have hbel_p := below_GammaR_downward_closed hms hms hmt hsp.2.1 (le_refl (-s)) (by linarith only [hle]) hbel
    linarith only [hbel_p.2, hnb_eq]
  · intro hgt
    have hlt_t : -t < t_of_lam lam := by linarith only [hgt]
    have hcr_pos : 0 < cross2 vLT_R (X_real (-s) (-t) - Lth_R) :=
      lt_of_le_of_lt hcr_nn (cross2_vLT_X_strictAnti_t hms hmt hsp.2.1 hlt_t)
    have hnb_lt : dot2 nBase_R (X_real (-s) (-t)) < cBase_R := by
      rcases lt_or_eq_of_le hms.2 with hms_lt | hms_eq
      · have hmono : StrictMonoOn (fun v => dot2 nBase_R (X_real (-s) v)) (Icc (-t) (t_of_lam lam)) := by
          refine strictMonoOn_of_hasDerivAt_pos (f' := fun v => dot2 nBase_R (dXt_real (-s) v)) ?_ ?_
          · intro v hv
            have hvI : v ∈ Icc (-tau_R) tau_R := ⟨le_trans hmt.1 hv.1, le_trans hv.2 hsp.2.1.2⟩
            have hg := stage2_global_props hms hvI
            have hX := hasDerivAt_X_real_t hg.1.1 hg.1.2 (ne_of_lt hg.2.2.2.2.1)
            exact hasDerivAt_dot2_const (f := fun w => X_real (-s) w) nBase_R hX.1 hX.2
          · intro v hv
            have hvI : v ∈ Icc (-tau_R) tau_R := ⟨le_trans hmt.1 hv.1.le, le_trans hv.2.le hsp.2.1.2⟩
            have hcr_v : 0 ≤ cross2 vLT_R (X_real (-s) v - Lth_R) :=
              le_of_lt (lt_of_le_of_lt hcr_nn (cross2_vLT_X_strictAnti_t hms hvI hsp.2.1 hv.2))
            have hO := one_pos_R
            have hg := stage2_global_props hms hvI
            have hdot_eq : dot2 nBase_R (dXt_real (-s) v) =
                (dot2 (X_real (-s) v - N_real v) uME_R / (-cross2 (X_real (-s) v - L_real (-s)) (X_real (-s) v - N_real v))) *
                cross2 nBase_R (X_real (-s) v - L_real (-s)) := by
              have hdet_ne : cross2 (X_real (-s) v - L_real (-s)) (X_real (-s) v - N_real v) ≠ 0 := ne_of_lt hg.2.2.2.2.1
              unfold cross2 at hdet_ne; dsimp only [dXt_real, dot2, cross2]
              field_simp [hdet_ne]; ring
            rw [hdot_eq]
            have hfac : 0 < dot2 (X_real (-s) v - N_real v) uME_R / (-cross2 (X_real (-s) v - L_real (-s)) (X_real (-s) v - N_real v)) :=
              div_pos (hg.2.2.2.1 v hvI) (by linarith only [hg.2.2.2.2.1])
            have hcr_L : 0 < cross2 nBase_R (Lth_R - L_real (-s)) := by
              have hs2 := stage2_ok; unfold checkStage2 at hs2; simp only [Bool.and_eq_true, decide_eq_true_eq] at hs2
              have hneg_uDC : inVec2 (-uDC_R) (v2Neg uDCIv) := ⟨inIv_neg inVec2_uDC.1, inIv_neg inVec2_uDC.2⟩
              have hcr_neg_uDC : 0 < cross2 nBase_R (-uDC_R) :=
                lt_of_lt_of_le (div_pos (by exact_mod_cast hs2.1.2.2) hO) (inIv_v2Cross inVec2_nBase hneg_uDC).1
              have hCD_diff : dot2 nCD_R (Lth_R - L_real (-s)) = 0 := by
                unfold Lth_R; rw [dot2_sub_right, L_real_on_CD, L_real_on_CD, sub_self]
              have hc_pos : 0 < dot2 (L_real (-s) - Lth_R) uDC_R := by
                have hL_anti : StrictAntiOn (fun x => dot2 (L_real x) uDC_R) (Icc (-s) th_R) := by
                  refine strictAntiOn_of_hasDerivAt_neg (f' := fun x => dot2 (dL_real x) uDC_R) ?_ ?_
                  · intro x _
                    have hL := hasDerivAt_L_real x
                    convert (hL.1.mul_const uDC_R.re).add (hL.2.mul_const uDC_R.im) using 1
                    · funext y; dsimp only [Pi.add_apply]; unfold dot2; ring
                    · unfold dot2 dL_real; dsimp only
                  · intro x hx; exact (stage2_global_props ⟨le_trans hms.1 hx.1.le, hx.2.le⟩ hvI).2.2.1
                have := hL_anti ⟨le_refl _, hms_lt.le⟩ ⟨hms_lt.le, le_refl _⟩ hms_lt
                unfold Lth_R; rw [dot2_sub_left]; dsimp only at this; linarith only [this]
              have hvec : Lth_R - L_real (-s) = (dot2 (L_real (-s) - Lth_R) uDC_R) • (-uDC_R) := by
                have hs3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
                have hc : Real.cos (-Real.pi / 3) = 1 / 2 := by rw [show -Real.pi / 3 = -(Real.pi / 3) by ring, Real.cos_neg, Real.cos_pi_div_three]
                have hsi : Real.sin (-Real.pi / 3) = -(Real.sqrt 3 / 2) := by rw [show -Real.pi / 3 = -(Real.pi / 3) by ring, Real.sin_neg, Real.sin_pi_div_three]
                unfold dot2 nCD_R unitVec at hCD_diff; rw [hc, hsi] at hCD_diff
                simp only [Complex.sub_re, Complex.sub_im] at hCD_diff
                apply Complex.ext
                · simp only [Complex.smul_re, smul_eq_mul, Complex.neg_re, dot2, uDC_R, Complex.sub_re, Complex.sub_im]
                  linear_combination (1 / 2) * hCD_diff - ((Lth_R.re - (L_real (-s)).re) / 4) * hs3sq
                · simp only [Complex.smul_im, smul_eq_mul, Complex.neg_im, dot2, uDC_R, Complex.sub_re, Complex.sub_im]
                  linear_combination -(Real.sqrt 3 / 2) * hCD_diff - ((Lth_R.im - (L_real (-s)).im) / 4) * hs3sq
              rw [hvec, cross2_smul_right]; exact mul_pos hc_pos hcr_neg_uDC
            have hcr_tot : 0 < cross2 nBase_R (X_real (-s) v - L_real (-s)) := by
              have hsp : cross2 nBase_R (X_real (-s) v - L_real (-s)) =
                  cross2 vLT_R (X_real (-s) v - Lth_R) + cross2 nBase_R (Lth_R - L_real (-s)) := by
                unfold nBase_R vLT_R cross2; simp only [Complex.sub_re, Complex.sub_im]; ring
              rw [hsp]
              linarith only [hcr_v, hcr_L]
            exact mul_pos hfac hcr_tot
        rw [← hnb_eq]
        exact hmono ⟨le_refl _, hlt_t.le⟩ ⟨hlt_t.le, le_refl _⟩ hlt_t
      ·
        have hg := stage2_global_props hms hmt
        have hcc := (circleCircleReal_dist (c1 := L_real (-s)) (c2 := N_real (-t)) (flip := true) hg.1.1 hg.1.2.le).1
        have hnorm1 : ‖X_real (-s) (-t) - Lth_R‖ = 1 := by unfold Lth_R; rw [← hms_eq]; exact hcc
        have hpyth : dot2 nBase_R (X_real (-s) (-t) - Lth_R) ^ 2 + cross2 nBase_R (X_real (-s) (-t) - Lth_R) ^ 2 =
            ‖nBase_R‖ ^ 2 * ‖X_real (-s) (-t) - Lth_R‖ ^ 2 := by
          unfold dot2 cross2; rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]; ring
        have hnBase_norm : ‖nBase_R‖ = 1 := Tah_dist_and_perp.1
        have hcr_nz : 0 < cross2 nBase_R (X_real (-s) (-t) - Lth_R) ^ 2 := sq_pos_of_pos hcr_pos
        have hdot_lt1 : dot2 nBase_R (X_real (-s) (-t) - Lth_R) < 1 := by
          rw [hnBase_norm, hnorm1] at hpyth; nlinarith only [hpyth, hcr_nz]
        have hsplit : dot2 nBase_R (X_real (-s) (-t)) - cBase_R = dot2 nBase_R (X_real (-s) (-t) - Lth_R) - 1 := by
          rw [← dot2_nBase_Tah, ← dot2_sub_right]
          have : X_real (-s) (-t) - Tah_R = (X_real (-s) (-t) - Lth_R) - nBase_R := by unfold nBase_R; ring
          rw [this, dot2_sub_right, dot2_self, hnBase_norm, one_pow]
        linarith only [hsplit, hdot_lt1]
    exact ⟨hcr_pos, hnb_lt⟩


private theorem s5_pNTah_vXT_pos : (v2Dot (v2Sub s5_pSegBox (N_iv tTahIv)) vXTIv).1 > 0 := by decide +kernel
private theorem s5_sin_th_neg : (ivCosSin (ivSub (ivNeg (ivDivNat PI_IV 6)) (-thIv.2, thIv.2))).2 = true ∧
    (ivCosSin (ivSub (ivNeg (ivDivNat PI_IV 6)) (-thIv.2, thIv.2))).1.2.2 < 0 := by decide +kernel
private theorem s5_pL_dL_neg :
    let cs := ivCosSin (ivSub (ivNeg (ivDivNat PI_IV 6)) (-thIv.2, thIv.2))
    let dLB : Vec2Iv := (cs.1.2, ivMul cs.1.2 INV_S3_IV)
    (v2Dot (v2Sub s5_pSegBox (L_iv (-thIv.2, thIv.2)).1) dLB).2 < 0 := by decide +kernel
private theorem s5_order_x :
    PIv.1.2 < PhiTahIv.1.1 ∧ PhiTahIv.1.2 < QLIv.1.1 ∧ QLIv.1.2 < QRIv.1.1 ∧
    QRIv.1.2 < TahIv.1.1 ∧ TahIv.1.2 < XrtIv.1.1 ∧ X00Iv.1.2 < QRIv.1.1 ∧
    (v2Cross nBaseIv NSTAR_IV).1 > 0 ∧
    (v2Dot NSTAR_IV X00Iv).1 > CSTAR_IV.2 ∧
    (v2Dot NSTAR_IV PhiTahIv).2 < CSTAR_IV.1 ∧
    nBaseIv.1.2 < 0 ∧ nBaseIv.2.1 > 0 ∧
    LthIv.2.2 < 115 * (ONE / 256) ∧ (v2Sub TahIv LthIv).2.1 > 0 := by decide +kernel

lemma t_of_lam_le_tTah {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) : t_of_lam lam ≤ tTah_R := by
  have hO := one_pos_R
  have hsp := st_of_lam_spec hlam
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl _⟩
  have hsp1 := st_of_lam_spec h11
  have hNt := inVec2_N_real inIv_tTah
  have hle1 : ‖p_lam lam - N_real tTah_R‖ ^ 2 ≤ 1 := by
    have hdiff : ‖p_lam 1 - N_real tTah_R‖ ^ 2 - ‖p_lam lam - N_real tTah_R‖ ^ 2 =
        2 * (1 - lam) * dot2 (p_lam ((lam + 1) / 2) - N_real tTah_R) vXT_R := by
      unfold p_lam dot2; rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring
    have hmid_in : inVec2 (p_lam ((lam + 1) / 2)) s5_pSegBox :=
      inVec2_p_lam ⟨by linarith only [hlam.1], by linarith only [hlam.2]⟩
    have hdot_pos : 0 < dot2 (p_lam ((lam + 1) / 2) - N_real tTah_R) vXT_R :=
      lt_of_lt_of_le (div_pos (by exact_mod_cast s5_pNTah_vXT_pos) hO)
        (inIv_v2Dot (inVec2_sub hmid_in hNt) inVec2_vXT).1
    have h1eq : ‖p_lam 1 - N_real tTah_R‖ ^ 2 = 1 := by rw [tTah_R, hsp1.2.2.2]; norm_num
    nlinarith only [hdiff, hdot_pos, h1eq, hlam.2]
  by_contra hgt; push Not at hgt
  have htTah_mem : tTah_R ∈ Icc (-tau_R) tau_R := hsp1.2.1
  have hanti := norm_p_lam_N_strictAnti hlam htTah_mem hsp.2.1 hgt
  have heq : ‖p_lam lam - N_real (t_of_lam lam)‖ ^ 2 = 1 := by rw [hsp.2.2.2]; norm_num
  linarith only [hanti, hle1, heq]

lemma continuousOn_s_of_lam_01 : ContinuousOn s_of_lam (Icc (0 : ℝ) 1) := by
  have hO := one_pos_R
  set cs := ivCosSin (ivSub (ivNeg (ivDivNat PI_IV 6)) (-thIv.2, thIv.2))
  set dLB : Vec2Iv := (cs.1.2, ivMul cs.1.2 INV_S3_IV)
  set denIv := v2Dot (v2Sub s5_pSegBox (L_iv (-thIv.2, thIv.2)).1) dLB
  set numIv := v2Dot (v2Sub s5_pSegBox (L_iv (-thIv.2, thIv.2)).1) vXTIv
  set qIv := ivDiv numIv denIv
  set M : ℝ := max (|(qIv.1 : ℝ) / (ONE : ℝ)|) (|(qIv.2 : ℝ) / (ONE : ℝ)|)
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  rw [Metric.continuousOn_iff]
  intro u hu ε hε
  refine ⟨ε / (M + 1), div_pos hε (by linarith only [hM_nn]), fun v hv hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  by_cases huv : u = v
  · subst huv; simpa using hε
  have hsu := st_of_lam_spec hu; have hsv := st_of_lam_spec hv
  have hlip : |s_of_lam v - s_of_lam u| ≤ M * |v - u| := by
    by_cases hseq : s_of_lam u = s_of_lam v
    · rw [hseq, sub_self, abs_zero]; exact mul_nonneg hM_nn (abs_nonneg _)
    have hlt : min (s_of_lam u) (s_of_lam v) < max (s_of_lam u) (s_of_lam v) := by
      rcases lt_or_gt_of_ne hseq with h | h
      · rw [min_eq_left h.le, max_eq_right h.le]; exact h
      · rw [min_eq_right h.le, max_eq_left h.le]; exact h
    have hderiv : ∀ w : ℝ, HasDerivAt (fun x => ‖p_lam v - L_real x‖ ^ 2) (-2 * dot2 (p_lam v - L_real w) (dL_real w)) w := by
      intro w; have hL := hasDerivAt_L_real w
      have hsum := (HasDerivAt.pow ((hasDerivAt_const w (p_lam v).re).sub hL.1) 2).add
                   (HasDerivAt.pow ((hasDerivAt_const w (p_lam v).im).sub hL.2) 2)
      convert hsum using 1
      · funext x; rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
        simp only [Pi.add_apply, Pi.pow_apply, Pi.sub_apply]; ring
      · unfold dot2 dL_real; simp only [Complex.sub_re, Complex.sub_im]; norm_num; ring
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun x => ‖p_lam v - L_real x‖ ^ 2)
      (fun w => -2 * dot2 (p_lam v - L_real w) (dL_real w)) hlt
      (fun w _ => (hderiv w).continuousAt.continuousWithinAt) (fun w _ => hderiv w)
    have hξI : ξ ∈ Icc (-th_R) th_R := ⟨le_trans (le_min hsu.1.1 hsv.1.1) hξ.1.le, le_trans hξ.2.le (max_le hsu.1.2 hsv.1.2)⟩
    have hξ_in : inIv ξ (-thIv.2, thIv.2) :=
      ⟨by linarith only [hξI.1, inIv_th.2, (show ((-thIv.2 : Int) : ℝ) / (ONE : ℝ) = -((thIv.2 : ℝ) / (ONE : ℝ)) by push_cast; ring)],
       le_trans hξI.2 inIv_th.2⟩
    have hsu_in : inIv (s_of_lam u) (-thIv.2, thIv.2) :=
      ⟨by linarith only [hsu.1.1, inIv_th.2, (show ((-thIv.2 : Int) : ℝ) / (ONE : ℝ) = -((thIv.2 : ℝ) / (ONE : ℝ)) by push_cast; ring)],
       le_trans hsu.1.2 inIv_th.2⟩
    have hphi := inIv_sub (inIv_neg (inIv_divNat pi_in_PI_IV (by decide : 0 < 6))) hξ_in
    have hsin := (inIv_cosSin hphi s5_sin_th_neg.1).2
    have hdL : inVec2 (dL_real ξ) dLB :=
      ⟨hsin, by unfold dL_real; dsimp only; rw [div_eq_mul_one_div]; exact inIv_mul hsin inv_sqrt3_in_INV_S3_IV⟩
    have hden_in : inIv (dot2 (p_lam v - L_real ξ) (dL_real ξ)) denIv :=
      inIv_v2Dot (inVec2_sub (inVec2_p_lam hv) (inVec2_L_real hξ_in s5_L_all_ok)) hdL
    have hden_neg : dot2 (p_lam v - L_real ξ) (dL_real ξ) < 0 :=
      lt_of_le_of_lt hden_in.2 (div_neg_of_neg_of_pos (by exact_mod_cast s5_pL_dL_neg) hO)
    have hmid_in : inVec2 (p_lam ((u + v) / 2)) s5_pSegBox := inVec2_p_lam ⟨by linarith only [hu.1, hv.1], by linarith only [hu.2, hv.2]⟩
    have hnum_in : inIv (dot2 (p_lam ((u + v) / 2) - L_real (s_of_lam u)) vXT_R) numIv :=
      inIv_v2Dot (inVec2_sub hmid_in (inVec2_L_real hsu_in s5_L_all_ok)) inVec2_vXT
    have hq_in : inIv (dot2 (p_lam ((u + v) / 2) - L_real (s_of_lam u)) vXT_R / dot2 (p_lam v - L_real ξ) (dL_real ξ)) qIv :=
      inIv_div hnum_in hden_in (Or.inr s5_pL_dL_neg)
    have hquad : ‖p_lam v - L_real (s_of_lam u)‖ ^ 2 - ‖p_lam u - L_real (s_of_lam u)‖ ^ 2 =
        2 * (v - u) * dot2 (p_lam ((u + v) / 2) - L_real (s_of_lam u)) vXT_R := by
      unfold p_lam dot2; rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring
    have hdiff_s : ‖p_lam v - L_real (s_of_lam v)‖ ^ 2 - ‖p_lam v - L_real (s_of_lam u)‖ ^ 2 =
        (-2 * dot2 (p_lam v - L_real ξ) (dL_real ξ)) * (s_of_lam v - s_of_lam u) := by
      rcases lt_or_gt_of_ne hseq with h | h
      · simp only [min_eq_left h.le, max_eq_right h.le] at hξeq
        exact ((eq_div_iff (by linarith only [h])).mp hξeq).symm
      · simp only [min_eq_right h.le, max_eq_left h.le] at hξeq
        have := (eq_div_iff (by linarith only [h])).mp hξeq; linarith only [this]
    have hFu : ‖p_lam u - L_real (s_of_lam u)‖ ^ 2 = 1 := by rw [hsu.2.2.1]; norm_num
    have hFv : ‖p_lam v - L_real (s_of_lam v)‖ ^ 2 = 1 := by rw [hsv.2.2.1]; norm_num
    have hdq : (s_of_lam v - s_of_lam u) / (v - u) =
        dot2 (p_lam ((u + v) / 2) - L_real (s_of_lam u)) vXT_R / dot2 (p_lam v - L_real ξ) (dL_real ξ) := by
      rw [div_eq_div_iff (sub_ne_zero.mpr (Ne.symm huv)) hden_neg.ne]
      have hsum0 : (‖p_lam v - L_real (s_of_lam v)‖ ^ 2 - ‖p_lam v - L_real (s_of_lam u)‖ ^ 2) +
          (‖p_lam v - L_real (s_of_lam u)‖ ^ 2 - ‖p_lam u - L_real (s_of_lam u)‖ ^ 2) = 0 := by
        rw [hFv, hFu]; ring
      rw [hdiff_s, hquad] at hsum0; linarith only [hsum0]
    rw [← hdq] at hq_in
    have habs : |(s_of_lam v - s_of_lam u) / (v - u)| ≤ M := by
      rw [abs_le]
      exact ⟨by linarith only [hq_in.1, neg_abs_le ((qIv.1 : ℝ) / (ONE : ℝ)), le_max_left (|(qIv.1 : ℝ) / (ONE : ℝ)|) (|(qIv.2 : ℝ) / (ONE : ℝ)|)],
             by linarith only [hq_in.2, le_abs_self ((qIv.2 : ℝ) / (ONE : ℝ)), le_max_right (|(qIv.1 : ℝ) / (ONE : ℝ)|) (|(qIv.2 : ℝ) / (ONE : ℝ)|)]⟩
    rw [abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm huv)))] at habs
    exact habs
  have hdist' : |v - u| < ε / (M + 1) := by simpa [abs_sub_comm] using hdist
  have h2 : M * |v - u| < (M + 1) * (ε / (M + 1)) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdist'.le hM_nn) (mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith only [hM_nn])))
  have h3 : (M + 1) * (ε / (M + 1)) = ε := mul_div_cancel₀ ε (by linarith only [hM_nn])
  linarith only [hlip, h2, h3]

lemma exists_lam_of_s {sp : ℝ} (hsp : sp ∈ Icc (0 : ℝ) th_R) :
    ∃ lam ∈ Icc (0 : ℝ) 1, s_of_lam lam = sp := by
  exact intermediate_value_Icc zero_le_one continuousOn_s_of_lam_01
    (show sp ∈ Icc (s_of_lam 0) (s_of_lam 1) from ⟨by rw [st_of_lam_zero.1]; exact hsp.1, by rw [s_of_lam_one]; exact hsp.2⟩)

private lemma upper_circle_chord_le {c pa pb z : Plane} {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1)
    (ha_d : ‖pa - c‖ = 1) (hb_d : ‖pb - c‖ = 1) (hz_d : 1 ≤ ‖z - c‖)
    (ha_y : c.im ≤ pa.im) (hb_y : c.im ≤ pb.im) (hz_y : c.im ≤ z.im)
    (hre : z.re = (1 - θ) * pa.re + θ * pb.re) :
    (1 - θ) * pa.im + θ * pb.im ≤ z.im := by
  set p := (1 - θ) • pa + θ • pb
  have hp_norm : ‖p - c‖ ≤ 1 := by
    have hsp : p - c = (1 - θ) • (pa - c) + θ • (pb - c) := by dsimp only [p]; module
    rw [hsp]
    calc ‖(1 - θ) • (pa - c) + θ • (pb - c)‖
        ≤ ‖(1 - θ) • (pa - c)‖ + ‖θ • (pb - c)‖ := norm_add_le _ _
      _ = (1 - θ) * ‖pa - c‖ + θ * ‖pb - c‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith only [hθ.2]), Real.norm_of_nonneg hθ.1]
      _ = 1 := by rw [ha_d, hb_d]; ring
  have hp_re : p.re = z.re := by dsimp only [p]; simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]; linarith only [hre]
  have hp_im : p.im = (1 - θ) * pa.im + θ * pb.im := by dsimp only [p]; simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
  have hp_y : c.im ≤ p.im := by rw [hp_im]; nlinarith only [hθ.1, hθ.2, ha_y, hb_y]
  have hsq : ‖p - c‖ ^ 2 ≤ ‖z - c‖ ^ 2 := by nlinarith only [hp_norm, hz_d, norm_nonneg (p - c), norm_nonneg (z - c)]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.sub_re, Complex.sub_im, hp_re] at hsq
  have hy_sq : (p.im - c.im) ^ 2 ≤ (z.im - c.im) ^ 2 := by linarith only [hsq]
  rw [← hp_im]; nlinarith only [hy_sq, hp_y, hz_y]

private lemma forall_mem_nine {α : Type} {p : α → Prop} {a0 a1 a2 a3 a4 a5 a6 a7 a8 : α}
    (h0 : p a0) (h1 : p a1) (h2 : p a2) (h3 : p a3) (h4 : p a4)
    (h5 : p a5) (h6 : p a6) (h7 : p a7) (h8 : p a8) :
    ∀ x ∈ [a0, a1, a2, a3, a4, a5, a6, a7, a8], p x := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem checkGammaStarChords_sound {O : Set Plane} (hO : IsOrbiform O)
    (hCh : checkGammaStarChords GAMMA_STAR_CHORDS GAMMA_L_PANELS_20 P1_ARC_DEGS P4_ARC_DEGS = true)
    (hdom20 : ∀ ps ∈ GAMMA_L_PANELS_20, panelInDomain ps = true)
    (hsl20 : ∀ ps ∈ GAMMA_L_PANELS_20, (evalGammaLPanel ps).1.1.1 > s5_mStarHi)
    (hSep : ∀ ch ∈ GAMMA_STAR_CHORDS,
      ∃ (u : Plane) (ub : ℝ), 0 < u.im ∧
        supportFn O u ≤ ub ∧
        ∀ qa qb : Plane, inVec2 qa ch.1 → inVec2 qb ch.2.1 →
          ub < min (dot2 u qa) (dot2 u qb) - u.im * ((ch.2.2 : ℝ) / (ONE : ℝ))) :
    ∀ z ∈ O, ¬ inAHstar_pt z := by
  have hO1 := one_pos_R
  have hcontra_chord : ∀ {z : Plane} (_hzO : z ∈ O) {ch : GammaChord} (_hch : ch ∈ GAMMA_STAR_CHORDS)
      {qa qb : Plane} (_hqa : inVec2 qa ch.1) (_hqb : inVec2 qb ch.2.1) {θ : ℝ} (_hθ : θ ∈ Icc (0 : ℝ) 1),
      z.re = (1 - θ) * qa.re + θ * qb.re →
      (1 - θ) * qa.im + θ * qb.im - ((ch.2.2 : ℝ) / (ONE : ℝ)) ≤ z.im → False := by
    intro z hzO ch hch qa qb hqa hqb θ hθ hre him
    obtain ⟨u, ub, hu_im, hsup, hsep_u⟩ := hSep ch hch
    have hlt := hsep_u qa qb hqa hqb
    have hdot_le : dot2 u z ≤ ub := le_trans (hO.dot2_le_supportFn u hzO) hsup
    have hdot_ge : min (dot2 u qa) (dot2 u qb) - u.im * ((ch.2.2 : ℝ) / (ONE : ℝ)) ≤ dot2 u z := by
      have h1 : (1 - θ) * dot2 u qa + θ * dot2 u qb - u.im * ((ch.2.2 : ℝ) / (ONE : ℝ)) ≤ dot2 u z := by
        unfold dot2; rw [hre]; nlinarith only [him, hu_im]
      have h2 : min (dot2 u qa) (dot2 u qb) ≤ (1 - θ) * dot2 u qa + θ * dot2 u qb := by
        nlinarith only [min_le_left (dot2 u qa) (dot2 u qb), min_le_right (dot2 u qa) (dot2 u qb), hθ.1, hθ.2]
      linarith only [h1, h2]
    linarith only [hdot_le, hdot_ge, hlt]
  unfold checkGammaStarChords at hCh; dsimp only at hCh
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hCh
  obtain ⟨⟨⟨⟨hlen38, _⟩, ⟨htile20, hchkP2⟩⟩, hokP3⟩, hokP4⟩ := hCh
  have hP2_all : ∀ (i : Nat) (l : List GammaLPanelSpec),
      checkGammaStarChords.chkP2 GAMMA_STAR_CHORDS i l = true →
      ∀ ps ∈ l, (evalGammaLPanel ps).2 = true ∧
        ∃ ch ∈ GAMMA_STAR_CHORDS,
          let ev := (evalGammaLPanel ps).1
          let vsl := divCeil ((ev.1.2 - ev.1.1) * (ev.2.1.1.2 - ev.2.2.1.1)) / 4 + 2
          ch.1 = ev.2.2 ∧ ch.2.1 = ev.2.1 ∧ vsl ≤ ch.2.2 := by
    intro i l
    induction l generalizing i with
    | nil => intro _ ps hps; cases hps
    | cons ps tl ih =>
      intro hgo q hq
      unfold checkGammaStarChords.chkP2 at hgo
      cases hch_opt : GAMMA_STAR_CHORDS[i]? with
      | none => simp [hch_opt] at hgo
      | some ch =>
        simp only [hch_opt, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hgo
        rcases List.mem_cons.mp hq with rfl | hmem_tl
        · exact ⟨hgo.1.1, ch, List.mem_of_getElem? hch_opt, hgo.1.2.1.1, hgo.1.2.1.2, hgo.1.2.2⟩
        · exact ih (i + 1) hgo.2 q hmem_tl
  have hok20 : ∀ ps ∈ GAMMA_L_PANELS_20, (evalGammaLPanel ps).2 = true :=
    fun ps hps => (hP2_all 8 GAMMA_L_PANELS_20 hchkP2 ps hps).1
  have hqR := qL_right_props htile20 hdom20 hok20 hsl20
  have hc28_29 : (QLIv, QRIv, (0 : Int)) ∈ GAMMA_STAR_CHORDS ∧ (QRIv, TahIv, (0 : Int)) ∈ GAMMA_STAR_CHORDS := by
    cases h28 : GAMMA_STAR_CHORDS[28]? with
    | none => simp [h28] at hokP3
    | some c28 =>
      cases h29 : GAMMA_STAR_CHORDS[29]? with
      | none => simp [h28, h29] at hokP3
      | some c29 =>
        simp only [h28, h29, decide_eq_true_eq, beq_iff_eq] at hokP3
        exact ⟨hokP3.1 ▸ List.mem_of_getElem? h28, hokP3.2 ▸ List.mem_of_getElem? h29⟩
  have hord := s5_order_x
  have hPhi_lt_QL : PhiTah_R.re < QL_R.re := by
    have hR : (PhiTahIv.1.2 : ℝ) / (ONE : ℝ) < (QLIv.1.1 : ℝ) / (ONE : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast hord.2.1
    linarith only [inVec2_PhiTah.1.2, hR, inVec2_QL.1.1]
  have hQL_lt_QR : QL_R.re < QR_R.re := by
    have hR : (QLIv.1.2 : ℝ) / (ONE : ℝ) < (QRIv.1.1 : ℝ) / (ONE : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast hord.2.2.1
    linarith only [inVec2_QL.1.2, hR, inVec2_QR.1.1]
  have hQR_lt_Tah : QR_R.re < Tah_R.re := by
    have hR : (QRIv.1.2 : ℝ) / (ONE : ℝ) < (TahIv.1.1 : ℝ) / (ONE : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast hord.2.2.2.1
    linarith only [inVec2_QR.1.2, hR, inVec2_Tah.1.1]
  have hTah_lt_Xrt : Tah_R.re < Xrt_R.re := by
    have hR : (TahIv.1.2 : ℝ) / (ONE : ℝ) < (XrtIv.1.1 : ℝ) / (ONE : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast hord.2.2.2.2.1
    linarith only [inVec2_Tah.1.2, hR, inVec2_Xrt.1.1]
  have hX00_lt_QR : X00_R.re < QR_R.re := by
    have hR : (X00Iv.1.2 : ℝ) / (ONE : ℝ) < (QRIv.1.1 : ℝ) / (ONE : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast hord.2.2.2.2.2.1
    linarith only [inVec2_X00.1.2, hR, inVec2_QR.1.1]
  have hcr_BS_pos : 0 < cross2 nBase_R nStar_R :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast hord.2.2.2.2.2.2.1) hO1) (inIv_v2Cross inVec2_nBase inVec2_nStar).1
  have hX00_nStar : cStar_R < dot2 nStar_R X00_R := by
    have hR : (CSTAR_IV.2 : ℝ) / (ONE : ℝ) < ((v2Dot NSTAR_IV X00Iv).1 : ℝ) / (ONE : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast hord.2.2.2.2.2.2.2.1
    linarith only [inIv_cStar.2, hR, (inIv_v2Dot inVec2_nStar inVec2_X00).1]
  have hPhi_nStar : dot2 nStar_R PhiTah_R < cStar_R := by
    have hR : ((v2Dot NSTAR_IV PhiTahIv).2 : ℝ) / (ONE : ℝ) < (CSTAR_IV.1 : ℝ) / (ONE : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast hord.2.2.2.2.2.2.2.2.1
    linarith only [inIv_cStar.1, hR, (inIv_v2Dot inVec2_nStar inVec2_PhiTah).2]
  have hnB_x_neg : nBase_R.re < 0 :=
    lt_of_le_of_lt inVec2_nBase.1.2 (div_neg_of_neg_of_pos (by exact_mod_cast hord.2.2.2.2.2.2.2.2.2.1) hO1)
  have hnB_y_pos : 0 < nBase_R.im :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast hord.2.2.2.2.2.2.2.2.2.2.1) hO1) inVec2_nBase.2.1
  have hnS_y_pos : 0 < nStar_R.im := by unfold nStar_R; norm_num
  intro z hzO ⟨s, hs, t, ht, hz_eq, hAH⟩; subst hz_eq
  have hz_le_Xrt : (X_real s t).re ≤ Xrt_R.re :=
    le_trans (X_real_re_mono_s ht hs ⟨by linarith only [th_R_pos], le_refl _⟩ hs.2)
      ((X_real_re_strictMono_t ⟨by linarith only [th_R_pos], le_refl _⟩).monotoneOn ht ⟨by linarith only [tau_R_pos], le_refl _⟩ ht.2)
  have hPhi_le_z : PhiTah_R.re ≤ (X_real s t).re := by
    by_contra hlt; push Not at hlt
    have hPhi_eq : PhiTah_R = X_real (-th_R) (-tTah_R) := by unfold PhiTah_R q_L tTah_R; rw [s_of_lam_one]
    have htTah_mem : tTah_R ∈ Icc (-tau_R) tau_R := (st_of_lam_spec ⟨zero_le_one, le_refl _⟩).2.1
    have hmtTah_mem : -tTah_R ∈ Icc (-tau_R) tau_R := ⟨by linarith only [htTah_mem.2], by linarith only [htTah_mem.1]⟩
    have ht_lt : t < -tTah_R := by
      by_contra hge; push Not at hge
      have h1 := X_real_re_mono_s hmtTah_mem ⟨le_refl _, by linarith only [th_R_pos]⟩ hs hs.1
      have h2 := (X_real_re_strictMono_t hs).monotoneOn hmtTah_mem ht hge
      rw [hPhi_eq] at hlt; linarith only [h1, h2, hlt]
    have hns_lt : dot2 nStar_R (X_real s t) < cStar_R := by
      have h1 := dot2_nStar_X_anti_s ht ⟨le_refl _, by linarith only [th_R_pos]⟩ hs hs.1
      have htTah_nn : 0 ≤ tTah_R := t_of_lam_nonneg ⟨zero_le_one, le_refl _⟩
      have h2 := dot2_nStar_X_strictMono_t_neg ⟨le_refl _, by linarith only [th_R_pos]⟩
        ⟨ht.1, by linarith only [ht_lt, htTah_nn]⟩ ⟨hmtTah_mem.1, by linarith only [htTah_nn]⟩ ht_lt
      dsimp only at h2; rw [← hPhi_eq] at h2; linarith only [h1, h2, hPhi_nStar]
    have hnAH : ¬ inAH_st s t := by
      rcases lt_or_ge s 0 with hs_neg | hs_nn
      · obtain ⟨lam, hlam, hseq⟩ := exists_lam_of_s (sp := -s) ⟨by linarith only [hs_neg], by linarith only [hs.1]⟩
        rw [inAH_st_neg_iff_of_lam hs hs_neg ht hlam hseq]
        have := t_of_lam_le_tTah hlam; linarith only [ht_lt, this]
      · intro hst
        have h0 := inAH_st_upward_closed hs ⟨by linarith only [th_R_pos], th_R_pos.le⟩ ht ht hs_nn (le_refl t) hst
        unfold inAH_st at h0; simp only [lt_irrefl, ↓reduceIte] at h0
        have htTah_pos : 0 < tTah_R := by
          have hp : (0 : Int) < tTahIv.1 := by decide +kernel
          linarith only [inIv_tTah.1, div_pos (by exact_mod_cast hp : (0 : ℝ) < (tTahIv.1 : ℝ)) hO1]
        linarith only [h0, ht_lt, htTah_pos]
    exact hAH.elim hnAH (fun h => by linarith only [h, hns_lt])
  by_cases hc_P2 : (X_real s t).re ≤ QL_R.re
  ·
    obtain ⟨lam, hlam, hq_re⟩ := intermediate_value_Icc' (by linarith only [lamQL_R_spec.1.2]) hqR.1
      ⟨by simpa [PhiTah_R] using hPhi_le_z, by simpa [QL_R] using hc_P2⟩
    have hlam01 : lam ∈ Icc (0 : ℝ) 1 := ⟨by linarith only [hlam.1, lamQL_R_spec.1.1], hlam.2⟩
    have hsp := st_of_lam_spec hlam01
    have hq_not_AH : ¬ inAHstar_st (-s_of_lam lam) (-t_of_lam lam) := by
      rintro (h1 | h2)
      · have hs_pos : 0 < s_of_lam lam := by
          by_contra hle; push Not at hle
          have hs_le0 : s_of_lam lam ≤ 0 := hle
          have hmt : -t_of_lam lam ∈ Icc (-tau_R) tau_R := ⟨by linarith only [hsp.2.1.2], by linarith only [hsp.2.1.1]⟩
          have hms : -s_of_lam lam ∈ Icc (-th_R) th_R := ⟨by linarith only [hsp.1.2], by linarith only [hsp.1.1]⟩
          have hnb : dot2 nBase_R (X_real (s_of_lam lam) (t_of_lam lam)) = cBase_R := by
            rw [← p_lam_eq_X hlam01]
            have hrew : p_lam lam = Tah_R + (1 - lam) • (X00_R - Tah_R) := by unfold p_lam vXT_R; module
            rw [hrew, dot2_add_right, dot2_smul_right, dot2_nBase_Tah]
            have hperp : dot2 nBase_R (X00_R - Tah_R) = 0 := Tah_dist_and_perp.2
            rw [hperp]; ring
          have ht_le0 : t_of_lam lam ≤ 0 := by
            by_contra hgt; push Not at hgt
            have h0_in : inAH_right (X_real 0 (t_of_lam lam)) := (inAH_right_at_zero_iff hsp.2.1).mpr hgt
            have hup := inAH_right_upward_closed ⟨by linarith only [th_R_pos], th_R_pos.le⟩ hsp.1 hsp.2.1 hsp.2.1 hs_le0 (le_refl _) h0_in
            rcases hup with hcr | hgt_b
            ·
              have hsplit : p_lam lam - Lth_R = (1 - lam) • (X00_R - Tah_R) + (Tah_R - Lth_R) := by unfold p_lam vXT_R; module
              have hcr_X00 : 0 < cross2 vLT_R (X00_R - Tah_R) := by
                have hp : (v2Cross vLTIv (v2Sub X00Iv TahIv)).1 > 0 := by decide +kernel
                exact lt_of_lt_of_le (div_pos (by exact_mod_cast hp) hO1) (inIv_v2Cross inVec2_vLT (inVec2_sub inVec2_X00 inVec2_Tah)).1
              have hcr_nn : 0 ≤ cross2 vLT_R (p_lam lam - Lth_R) := by
                rw [hsplit]
                have hlin : cross2 vLT_R ((1 - lam) • (X00_R - Tah_R) + (Tah_R - Lth_R)) =
                    (1 - lam) * cross2 vLT_R (X00_R - Tah_R) + cross2 vLT_R vLT_R := by
                  unfold cross2 vLT_R; simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring
                rw [hlin, cross2_self, add_zero]; exact mul_nonneg (by linarith only [hlam01.2]) hcr_X00.le
              rw [← p_lam_eq_X hlam01] at hcr; linarith only [hcr, hcr_nn]
            · linarith only [hgt_b, hnb]
          have hp_le : (p_lam lam).re ≤ X00_R.re := by
            rw [p_lam_eq_X hlam01]
            exact le_trans (X_real_re_mono_s hsp.2.1 hsp.1 ⟨by linarith only [th_R_pos], th_R_pos.le⟩ hs_le0)
              ((X_real_re_strictMono_t ⟨by linarith only [th_R_pos], th_R_pos.le⟩).monotoneOn hsp.2.1 ⟨by linarith only [tau_R_pos], tau_R_pos.le⟩ ht_le0)
          have hvxt_re : 0 < vXT_R.re := by
            have hp : vXTIv.1.1 > 0 := by decide +kernel
            exact lt_of_lt_of_le (div_pos (by exact_mod_cast hp) hO1) inVec2_vXT.1.1
          have hlam_pos : 0 < lam := by linarith only [hlam.1, lamQL_R_spec.1.1]
          unfold p_lam at hp_le; simp only [Complex.add_re, Complex.smul_re, smul_eq_mul] at hp_le
          nlinarith only [hp_le, hvxt_re, hlam_pos]
        have hiff := inAH_st_neg_iff_of_lam (s := -s_of_lam lam) (t := -t_of_lam lam) (lam := lam)
          ⟨by linarith only [hsp.1.2], by linarith only [hsp.1.1]⟩ (by linarith only [hs_pos])
          ⟨by linarith only [hsp.2.1.2], by linarith only [hsp.2.1.1]⟩ hlam01 (by ring)
        have := hiff.mp h1; linarith only [this]
      · have hq_le := hqR.2 lam hlam; unfold q_L at hq_le; linarith only [h2, hq_le]
    have hq_im_lt : (q_L lam).im < (X_real s t).im := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hlt
      · have hzeq : X_real s t = q_L lam := Complex.ext hq_re.symm heq
        have hms : -s_of_lam lam ∈ Icc (-th_R) th_R := ⟨by linarith only [hsp.1.2], by linarith only [hsp.1.1]⟩
        have hmt : -t_of_lam lam ∈ Icc (-tau_R) tau_R := ⟨by linarith only [hsp.2.1.2], by linarith only [hsp.2.1.1]⟩
        have hst_eq : s = -s_of_lam lam ∧ t = -t_of_lam lam := by
          have hg1 := stage2_global_props hs ht
          have hg2 := stage2_global_props hms hmt
          have hcc1 := circleCircleReal_dist (c1 := L_real s) (c2 := N_real t) (flip := true) hg1.1.1 hg1.1.2.le
          have hcc2 := circleCircleReal_dist (c1 := L_real (-s_of_lam lam)) (c2 := N_real (-t_of_lam lam)) (flip := true) hg2.1.1 hg2.1.2.le
          have hL_eq : ‖X_real s t - L_real (-s_of_lam lam)‖ ^ 2 = 1 := by rw [hzeq]; unfold q_L X_real; rw [hcc2.1]; norm_num
          have hN_eq : ‖X_real s t - N_real (-t_of_lam lam)‖ ^ 2 = 1 := by rw [hzeq]; unfold q_L X_real; rw [hcc2.2]; norm_num
          have hs_e : s = -s_of_lam lam := by
            have h1eq : ‖X_real s t - L_real s‖ ^ 2 = 1 := by unfold X_real; rw [hcc1.1]; norm_num
            rcases lt_trichotomy s (-s_of_lam lam) with h | h | h
            · have hgt := norm_X_sub_L_gt_one_of_lt hs ht hms h; linarith only [hgt, hL_eq]
            · exact h
            · have hgt := norm_X_sub_L_gt_one_of_lt hms hmt hs h
              have hqeq : X_real (-s_of_lam lam) (-t_of_lam lam) = X_real s t := hzeq.symm
              rw [hqeq] at hgt; linarith only [hgt, h1eq]
          have ht_e : t = -t_of_lam lam := by
            have hN_a : StrictAntiOn (fun w => ‖X_real s t - N_real w‖ ^ 2) (Icc (-tau_R) tau_R) := by
              refine strictAntiOn_of_hasDerivAt_neg (f' := fun w => -2 * dot2 (X_real s t - N_real w) uME_R) ?_ ?_
              · intro w _
                have hN_re : HasDerivAt (fun x => (N_real x).re) uME_R.re w := by
                  convert (hasDerivAt_const w Mmid_R.re).add ((hasDerivAt_id w).mul_const uME_R.re) using 1
                  · funext x; unfold N_real; simp [Complex.add_re]
                  · ring
                have hN_im : HasDerivAt (fun x => (N_real x).im) uME_R.im w := by
                  convert (hasDerivAt_const w Mmid_R.im).add ((hasDerivAt_id w).mul_const uME_R.im) using 1
                  · funext x; unfold N_real; simp [Complex.add_im]
                  · ring
                have hsum := (HasDerivAt.pow ((hasDerivAt_const w (X_real s t).re).sub hN_re) 2).add
                             (HasDerivAt.pow ((hasDerivAt_const w (X_real s t).im).sub hN_im) 2)
                convert hsum using 1
                · funext x; rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
                  simp only [Pi.add_apply, Pi.pow_apply, Pi.sub_apply]; ring
                · unfold dot2; simp only [Complex.sub_re, Complex.sub_im]; norm_num; ring
              · intro w hw; linarith only [hg1.2.2.2.1 w (Ioo_subset_Icc_self hw)]
            have h1eq : ‖X_real s t - N_real t‖ ^ 2 = 1 := by unfold X_real; rw [hcc1.2]; norm_num
            rcases lt_trichotomy t (-t_of_lam lam) with h | h | h
            · exact False.elim (ne_of_gt (hN_a ht hmt h) (by dsimp only; rw [h1eq, hN_eq]))
            · exact h
            · exact False.elim (ne_of_lt (hN_a hmt ht h) (by dsimp only; rw [h1eq, hN_eq]))
          exact ⟨hs_e, ht_e⟩
        exact hq_not_AH (hst_eq.1 ▸ hst_eq.2 ▸ hAH)
      · have hvm := vertical_st_mono hs ht ⟨by linarith only [hsp.1.2], by linarith only [hsp.1.1]⟩
          ⟨by linarith only [hsp.2.1.2], by linarith only [hsp.2.1.1]⟩ hq_re.symm hlt
        exact hq_not_AH (inAHstar_st_upward_closed hs ⟨by linarith only [hsp.1.2], by linarith only [hsp.1.1]⟩
          ht ⟨by linarith only [hsp.2.1.2], by linarith only [hsp.2.1.1]⟩ hvm.1.le hvm.2.le hAH)
    by_cases hlam_lo : lam < (lamQLIv.1 : ℝ) / (ONE : ℝ)
    · have hlam_in5 : lam ∈ Icc (216582 / 1000000 : ℝ) (216591 / 1000000) := by
        have h12 : lamQLIv.1 ≤ lamQLIv.2 := by decide +kernel
        have h12R : (lamQLIv.1 : ℝ) / (ONE : ℝ) ≤ (lamQLIv.2 : ℝ) / (ONE : ℝ) := by
          rw [div_le_div_iff_of_pos_right hO1]; exact_mod_cast h12
        have hin := inIv_rat 216591 (by decide : 0 < 1000000)
        have hR : (lamQLIv.2 : ℝ) / (ONE : ℝ) < ((ivRat 216591 1000000).1 : ℝ) / (ONE : ℝ) := by
          rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast s5_pan5_in_QLIv.2.2.2.2.2
        have hnormB : ((216591 : Int) : ℝ) / ((1000000 : Nat) : ℝ) = (216591 / 1000000 : ℝ) := by norm_num
        rw [hnormB] at hin
        exact ⟨le_trans lamQL_R_spec.1.1 hlam.1, by linarith only [hlam_lo, h12R, hR, hin.1]⟩
      exact hcontra_chord hzO hc28_29.1 (inVec2_qL_pan5 hlam_in5) inVec2_QR ⟨le_refl _, zero_le_one⟩
        (by simp [hq_re]) (by simp; linarith only [hq_im_lt])
    · push Not at hlam_lo
      obtain ⟨ps, hps, hlam_ps⟩ := checkGammaLPanelsTiling_cover htile20 hdom20 hlam_lo hlam.2
      obtain ⟨hps_ok, ch, hch_mem, hch1, hch2, hvsl_le⟩ := hP2_all 8 GAMMA_L_PANELS_20 hchkP2 ps hps
      obtain ⟨hqa, hqb, θ, hθ, hre_θ, him_θ⟩ := evalGammaLPanel_chord_slack (hdom20 ps hps) hps_ok hlam_ps
      have hvslR : ((divCeil (((evalGammaLPanel ps).1.1.2 - (evalGammaLPanel ps).1.1.1) *
          ((evalGammaLPanel ps).1.2.1.1.2 - (evalGammaLPanel ps).1.2.2.1.1)) / 4 + 2 : Int) : ℝ) / (ONE : ℝ) ≤
          (ch.2.2 : ℝ) / (ONE : ℝ) := by
        rw [div_le_div_iff_of_pos_right hO1]; exact_mod_cast hvsl_le
      exact hcontra_chord hzO hch_mem (hch1 ▸ hqb) (hch2 ▸ hqa) hθ
        (by linarith only [hq_re, hre_θ]) (by linarith only [hq_im_lt, him_θ, hvslR])
  · push Not at hc_P2
    by_cases hc_P3a : (X_real s t).re ≤ QR_R.re
    ·
      have hns_ge : cStar_R ≤ dot2 nStar_R (X_real s t) := by
        by_contra hlt; push Not at hlt
        have hst : inAH_st s t := hAH.resolve_right (by linarith only [hlt])
        rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
        · obtain ⟨lam, hlam, hseq⟩ := exists_lam_of_s (sp := -s) ⟨by linarith only [hs_neg], by linarith only [hs.1]⟩
          have ht_gt := (inAH_st_neg_iff_of_lam hs hs_neg ht hlam hseq).mp hst
          by_cases hlam_ql : lam ≤ lamQL_R
          · have h1 := dot2_nStar_qL_ge_left hlam.1 hlam_ql
            have hq_eq : q_L lam = X_real s (-t_of_lam lam) := by unfold q_L; rw [hseq, neg_neg]
            rw [hq_eq] at h1
            have h2 := dot2_nStar_X_gt_cStar_of_t_gt ⟨hs.1, hs_neg.le⟩
              ⟨by linarith only [(st_of_lam_spec hlam).2.1.2], by linarith only [t_of_lam_nonneg hlam]⟩ ht ht_gt h1
            linarith only [h2, hlt]
          · push Not at hlam_ql
            by_cases hs_ql : s ≤ -sQL_R
            · have hspQL := st_of_lam_spec ⟨by linarith only [lamQL_R_spec.1.1], by linarith only [lamQL_R_spec.1.2]⟩
              have hmsQL : -sQL_R ∈ Icc (-th_R) th_R := by unfold sQL_R; exact ⟨by linarith only [hspQL.1.2], by linarith only [hspQL.1.1]⟩
              have hmtQL : -tQL_R ∈ Icc (-tau_R) tau_R := by unfold tQL_R; exact ⟨by linarith only [hspQL.2.1.2], by linarith only [hspQL.2.1.1]⟩
              have h1 := dot2_nStar_X_anti_s ht hs hmsQL hs_ql
              have ht_lt_ql : t < -tQL_R := by
                by_contra hge; push Not at hge
                have hQL_eq : dot2 nStar_R (X_real (-sQL_R) (-tQL_R)) = cStar_R := lamQL_R_spec.2
                have hlamQL01 : lamQL_R ∈ Icc (0 : ℝ) 1 := ⟨by linarith only [lamQL_R_spec.1.1], by linarith only [lamQL_R_spec.1.2]⟩
                have h2 := dot2_nStar_X_ge_cStar_of_t_ge ⟨hmsQL.1, by unfold sQL_R; linarith only [s_of_lam_nonneg hlamQL01]⟩
                  ⟨hmtQL.1, by unfold tQL_R; linarith only [t_of_lam_nonneg hlamQL01]⟩ ht hge hQL_eq.ge
                linarith only [h1, h2, hlt]
              have hre1 := X_real_re_mono_s ht hs hmsQL hs_ql
              have hre2 := X_real_re_strictMono_t hmsQL ht hmtQL ht_lt_ql
              have hQL_re : (X_real (-sQL_R) (-tQL_R)).re = QL_R.re := rfl
              linarith only [hre1, hre2, hQL_re, hc_P2]
            · push Not at hs_ql
              have h0_le : (0 : ℝ) ≤ lamQL_R := by linarith only [lamQL_R_spec.1.1]
              have hmem_s : -s ∈ Icc (s_of_lam 0) (s_of_lam lamQL_R) :=
                ⟨by rw [st_of_lam_zero.1]; linarith only [hs_neg], by unfold sQL_R at hs_ql; linarith only [hs_ql]⟩
              obtain ⟨lam', hlam', hseq'⟩ := intermediate_value_Icc h0_le
                (continuousOn_s_of_lam_01.mono (Icc_subset_Icc (le_refl 0) (by linarith only [lamQL_R_spec.1.2]))) hmem_s
              have hlam'01 : lam' ∈ Icc (0 : ℝ) 1 := ⟨hlam'.1, le_trans hlam'.2 (by linarith only [lamQL_R_spec.1.2])⟩
              have ht_gt' := (inAH_st_neg_iff_of_lam hs hs_neg ht hlam'01 hseq').mp hst
              have h1 := dot2_nStar_qL_ge_left hlam'.1 hlam'.2
              have hq_eq : q_L lam' = X_real s (-t_of_lam lam') := by unfold q_L; rw [hseq', neg_neg]
              rw [hq_eq] at h1
              have h2 := dot2_nStar_X_gt_cStar_of_t_gt ⟨hs.1, hs_neg.le⟩
                ⟨by linarith only [(st_of_lam_spec hlam'01).2.1.2], by linarith only [t_of_lam_nonneg hlam'01]⟩ ht ht_gt' h1
              linarith only [h2, hlt]
        · unfold inAH_st at hst; simp only [lt_irrefl, ↓reduceIte] at hst
          have h1 := dot2_nStar_X_zero_gt_cStar ⟨hst.le, ht.2⟩
          linarith only [h1, hlt]
        · unfold inAH_st at hst; simp only [hs_pos, ↓reduceIte] at hst
          have hnb_lt : dot2 nBase_R (X_real s t) < cBase_R := by
            have hid : nStar_R.im * (dot2 nBase_R (X_real s t) - cBase_R) =
                nBase_R.im * (dot2 nStar_R (X_real s t) - cStar_R) +
                cross2 nBase_R nStar_R * ((X_real s t).re - QR_R.re) := by
              rw [← dot2_nBase_QR, ← dot2_nStar_QR]; unfold dot2 cross2; ring
            nlinarith only [hid, hnS_y_pos, hnB_y_pos, hlt, hcr_BS_pos, hc_P3a]
          rcases hst with hcr | hnb
          ·
            have hid : (nBase_R.re ^ 2 + nBase_R.im ^ 2) * ((X_real s t).re - Tah_R.re) =
                nBase_R.re * (dot2 nBase_R (X_real s t) - cBase_R) -
                nBase_R.im * cross2 vLT_R (X_real s t - Lth_R) := by
              rw [← dot2_nBase_Tah]; unfold vLT_R nBase_R dot2 cross2
              simp only [Complex.sub_re, Complex.sub_im]; ring
            nlinarith only [hid, hnB_x_neg, hnB_y_pos, hnb_lt, hcr, hQR_lt_Tah, hc_P3a]
          · linarith only [hnb, hnb_lt]
      set θ : ℝ := ((X_real s t).re - QL_R.re) / (QR_R.re - QL_R.re)
      have hθ : θ ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith only [hc_P2]) (by linarith only [hQL_lt_QR]),
         (div_le_one (by linarith only [hQL_lt_QR])).mpr (by linarith only [hc_P3a])⟩
      have hre : (X_real s t).re = (1 - θ) * QL_R.re + θ * QR_R.re := by
        dsimp only [θ]; field_simp [(by linarith only [hQL_lt_QR] : QR_R.re - QL_R.re ≠ 0)]; ring
      have him : (1 - θ) * QL_R.im + θ * QR_R.im ≤ (X_real s t).im := by
        have hline : dot2 nStar_R ((1 - θ) • QL_R + θ • QR_R) = cStar_R := by
          rw [dot2_add_right, dot2_smul_right, dot2_smul_right, lamQL_R_spec.2, dot2_nStar_QR]; ring
        unfold dot2 at hline hns_ge; simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] at hline
        rw [hre] at hns_ge; nlinarith only [hline, hns_ge, hnS_y_pos]
      exact hcontra_chord hzO hc28_29.1 inVec2_QL inVec2_QR hθ hre (by simp; exact him)
    · push Not at hc_P3a
      by_cases hc_P3b : (X_real s t).re ≤ Tah_R.re
      ·
        have hnb_ge : cBase_R ≤ dot2 nBase_R (X_real s t) := by
          by_contra hlt; push Not at hlt
          have hns_lt : dot2 nStar_R (X_real s t) < cStar_R := by
            have hid : nBase_R.im * (dot2 nStar_R (X_real s t) - cStar_R) =
                nStar_R.im * (dot2 nBase_R (X_real s t) - cBase_R) -
                cross2 nBase_R nStar_R * ((X_real s t).re - QR_R.re) := by
              rw [← dot2_nBase_QR, ← dot2_nStar_QR]; unfold dot2 cross2; ring
            nlinarith only [hid, hnS_y_pos, hnB_y_pos, hlt, hcr_BS_pos, hc_P3a]
          have hst : inAH_st s t := hAH.resolve_right (by linarith only [hns_lt])
          rcases le_or_gt s 0 with hs_le0 | hs_pos
          · have h1 := dot2_nStar_X_anti_s ht hs ⟨by linarith only [th_R_pos], th_R_pos.le⟩ hs_le0
            have ht_neg : t < 0 := by
              by_contra hge; push Not at hge
              have h2 := dot2_nStar_X_zero_gt_cStar ⟨hge, ht.2⟩
              linarith only [h1, h2, hns_lt]
            have hre1 := X_real_re_mono_s ht hs ⟨by linarith only [th_R_pos], th_R_pos.le⟩ hs_le0
            have hre2 := X_real_re_strictMono_t ⟨by linarith only [th_R_pos], th_R_pos.le⟩ ht ⟨by linarith only [tau_R_pos], tau_R_pos.le⟩ ht_neg
            have hX00_lt : (X_real 0 0).re < QR_R.re := hX00_lt_QR
            linarith only [hre1, hre2, hX00_lt, hc_P3a]
          · unfold inAH_st at hst; simp only [hs_pos, ↓reduceIte] at hst
            rcases hst with hcr | hnb
            · have hid : (nBase_R.re ^ 2 + nBase_R.im ^ 2) * ((X_real s t).re - Tah_R.re) =
                  nBase_R.re * (dot2 nBase_R (X_real s t) - cBase_R) -
                  nBase_R.im * cross2 vLT_R (X_real s t - Lth_R) := by
                rw [← dot2_nBase_Tah]; unfold vLT_R nBase_R dot2 cross2
                simp only [Complex.sub_re, Complex.sub_im]; ring
              nlinarith only [hid, hnB_x_neg, hnB_y_pos, hlt, hcr, hc_P3b]
            · linarith only [hnb, hlt]
        set θ : ℝ := ((X_real s t).re - QR_R.re) / (Tah_R.re - QR_R.re)
        have hθ : θ ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith only [hc_P3a]) (by linarith only [hQR_lt_Tah]),
           (div_le_one (by linarith only [hQR_lt_Tah])).mpr (by linarith only [hc_P3b])⟩
        have hre : (X_real s t).re = (1 - θ) * QR_R.re + θ * Tah_R.re := by
          dsimp only [θ]; field_simp [(by linarith only [hQR_lt_Tah] : Tah_R.re - QR_R.re ≠ 0)]; ring
        have him : (1 - θ) * QR_R.im + θ * Tah_R.im ≤ (X_real s t).im := by
          have hline : dot2 nBase_R ((1 - θ) • QR_R + θ • Tah_R) = cBase_R := by
            rw [dot2_add_right, dot2_smul_right, dot2_smul_right, dot2_nBase_QR, dot2_nBase_Tah]; ring
          unfold dot2 at hline hnb_ge; simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] at hline
          rw [hre] at hnb_ge; nlinarith only [hline, hnb_ge, hnB_y_pos]
        exact hcontra_chord hzO hc28_29.2 inVec2_QR inVec2_Tah hθ hre (by simp; exact him)
      ·
        push Not at hc_P3b
        have hz_dLth : 1 ≤ ‖X_real s t - Lth_R‖ := by
          rcases eq_or_lt_of_le hs.2 with rfl | hlt
          · have hg := stage2_global_props hs ht
            have hcc := (circleCircleReal_dist (c1 := L_real th_R) (c2 := N_real t) (flip := true) hg.1.1 hg.1.2.le).1
            unfold Lth_R X_real; rw [hcc]
          · have hgt := norm_X_sub_L_gt_one_of_lt hs ht ⟨by linarith only [th_R_pos], le_refl _⟩ hlt
            unfold Lth_R; nlinarith only [hgt, norm_nonneg (X_real s t - L_real th_R)]
        have hz_im_gt : Lth_R.im ≤ (X_real s t).im := by
          have him130 := inAHstar_st_im_gt hs ht hAH
          have h115 : ((115 * (ONE / 256) : Int) : ℝ) / (ONE : ℝ) = 115 / 256 := by unfold ONE; norm_num
          have hR : (LthIv.2.2 : ℝ) / (ONE : ℝ) < ((115 * (ONE / 256) : Int) : ℝ) / (ONE : ℝ) := by
            rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast hord.2.2.2.2.2.2.2.2.2.2.2.1
          linarith only [inVec2_Lth.2.2, hR, h115, him130]
        have hP4_walk : ∀ (i : Nat) (l : List (Plane × Vec2Iv)),
            (∀ q ∈ l, ‖q.1 - Lth_R‖ = 1 ∧ Lth_R.im ≤ q.1.im ∧ inVec2 q.1 q.2) →
            checkGammaStarChords.chkP4 GAMMA_STAR_CHORDS i (l.map fun q => (q.2, true)) = true →
            ∀ (a b : Plane × Vec2Iv), l.head? = some a → l.getLast? = some b →
              a.1.re < (X_real s t).re → (X_real s t).re ≤ b.1.re → False := by
          intro i l
          induction l generalizing i with
          | nil => intro _ _ a _ ha; simp at ha
          | cons pa tl ih =>
            cases tl with
            | nil =>
              intro _ _ a b ha hb hlo hhi
              simp only [List.head?_cons, Option.some.injEq] at ha
              simp only [List.getLast?_singleton, Option.some.injEq] at hb
              subst ha; subst hb; linarith only [hlo, hhi]
            | cons pb rest =>
              intro hmem hgo a b ha hb hlo hhi
              simp only [List.head?_cons, Option.some.injEq] at ha; subst ha
              simp only [List.map_cons] at hgo
              unfold checkGammaStarChords.chkP4 at hgo
              cases hch_opt : GAMMA_STAR_CHORDS[i]? with
              | none => simp [hch_opt] at hgo
              | some ch =>
                simp only [hch_opt, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hgo
                have hpa := hmem pa (List.mem_cons_self ..)
                have hpb := hmem pb (List.mem_cons_of_mem _ (List.mem_cons_self ..))
                have hlt_ab : pa.1.re < pb.1.re := by
                  have hR : (pa.2.1.2 : ℝ) / (ONE : ℝ) < (pb.2.1.1 : ℝ) / (ONE : ℝ) := by
                    rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast hgo.1.2
                  linarith only [hpa.2.2.1.2, hR, hpb.2.2.1.1]
                by_cases hle_b : (X_real s t).re ≤ pb.1.re
                · set θ : ℝ := ((X_real s t).re - pa.1.re) / (pb.1.re - pa.1.re)
                  have hθ : θ ∈ Icc (0 : ℝ) 1 :=
                    ⟨div_nonneg (by linarith only [hlo]) (by linarith only [hlt_ab]),
                     (div_le_one (by linarith only [hlt_ab])).mpr (by linarith only [hle_b])⟩
                  have hre : (X_real s t).re = (1 - θ) * pa.1.re + θ * pb.1.re := by
                    dsimp only [θ]; field_simp [(by linarith only [hlt_ab] : pb.1.re - pa.1.re ≠ 0)]; ring
                  have him := upper_circle_chord_le hθ hpa.1 hpb.1 hz_dLth hpa.2.1 hpb.2.1 hz_im_gt hre
                  exact hcontra_chord hzO (List.mem_of_getElem? hch_opt) (hgo.1.1.1.1 ▸ hpa.2.2) (hgo.1.1.1.2 ▸ hpb.2.2) hθ hre
                    (by rw [hgo.1.1.2]; simp; exact him)
                · push Not at hle_b
                  have hb' : (pb :: rest).getLast? = some b := by simpa [List.getLast?_cons_cons] using hb
                  exact ih (i + 1) (fun q hq => hmem q (List.mem_cons_of_mem _ hq)) hgo.2 pb b rfl hb' hle_b hhi
        let d1 := P4_ARC_DEGS[0]!; let d2 := P4_ARC_DEGS[1]!; let d3 := P4_ARC_DEGS[2]!
        let d4 := P4_ARC_DEGS[3]!; let d5 := P4_ARC_DEGS[4]!; let d6 := P4_ARC_DEGS[5]!
        let d7 := P4_ARC_DEGS[6]!
        have hP4 : P4_ARC_DEGS = [d1, d2, d3, d4, d5, d6, d7] := by decide +kernel
        rw [hP4] at hokP4; dsimp only at hokP4
        simp only [Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at hokP4
        obtain ⟨hokPts, hchk4⟩ := hokP4
        let mkPt : Int → Plane × Vec2Iv := fun d =>
          (Lth_R + unitVec (degToRad d 1000000), v2Add LthIv (ivCosSinDeg d 1000000).1)
        let ptsR : List (Plane × Vec2Iv) :=
          [(Tah_R, TahIv), mkPt d1, mkPt d2, mkPt d3, mkPt d4, mkPt d5, mkPt d6, mkPt d7, (Xrt_R, XrtIv)]
        have hmk_prop : ∀ (d : Int), (ivCosSinDeg d 1000000).2 = true →
            (v2Add LthIv (ivCosSinDeg d 1000000).1).2.1 > LthIv.2.2 →
            ‖(mkPt d).1 - Lth_R‖ = 1 ∧ Lth_R.im ≤ (mkPt d).1.im ∧ inVec2 (mkPt d).1 (mkPt d).2 := by
          intro d hcs hgt
          have hcs_in : inVec2 (unitVec (degToRad d 1000000)) (ivCosSinDeg d 1000000).1 :=
            inIv_cosSinDeg d (by decide : 0 < 1000000) hcs
          have hin := inVec2_add inVec2_Lth hcs_in
          have hR : (LthIv.2.2 : ℝ) / (ONE : ℝ) < ((v2Add LthIv (ivCosSinDeg d 1000000).1).2.1 : ℝ) / (ONE : ℝ) := by
            rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast hgt
          exact ⟨by dsimp only [mkPt]; rw [add_sub_cancel_left]; exact norm_unitVec _,
            by linarith only [inVec2_Lth.2.2, hR, hin.2.1], hin⟩
        have hXrt_d : ‖Xrt_R - Lth_R‖ = 1 := by
          have hg := stage2_global_props ⟨by linarith only [th_R_pos], le_refl _⟩ ⟨by linarith only [tau_R_pos], le_refl _⟩
          exact (circleCircleReal_dist (c1 := L_real th_R) (c2 := N_real tau_R) (flip := true) hg.1.1 hg.1.2.le).1
        have hXrt_y : Lth_R.im ≤ Xrt_R.im := by
          have hR : (LthIv.2.2 : ℝ) / (ONE : ℝ) < (XrtIv.2.1 : ℝ) / (ONE : ℝ) := by
            rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast hokPts.2.2.2.2.2.2.2.2.2
          linarith only [inVec2_Lth.2.2, hR, inVec2_Xrt.2.1]
        have hTah_y : Lth_R.im ≤ Tah_R.im := by
          have hR : (LthIv.2.2 : ℝ) / (ONE : ℝ) < (TahIv.2.1 : ℝ) / (ONE : ℝ) := by
            rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast hokPts.1.2
          linarith only [inVec2_Lth.2.2, hR, inVec2_Tah.2.1]
        have hpts_ok : ∀ q ∈ ptsR, ‖q.1 - Lth_R‖ = 1 ∧ Lth_R.im ≤ q.1.im ∧ inVec2 q.1 q.2 :=
          forall_mem_nine
            ⟨Tah_dist_and_perp.1, hTah_y, inVec2_Tah⟩
            (hmk_prop d1 hokPts.2.1.1 hokPts.2.1.2)
            (hmk_prop d2 hokPts.2.2.1.1 hokPts.2.2.1.2)
            (hmk_prop d3 hokPts.2.2.2.1.1 hokPts.2.2.2.1.2)
            (hmk_prop d4 hokPts.2.2.2.2.1.1 hokPts.2.2.2.2.1.2)
            (hmk_prop d5 hokPts.2.2.2.2.2.1.1 hokPts.2.2.2.2.2.1.2)
            (hmk_prop d6 hokPts.2.2.2.2.2.2.1.1 hokPts.2.2.2.2.2.2.1.2)
            (hmk_prop d7 hokPts.2.2.2.2.2.2.2.1.1 hokPts.2.2.2.2.2.2.2.1.2)
            ⟨hXrt_d, hXrt_y, inVec2_Xrt⟩
        have hchk4' : checkGammaStarChords.chkP4 GAMMA_STAR_CHORDS 30 (ptsR.map fun q => (q.2, true)) = true := by
          simpa [ptsR, mkPt, hokPts.2.1.1, hokPts.2.2.1.1, hokPts.2.2.2.1.1, hokPts.2.2.2.2.1.1,
            hokPts.2.2.2.2.2.1.1, hokPts.2.2.2.2.2.2.1.1, hokPts.2.2.2.2.2.2.2.1.1] using hchk4
        exact hP4_walk 30 ptsR hpts_ok hchk4' (Tah_R, TahIv) (Xrt_R, XrtIv) rfl rfl hc_P3b hz_le_Xrt


private theorem s5_kpoly_geom :
    (v2Cross (v2Sub XrtIv E3Iv) nABIv).2 < 0 ∧
    (v2Cross (v2Sub XrtIv E3Iv) (v2Sub QIv XrtIv)).2 < 0 ∧
    (v2Cross nABIv (v2Sub XrtIv E3Iv)).1 > 0 ∧
    (v2Dot (v2Sub XrtIv E3Iv) uMEIv).1 > 0 ∧
    (v2Dot nFAIv uMEIv).1 > 0 ∧
    (v2Dot nFAIv nABIv).1 > 0 ∧
    (v2Dot (v2Sub XrtIv E3Iv) nFAIv).1 > 0 ∧
    (v2Dot (v2Sub XrtIv E3Iv) uDCIv).1 > 0 ∧
    (v2Dot (v2Sub PIv (N_iv (ivNeg tauIv))) nFAIv).1 > 0 ∧
    (v2Cross (v2Sub PIv (N_iv (ivNeg tauIv))) nFAIv).1 > 0 ∧
    (v2Cross (v2Sub XrtIv E3Iv) (v2Sub PIv (N_iv (ivNeg tauIv)))).1 > 0 ∧
    (v2Dot (v2Sub XrtIv E3Iv) (v2Sub (N_iv (ivNeg tauIv)) XrtIv)).2 + ONE < 0 ∧
    (v2Dot (v2Sub PIv (N_iv (ivNeg tauIv))) (v2Sub (N_iv (ivNeg tauIv)) XrtIv)).2 + ONE < 0 ∧
    (v2Dot NSTAR_IV LthIv).2 + ONE < CSTAR_IV.1 ∧
    (v2Dot NSTAR_IV PIv).2 < CSTAR_IV.1 ∧
    PIv.1.2 < QIv.1.1 ∧ 115 * (ONE / 256) < PIv.2.1 ∧ 115 * (ONE / 256) < QIv.2.1 ∧
    (v2Cross (v2Sub PhiTahIv GIv) nFAIv).1 > 0 ∧
    (v2Dot (v2Sub XrtIv E3Iv) nBaseIv).1 > 0 ∧
    (v2Dot (v2Sub XrtIv E3Iv) (v2Sub PhiTahIv GIv)).1 > 0 := by decide +kernel

private lemma regHex_abs_bounds {z : Plane} (hz : z ∈ regHex) : |z.re| ≤ 1 / 2 ∧ |z.im| ≤ 3 / 5 := by
  have hnorm := regHex_norm_le hz
  have hs3 : (5 / 3 : ℝ) < Real.sqrt 3 := by
    have : (5 / 3 : ℝ) ^ 2 < 3 := by norm_num
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith only [this, hsq, Real.sqrt_nonneg 3]
  have him : |z.im| ≤ 3 / 5 := by
    have h1 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    have h2 : 1 / Real.sqrt 3 ≤ 3 / 5 := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]; linarith only [hs3]
    linarith only [h1, hnorm, h2]
  have hre : |z.re| ≤ 1 / 2 := by
    rw [abs_le]
    have h0 : z.re ≤ 1 / 2 := by simpa [dot2, unitVec] using hz.1
    have h3 : -z.re ≤ 1 / 2 := by simpa [dot2, unitVec] using hz.2.2.2.1
    exact ⟨by linarith only [h3], h0⟩
  exact ⟨hre, him⟩

lemma checkSPolyTaggedPlane_sound {O : Set Plane} (hO : IsOrbiform O)
    (hOS : O ⊆ slantedPal σ_rad) {tag : Nat} {p : ExactPlane}
    (hchk : checkSPolyTaggedPlane tag p = true) : O ⊆ exactPlaneSet p := by
  have hO1 := one_pos_R
  obtain ⟨hOhex, hC_cut, hE_cut⟩ := slantedPal_iff_cuts.mp hOS
  obtain ⟨hex_qF, hex_qB, hex_qC, hex_qE, hex_qG⟩ := orbiform_contact_points hO hOS
  intro z hzO
  have hbd := regHex_abs_bounds (hOhex hzO)
  match tag with
  | 0 => exact checkExactHalfPlane_sound inVec2_nBC inIv_half hchk hbd.1 hbd.2 (hOhex hzO).1
  | 1 => exact checkExactHalfPlane_sound inVec2_nAB inIv_half hchk hbd.1 hbd.2 (hOhex hzO).2.1
  | 2 => exact checkExactHalfPlane_sound inVec2_nFA inIv_half hchk hbd.1 hbd.2 (hOhex hzO).2.2.1
  | 3 => exact checkExactHalfPlane_sound inVec2_nEF inIv_half hchk hbd.1 hbd.2 (hOhex hzO).2.2.2.1
  | 4 => exact checkExactHalfPlane_sound inVec2_nE inIv_half hchk hbd.1 hbd.2 (hE_cut z hzO)
  | 5 => exact checkExactHalfPlane_sound inVec2_nDE inIv_half hchk hbd.1 hbd.2 (hOhex hzO).2.2.2.2.1
  | 6 => exact checkExactHalfPlane_sound inVec2_nCD inIv_half hchk hbd.1 hbd.2 (hOhex hzO).2.2.2.2.2
  | 7 => exact checkExactHalfPlane_sound inVec2_nC inIv_half hchk hbd.1 hbd.2 (hC_cut z hzO)
  | 10 =>
    change (checkExactArcPlane p F3Iv && decide ((v2Dot ((p.1, p.1), (p.2.1, p.2.1)) (v2Sub F2Iv F3Iv)).2 ≤ 0 &&
      (v2Dot ((p.1, p.1), (p.2.1, p.2.1)) (v2Sub F1Iv F3Iv)).2 ≤ 0)) = true at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨qF, hqFO, hqF_EF, _, hqF_F⟩ := hex_qF
    have h1 : dot2 (planeVec p) (F2_R - F3_R) ≤ 0 :=
      le_trans (inIv_v2Dot (planeVec_inVec2 p) (inVec2_sub inVec2_F2 inVec2_F3)).2
        (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hchk.2.1) hO1.le)
    have h2 : dot2 (planeVec p) (F1_R - F3_R) ≤ 0 :=
      le_trans (inIv_v2Dot (planeVec_inVec2 p) (inVec2_sub inVec2_F1 inVec2_F3)).2
        (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hchk.2.2) hO1.le)
    have hFG : cross2 nF_R nEF_R ≠ 0 ∧ dot2 nF_R F3_R = 1 / 2 ∧ dot2 nEF_R F3_R = 1 / 2 ∧
        dot2 nEF_R F1_R = 1 / 2 ∧ dot2 nF_R F2_R = 1 / 2 ∧
        0 < dot2 nF_R (F1_R - F3_R) ∧ dot2 nEF_R (F2_R - F3_R) < 0 := by
      have hc : (v2Cross nEFIv nFIv).2 < 0 ∧ (v2Cross nFAIv nFIv).1 > 0 ∧
          (v2Dot nFIv (v2Sub F1Iv F3Iv)).1 > 0 ∧ (v2Dot nEFIv (v2Sub F2Iv F3Iv)).2 < 0 := by decide +kernel
      have hdet : cross2 nEF_R nF_R < 0 := lt_of_le_of_lt (inIv_v2Cross inVec2_nEF inVec2_nF).2 (div_neg_of_neg_of_pos (by exact_mod_cast hc.1) hO1)
      have hF3 := lineInterReal_eq (d1 := 1/2) (d2 := 1/2) hdet.ne
      have hF2 := lineInterReal_eq (d1 := 1/2) (d2 := 1/2) (ne_of_gt (lt_of_lt_of_le (div_pos (by exact_mod_cast hc.2.1) hO1) (inIv_v2Cross inVec2_nFA inVec2_nF).1))
      exact ⟨by rw [cross2_swap]; linarith only [hdet], hF3.2, hF3.1, F1_B1_on_hex.1, hF2.2,
        lt_of_lt_of_le (div_pos (by exact_mod_cast hc.2.2.1) hO1) (inIv_v2Dot inVec2_nF (inVec2_sub inVec2_F1 inVec2_F3)).1,
        lt_of_le_of_lt (inIv_v2Dot inVec2_nEF (inVec2_sub inVec2_F2 inVec2_F3)).2 (div_neg_of_neg_of_pos (by exact_mod_cast hc.2.2.2) hO1)⟩
    have hdot_le := tri_cone_dot_le hFG.1 hFG.2.1 hFG.2.2.1 hFG.2.2.2.1 hFG.2.2.2.2.1 hFG.2.2.2.2.2.1 hFG.2.2.2.2.2.2 hqF_F hqF_EF h2 h1
    have hball := checkExactArcPlane_sound inVec2_F3 hchk.1 (z := F3_R + (z - qF)) (by rw [add_sub_cancel_left]; simpa [Complex.dist_eq] using hO.2.1 z hzO qF hqFO)
    change dot2 (planeVec p) z ≤ planeOff p
    have hsplit : dot2 (planeVec p) z = dot2 (planeVec p) (F3_R + (z - qF)) + (dot2 (planeVec p) qF - dot2 (planeVec p) F3_R) := by
      rw [dot2_add_right, dot2_sub_right]; ring
    linarith only [hsplit, hdot_le, (show dot2 (planeVec p) (F3_R + (z - qF)) ≤ planeOff p from hball)]
  | 11 =>
    change (checkExactArcPlane p B3Iv && decide ((v2Dot ((p.1, p.1), (p.2.1, p.2.1)) (v2Sub B2Iv B3Iv)).2 ≤ 0 &&
      (v2Dot ((p.1, p.1), (p.2.1, p.2.1)) (v2Sub B1Iv B3Iv)).2 ≤ 0)) = true at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨qB, hqBO, hqB_AB, _, hqB_B⟩ := hex_qB
    have h1 : dot2 (planeVec p) (B2_R - B3_R) ≤ 0 :=
      le_trans (inIv_v2Dot (planeVec_inVec2 p) (inVec2_sub inVec2_B2 inVec2_B3)).2
        (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hchk.2.1) hO1.le)
    have h2 : dot2 (planeVec p) (B1_R - B3_R) ≤ 0 :=
      le_trans (inIv_v2Dot (planeVec_inVec2 p) (inVec2_sub inVec2_B1 inVec2_B3)).2
        (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hchk.2.2) hO1.le)
    have hBG : cross2 nB_R nAB_R ≠ 0 ∧ dot2 nB_R B3_R = 1 / 2 ∧ dot2 nAB_R B3_R = 1 / 2 ∧
        dot2 nAB_R B1_R = 1 / 2 ∧ dot2 nB_R B2_R = 1 / 2 ∧
        0 < dot2 nB_R (B1_R - B3_R) ∧ dot2 nAB_R (B2_R - B3_R) < 0 := by
      have hc : (v2Cross nABIv nBIv).2 < 0 ∧ (v2Cross nBCIv nBIv).1 > 0 ∧
          (v2Dot nBIv (v2Sub B1Iv B3Iv)).1 > 0 ∧ (v2Dot nABIv (v2Sub B2Iv B3Iv)).2 < 0 := by decide +kernel
      have hdet : cross2 nAB_R nB_R < 0 := lt_of_le_of_lt (inIv_v2Cross inVec2_nAB inVec2_nB).2 (div_neg_of_neg_of_pos (by exact_mod_cast hc.1) hO1)
      have hB3 := lineInterReal_eq (d1 := 1/2) (d2 := 1/2) hdet.ne
      have hB2 := lineInterReal_eq (d1 := 1/2) (d2 := 1/2) (ne_of_gt (lt_of_lt_of_le (div_pos (by exact_mod_cast hc.2.1) hO1) (inIv_v2Cross inVec2_nBC inVec2_nB).1))
      exact ⟨by rw [cross2_swap]; linarith only [hdet], hB3.2, hB3.1, F1_B1_on_hex.2.2.1, hB2.2,
        lt_of_lt_of_le (div_pos (by exact_mod_cast hc.2.2.1) hO1) (inIv_v2Dot inVec2_nB (inVec2_sub inVec2_B1 inVec2_B3)).1,
        lt_of_le_of_lt (inIv_v2Dot inVec2_nAB (inVec2_sub inVec2_B2 inVec2_B3)).2 (div_neg_of_neg_of_pos (by exact_mod_cast hc.2.2.2) hO1)⟩
    have hdot_le := tri_cone_dot_le hBG.1 hBG.2.1 hBG.2.2.1 hBG.2.2.2.1 hBG.2.2.2.2.1 hBG.2.2.2.2.2.1 hBG.2.2.2.2.2.2 hqB_B hqB_AB h2 h1
    have hball := checkExactArcPlane_sound inVec2_B3 hchk.1 (z := B3_R + (z - qB)) (by rw [add_sub_cancel_left]; simpa [Complex.dist_eq] using hO.2.1 z hzO qB hqBO)
    change dot2 (planeVec p) z ≤ planeOff p
    have hsplit : dot2 (planeVec p) z = dot2 (planeVec p) (B3_R + (z - qB)) + (dot2 (planeVec p) qB - dot2 (planeVec p) B3_R) := by
      rw [dot2_add_right, dot2_sub_right]; ring
    linarith only [hsplit, hdot_le, (show dot2 (planeVec p) (B3_R + (z - qB)) ≤ planeOff p from hball)]
  | 12 =>
    change (checkExactArcPlane p C3Iv && decide (p.2.1 ≤ 0)) = true at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨qC, hqCO, hqC_re, hqC_im⟩ := hex_qC
    have hC3_re : C3_R.re = 1 / 2 := by
      have hn : (v2Cross nBCIv nCIv).2 < 0 := by decide +kernel
      have h1 := (lineInterReal_eq (d1 := 1/2) (d2 := 1/2) (ne_of_lt (lt_of_le_of_lt (inIv_v2Cross inVec2_nBC inVec2_nC).2 (div_neg_of_neg_of_pos (by exact_mod_cast hn) hO1)))).1
      unfold C3_R; simpa [dot2, nBC_R, unitVec] using h1
    have hny : (planeVec p).im ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hchk.2) hO1.le
    have hdot_le : dot2 (planeVec p) qC ≤ dot2 (planeVec p) C3_R := by unfold dot2; rw [hqC_re, hC3_re]; nlinarith only [hny, hqC_im]
    have hball := checkExactArcPlane_sound inVec2_C3 hchk.1 (z := C3_R + (z - qC)) (by rw [add_sub_cancel_left]; simpa [Complex.dist_eq] using hO.2.1 z hzO qC hqCO)
    change dot2 (planeVec p) z ≤ planeOff p
    have hsplit : dot2 (planeVec p) z = dot2 (planeVec p) (C3_R + (z - qC)) + (dot2 (planeVec p) qC - dot2 (planeVec p) C3_R) := by
      rw [dot2_add_right, dot2_sub_right]; ring
    linarith only [hsplit, hdot_le, (show dot2 (planeVec p) (C3_R + (z - qC)) ≤ planeOff p from hball)]
  | 13 =>
    change (checkExactArcPlane p E3Iv && decide ((v2Dot ((p.1, p.1), (p.2.1, p.2.1)) (v2Sub D1Iv E3Iv)).2 ≤ 0)) = true at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨qE, hqEO, t, ht, hqE_eq⟩ := hex_qE
    have h1 : dot2 (planeVec p) (D1_R - E3_R) ≤ 0 :=
      le_trans (inIv_v2Dot (planeVec_inVec2 p) (inVec2_sub inVec2_D1 inVec2_E3)).2
        (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hchk.2) hO1.le)
    have hdot_le : dot2 (planeVec p) qE ≤ dot2 (planeVec p) E3_R := by
      have : dot2 (planeVec p) qE - dot2 (planeVec p) E3_R = t * dot2 (planeVec p) (D1_R - E3_R) := by
        rw [hqE_eq, dot2_add_right, dot2_smul_right, dot2_smul_right, dot2_sub_right]; ring
      linarith only [this, mul_nonpos_of_nonneg_of_nonpos ht.1 h1]
    have hball := checkExactArcPlane_sound inVec2_E3 hchk.1 (z := E3_R + (z - qE)) (by rw [add_sub_cancel_left]; simpa [Complex.dist_eq] using hO.2.1 z hzO qE hqEO)
    change dot2 (planeVec p) z ≤ planeOff p
    have hsplit : dot2 (planeVec p) z = dot2 (planeVec p) (E3_R + (z - qE)) + (dot2 (planeVec p) qE - dot2 (planeVec p) E3_R) := by
      rw [dot2_add_right, dot2_sub_right]; ring
    linarith only [hsplit, hdot_le, (show dot2 (planeVec p) (E3_R + (z - qE)) ≤ planeOff p from hball)]
  | 14 =>
    change (checkExactArcPlane p GIv && decide ((v2Dot ((p.1, p.1), (p.2.1, p.2.1)) (v2Sub D1Iv GIv)).2 ≤ 0)) = true at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨qG, hqGO, t, ht, hqG_eq⟩ := hex_qG
    have h1 : dot2 (planeVec p) (D1_R - G_R) ≤ 0 :=
      le_trans (inIv_v2Dot (planeVec_inVec2 p) (inVec2_sub inVec2_D1 inVec2_G)).2
        (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hchk.2) hO1.le)
    have hdot_le : dot2 (planeVec p) qG ≤ dot2 (planeVec p) G_R := by
      have : dot2 (planeVec p) qG - dot2 (planeVec p) G_R = t * dot2 (planeVec p) (D1_R - G_R) := by
        rw [hqG_eq, dot2_add_right, dot2_smul_right, dot2_smul_right, dot2_sub_right]; ring
      linarith only [this, mul_nonpos_of_nonneg_of_nonpos ht.1 h1]
    have hball := checkExactArcPlane_sound inVec2_G hchk.1 (z := G_R + (z - qG)) (by rw [add_sub_cancel_left]; simpa [Complex.dist_eq] using hO.2.1 z hzO qG hqGO)
    change dot2 (planeVec p) z ≤ planeOff p
    have hsplit : dot2 (planeVec p) z = dot2 (planeVec p) (G_R + (z - qG)) + (dot2 (planeVec p) qG - dot2 (planeVec p) G_R) := by
      rw [dot2_add_right, dot2_sub_right]; ring
    linarith only [hsplit, hdot_le, (show dot2 (planeVec p) (G_R + (z - qG)) ≤ planeOff p from hball)]
  | 8 => simp [checkSPolyTaggedPlane] at hchk
  | 9 => simp [checkSPolyTaggedPlane] at hchk
  | n + 15 =>
    have hne : ∀ k ≤ 14, (n + 15 == k) = false := fun k hk => beq_false_of_ne (by omega)
    simp only [checkSPolyTaggedPlane, hne 0 (by decide), hne 1 (by decide), hne 2 (by decide), hne 3 (by decide),
      hne 4 (by decide), hne 5 (by decide), hne 6 (by decide), hne 7 (by decide), hne 10 (by decide),
      hne 11 (by decide), hne 12 (by decide), hne 13 (by decide), hne 14 (by decide), Bool.false_eq_true, ↓reduceIte] at hchk

theorem checkKPolyTaggedPlane_sound {O : Set Plane} (hO : IsOrbiform O)
    (hOS : O ⊆ slantedPal σ_rad) (hOEH : ∀ z ∈ O, z ∉ E_H) (hOAH : ∀ z ∈ O, ¬ inAHstar_pt z)
    {panels320 : List GammaLPanelSpec} {evals320 : List (Iv × Vec2Iv × Vec2Iv)}
    (htile320 : checkGammaLPanelsTiling panels320 = true)
    (hdom320 : ∀ ps ∈ panels320, panelInDomain ps = true)
    (hzip320 : panels320.length = evals320.length ∧
      (panels320.zip evals320).all (fun pr => let r := evalGammaLPanel pr.1; r.2 && decide (r.1 == pr.2)) = true)
    (hsl320 : ∀ ps ∈ panels320, (evalGammaLPanel ps).1.1.1 > s5_mStarHi)
    {tag : Nat} {p : ExactPlane}
    (hchk : checkKPolyTaggedPlane evals320 tag p = true) :
    O ⊆ exactPlaneSet p := by
  have hO1 := one_pos_R
  have hOhex : O ⊆ regHex := (slantedPal_iff_cuts.mp hOS).1
  by_cases ht14 : tag ≤ 14
  · unfold checkKPolyTaggedPlane at hchk; simp only [ht14, ↓reduceIte] at hchk
    exact checkSPolyTaggedPlane_sound hO hOS hchk
  unfold checkKPolyTaggedPlane at hchk; simp only [ht14, ↓reduceIte] at hchk
  by_cases ht20 : tag = 20
  · subst ht20; simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq, beq_iff_eq] at hchk
    subst hchk; intro z hzO; change dot2 (planeVec nEHExact) z ≤ planeOff nEHExact; exact not_lt.mp (hOEH z hzO)
  have hne20 : (tag == 20) = false := beq_false_of_ne ht20
  simp only [hne20, Bool.false_eq_true, ↓reduceIte] at hchk
  have hkg := s5_kpoly_geom; have hord := s5_order_x
  have hnB_y_pos : 0 < nBase_R.im := lt_of_lt_of_le (div_pos (by exact_mod_cast hord.2.2.2.2.2.2.2.2.2.2.1) hO1) inVec2_nBase.2.1
  have hnB_x_neg : nBase_R.re < 0 := lt_of_le_of_lt inVec2_nBase.1.2 (div_neg_of_neg_of_pos (by exact_mod_cast hord.2.2.2.2.2.2.2.2.2.1) hO1)
  have hnS_y_pos : 0 < nStar_R.im := by unfold nStar_R; norm_num
  have hcr_BS_pos : 0 < cross2 nBase_R nStar_R := lt_of_lt_of_le (div_pos (by exact_mod_cast hord.2.2.2.2.2.2.1) hO1) (inIv_v2Cross inVec2_nBase inVec2_nStar).1
  have hX00_nStar : cStar_R < dot2 nStar_R X00_R := by
    have hR : (CSTAR_IV.2 : ℝ) / (ONE : ℝ) < ((v2Dot NSTAR_IV X00Iv).1 : ℝ) / (ONE : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast hord.2.2.2.2.2.2.2.1
    linarith only [inIv_cStar.2, hR, (inIv_v2Dot inVec2_nStar inVec2_X00).1]
  have hX00_lt_QR : X00_R.re < QR_R.re := by
    have hR : (X00Iv.1.2 : ℝ) / (ONE : ℝ) < (QRIv.1.1 : ℝ) / (ONE : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast hord.2.2.2.2.2.1
    linarith only [inVec2_X00.1.2, hR, inVec2_QR.1.1]
  have hP_lt_Phi : P_R.re < PhiTah_R.re := by
    have hR : (PIv.1.2 : ℝ) / (ONE : ℝ) < (PhiTahIv.1.1 : ℝ) / (ONE : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast hord.1
    linarith only [inVec2_P.1.2, hR, inVec2_PhiTah.1.1]
  have hPhi_lt_QL : PhiTah_R.re < QL_R.re := by
    have hR : (PhiTahIv.1.2 : ℝ) / (ONE : ℝ) < (QLIv.1.1 : ℝ) / (ONE : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast hord.2.1
    linarith only [inVec2_PhiTah.1.2, hR, inVec2_QL.1.1]
  have hQL_lt_QR : QL_R.re < QR_R.re := by
    have hR : (QLIv.1.2 : ℝ) / (ONE : ℝ) < (QRIv.1.1 : ℝ) / (ONE : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast hord.2.2.1
    linarith only [inVec2_QL.1.2, hR, inVec2_QR.1.1]
  have hQR_lt_Tah : QR_R.re < Tah_R.re := by
    have hR : (QRIv.1.2 : ℝ) / (ONE : ℝ) < (TahIv.1.1 : ℝ) / (ONE : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast hord.2.2.2.1
    linarith only [inVec2_QR.1.2, hR, inVec2_Tah.1.1]
  have hP_nFA : dot2 nFA_R P_R = 1 / 2 := by
    have hG_CD : dot2 nCD_R G_R = 1 / 2 := by
      unfold G_R; rw [dot2_add_right, dot2_smul_right, D1_on_CD_DE.1]
      have : dot2 nCD_R uDC_R = 0 := by
        unfold dot2 nCD_R uDC_R unitVec; rw [show -Real.pi / 3 = -(Real.pi / 3) by ring, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
      rw [this]; ring
    have hnFA_eq : nFA_R = -nCD_R := by
      unfold nFA_R nCD_R; rw [← unitVec_add_pi (-Real.pi / 3), show -Real.pi / 3 + Real.pi = 2 * Real.pi / 3 by ring]
    have hn : ‖nFA_R‖ = 1 := norm_unitVec _
    unfold P_R; rw [dot2_add_right, dot2_self, hn, hnFA_eq, dot2_neg_left, hG_CD]; ring
  have hQ_nAB : dot2 nAB_R Q_R = 1 / 2 := by
    have hE3_DE : dot2 nDE_R E3_R = 1 / 2 := (lineInterReal_eq (by
      have hn : (v2Cross nDEIv nEIv).2 < 0 := by decide +kernel
      have hR : ((v2Cross nDEIv nEIv).2 : ℝ) / (ONE : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hn) hO1
      linarith only [(inIv_v2Cross inVec2_nDE inVec2_nE).2, hR])).1
    have hnAB_eq : nAB_R = -nDE_R := by
      unfold nAB_R nDE_R; rw [← unitVec_add_pi (-2 * Real.pi / 3), show -2 * Real.pi / 3 + Real.pi = Real.pi / 3 by ring]
    have hn : ‖nAB_R‖ = 1 := norm_unitVec _
    unfold Q_R; rw [dot2_add_right, dot2_self, hn, hnAB_eq, dot2_neg_left, hE3_DE]; ring
  have hXrt_E3_norm : ‖Xrt_R - E3_R‖ = 1 := by
    have hg := stage2_global_props ⟨by linarith only [th_R_pos], le_refl _⟩ ⟨by linarith only [tau_R_pos], le_refl _⟩
    have hcc := (circleCircleReal_dist (c1 := L_real th_R) (c2 := N_real tau_R) (flip := true) hg.1.1 hg.1.2.le).2
    unfold Xrt_R X_real; rw [← N_real_tau_eq_E3]; exact hcc
  have hP_Nmt_norm : ‖P_R - N_real (-tau_R)‖ = 1 := by
    have hg := stage2_global_props ⟨le_refl _, by linarith only [th_R_pos]⟩ ⟨le_refl _, by linarith only [tau_R_pos]⟩
    have hcc := (circleCircleReal_dist (c1 := L_real (-th_R)) (c2 := N_real (-tau_R)) (flip := true) hg.1.1 hg.1.2.le).2
    rw [← X_real_neg_th_neg_tau_eq_P]; exact hcc
  have hcone_bdy : ∀ {u : Plane}, 0 < u.im → 0 ≤ cross2 u nFA_R → 0 ≤ cross2 (Xrt_R - E3_R) u →
      dot2 u Q_R ≤ dot2 u Xrt_R ∧
      (∀ z ∈ O,
        (dot2 (z - G_R) uDC_R ≤ 0 ∨ dot2 (z - E3_R) uME_R ≤ 0 ∨ z.im ≤ 115 / 256 ∨ ‖z - N_real (-tau_R)‖ ≤ 1) →
        dot2 u z ≤ max (dot2 u P_R) (dot2 u Xrt_R)) := by
    intro u hu_im hcr_u_FA hcr_XE_u
    have hs3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hdet_XE_FA : 0 < cross2 (Xrt_R - E3_R) nFA_R := by
      have hp : (v2Cross (v2Sub XrtIv E3Iv) nFAIv).1 > 0 := by decide +kernel
      exact lt_of_lt_of_le (div_pos (by exact_mod_cast hp) hO1) (inIv_v2Cross (inVec2_sub inVec2_Xrt inVec2_E3) inVec2_nFA).1
    have hdec_u := conic_decomp_2d (w := u) hdet_XE_FA.ne'
    have hc1_nn : 0 ≤ cross2 u nFA_R / cross2 (Xrt_R - E3_R) nFA_R := div_nonneg hcr_u_FA hdet_XE_FA.le
    have hc2_nn : 0 ≤ cross2 (Xrt_R - E3_R) u / cross2 (Xrt_R - E3_R) nFA_R := div_nonneg hcr_XE_u hdet_XE_FA.le
    have hu_nFA_nn : 0 ≤ dot2 u nFA_R := by
      have h1 : 0 < dot2 (Xrt_R - E3_R) nFA_R := lt_of_lt_of_le (div_pos (by exact_mod_cast hkg.2.2.2.2.2.2.1) hO1) (inIv_v2Dot (inVec2_sub inVec2_Xrt inVec2_E3) inVec2_nFA).1
      have hn : ‖nFA_R‖ = 1 := norm_unitVec _
      rw [hdec_u, dot2_add_left, dot2_smul_left, dot2_smul_left, dot2_self, hn]; nlinarith only [hc1_nn, hc2_nn, h1]
    have hu_uDC_nn : 0 ≤ dot2 u uDC_R := by
      have h1 : 0 < dot2 (Xrt_R - E3_R) uDC_R := lt_of_lt_of_le (div_pos (by exact_mod_cast hkg.2.2.2.2.2.2.2.1) hO1) (inIv_v2Dot (inVec2_sub inVec2_Xrt inVec2_E3) inVec2_uDC).1
      have h2 : dot2 nFA_R uDC_R = 0 := by unfold dot2 nFA_R uDC_R unitVec; rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
      rw [hdec_u, dot2_add_left, dot2_smul_left, dot2_smul_left, h2]; nlinarith only [hc1_nn, h1]
    have hu_nAB_nn : 0 ≤ dot2 u nAB_R := by
      have h1 : 0 < dot2 (Xrt_R - E3_R) nAB_R := by
        have hp : (v2Dot (v2Sub XrtIv E3Iv) nABIv).1 > 0 := by decide +kernel
        exact lt_of_lt_of_le (div_pos (by exact_mod_cast hp) hO1) (inIv_v2Dot (inVec2_sub inVec2_Xrt inVec2_E3) inVec2_nAB).1
      have h2 : 0 < dot2 nFA_R nAB_R := lt_of_lt_of_le (div_pos (by exact_mod_cast hkg.2.2.2.2.2.1) hO1) (inIv_v2Dot inVec2_nFA inVec2_nAB).1
      rw [hdec_u, dot2_add_left, dot2_smul_left, dot2_smul_left]; nlinarith only [hc1_nn, hc2_nn, h1, h2]
    have hu_uME_nn : 0 ≤ dot2 u uME_R := by
      have h1 : 0 < dot2 (Xrt_R - E3_R) uME_R := lt_of_lt_of_le (div_pos (by exact_mod_cast hkg.2.2.2.1) hO1) (inIv_v2Dot (inVec2_sub inVec2_Xrt inVec2_E3) inVec2_uME).1
      have h2 : 0 < dot2 nFA_R uME_R := lt_of_lt_of_le (div_pos (by exact_mod_cast hkg.2.2.2.2.1) hO1) (inIv_v2Dot inVec2_nFA inVec2_uME).1
      rw [hdec_u, dot2_add_left, dot2_smul_left, dot2_smul_left]; nlinarith only [hc1_nn, hc2_nn, h1, h2]
    have hQ_le_Xrt : dot2 u Q_R ≤ dot2 u Xrt_R := by
      set v := Xrt_R - E3_R
      have hv_norm : v.re ^ 2 + v.im ^ 2 = 1 := by
        have h := congrArg (· ^ 2) hXrt_E3_norm; rw [Complex.sq_norm, Complex.normSq_apply] at h; simpa only [sq, one_pow, mul_one] using h
      have hdot_v_QX : dot2 v (Q_R - Xrt_R) ≤ 0 := by
        have hQ_norm : ‖Q_R - E3_R‖ = 1 := by unfold Q_R; rw [add_sub_cancel_left]; exact norm_unitVec _
        have hsp : Q_R - Xrt_R = (Q_R - E3_R) - v := by dsimp only [v]; ring
        rw [hsp, dot2_sub_right, dot2_self, hXrt_E3_norm, one_pow]
        linarith only [dot2_le_norm_of_unit hXrt_E3_norm (Q_R - E3_R), hQ_norm]
      have hcr_v_QX : cross2 v (Q_R - Xrt_R) < 0 :=
        lt_of_le_of_lt (inIv_v2Cross (inVec2_sub inVec2_Xrt inVec2_E3) (inVec2_sub inVec2_Q inVec2_Xrt)).2
          (div_neg_of_neg_of_pos (by exact_mod_cast hkg.2.1) hO1)
      have hdot_u_v : 0 ≤ dot2 u v := by
        have h1 : 0 < dot2 nFA_R v := by rw [dot2_comm]; exact lt_of_lt_of_le (div_pos (by exact_mod_cast hkg.2.2.2.2.2.2.1) hO1) (inIv_v2Dot (inVec2_sub inVec2_Xrt inVec2_E3) inVec2_nFA).1
        rw [hdec_u, dot2_add_left, dot2_smul_left, dot2_smul_left, dot2_self, hXrt_E3_norm]; nlinarith only [hc1_nn, hc2_nn, h1]
      have hid : dot2 u (Q_R - Xrt_R) = (v.re ^ 2 + v.im ^ 2) * dot2 u (Q_R - Xrt_R) := by rw [hv_norm, one_mul]
      have hdecomp : (v.re ^ 2 + v.im ^ 2) * dot2 u (Q_R - Xrt_R) =
          dot2 u v * dot2 v (Q_R - Xrt_R) + cross2 v u * cross2 v (Q_R - Xrt_R) := by
        unfold dot2 cross2; ring
      have hcr_v_u : 0 ≤ cross2 v u := hcr_XE_u
      rw [dot2_sub_right] at hid hdecomp; linarith only [hid, hdecomp, mul_nonpos_of_nonneg_of_nonpos hdot_u_v hdot_v_QX, mul_nonpos_of_nonneg_of_nonpos hcr_v_u hcr_v_QX.le]
    refine ⟨hQ_le_Xrt, fun z hzO hcase => ?_⟩
    rcases hcase with hG | hE | hy115 | hNmt
    ·
      have hdot_P_uDC : dot2 (z - P_R) uDC_R ≤ 0 := by
        have h1 : dot2 nFA_R uDC_R = 0 := by unfold dot2 nFA_R uDC_R unitVec; rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
        have hsp : z - P_R = (z - G_R) - nFA_R := by unfold P_R; ring
        rw [hsp, dot2_sub_left, h1, sub_zero]; exact hG
      have hdot_P_nFA : dot2 nFA_R (z - P_R) ≤ 0 := by rw [dot2_sub_right, hP_nFA]; have hz := (hOhex hzO).2.2.1; change dot2 nFA_R z ≤ 1 / 2 at hz; linarith only [hz]
      have hid : dot2 u (z - P_R) = dot2 u nFA_R * dot2 nFA_R (z - P_R) + dot2 u uDC_R * dot2 (z - P_R) uDC_R := by
        unfold dot2 nFA_R uDC_R unitVec; rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
        linear_combination -((u.re * (z - P_R).re + u.im * (z - P_R).im) / 4) * hs3sq
      rw [dot2_sub_right] at hid
      exact le_trans (by linarith only [hid, mul_nonpos_of_nonneg_of_nonpos hu_nFA_nn hdot_P_nFA, mul_nonpos_of_nonneg_of_nonpos hu_uDC_nn hdot_P_uDC]) (le_max_left _ _)
    ·
      have hdot_Q_uME : dot2 (z - Q_R) uME_R ≤ 0 := by
        have h1 : dot2 nAB_R uME_R = 0 := by unfold dot2 nAB_R uME_R unitVec; rw [Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
        have hsp : z - Q_R = (z - E3_R) - nAB_R := by unfold Q_R; ring
        rw [hsp, dot2_sub_left, h1, sub_zero]; exact hE
      have hdot_Q_nAB : dot2 nAB_R (z - Q_R) ≤ 0 := by rw [dot2_sub_right, hQ_nAB]; have hz := (hOhex hzO).2.1; change dot2 nAB_R z ≤ 1 / 2 at hz; linarith only [hz]
      have hid : dot2 u (z - Q_R) = dot2 u nAB_R * dot2 nAB_R (z - Q_R) + dot2 u uME_R * dot2 (z - Q_R) uME_R := by
        unfold dot2 nAB_R uME_R unitVec; rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
        linear_combination -((u.re * (z - Q_R).re + u.im * (z - Q_R).im) / 4) * hs3sq
      rw [dot2_sub_right] at hid
      have hleQ : dot2 u z ≤ dot2 u Q_R := by linarith only [hid, mul_nonpos_of_nonneg_of_nonpos hu_nAB_nn hdot_Q_nAB, mul_nonpos_of_nonneg_of_nonpos hu_uME_nn hdot_Q_uME]
      exact le_trans (le_trans hleQ hQ_le_Xrt) (le_max_right _ _)
    ·
      have hnFA_y : 0 < nFA_R.im := by unfold nFA_R unitVec; rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]; exact div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
      have hnAB_y : 0 < nAB_R.im := by unfold nAB_R unitVec; rw [Real.sin_pi_div_three]; exact div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
      by_cases hleP : z.re ≤ P_R.re
      · have h1 : dot2 nFA_R (z - P_R) ≤ 0 := by rw [dot2_sub_right, hP_nFA]; have hz := (hOhex hzO).2.2.1; change dot2 nFA_R z ≤ 1 / 2 at hz; linarith only [hz]
        have hid : nFA_R.im * dot2 u (z - P_R) = u.im * dot2 nFA_R (z - P_R) + cross2 u nFA_R * (z.re - P_R.re) := by
          unfold dot2 cross2; simp only [Complex.sub_re, Complex.sub_im]; ring
        rw [dot2_sub_right] at hid
        have hle : dot2 u z ≤ dot2 u P_R := by nlinarith only [hid, hnFA_y, hu_im, h1, hcr_u_FA, hleP]
        exact le_trans hle (le_max_left _ _)
      · push Not at hleP
        by_cases hgeQ : Q_R.re ≤ z.re
        · have h1 : dot2 nAB_R (z - Q_R) ≤ 0 := by rw [dot2_sub_right, hQ_nAB]; have hz := (hOhex hzO).2.1; change dot2 nAB_R z ≤ 1 / 2 at hz; linarith only [hz]
          have hcr_AB_u : 0 ≤ cross2 nAB_R u := by
            have hc1 : 0 < cross2 nAB_R (Xrt_R - E3_R) := lt_of_lt_of_le (div_pos (by exact_mod_cast hkg.2.2.1) hO1) (inIv_v2Cross inVec2_nAB (inVec2_sub inVec2_Xrt inVec2_E3)).1
            have hc2 : 0 < cross2 nAB_R nFA_R := by
              have heq : cross2 nAB_R nFA_R = Real.sqrt 3 / 2 := by
                unfold cross2 nAB_R nFA_R unitVec
                rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
                ring
              rw [heq]; exact div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
            have hlin : cross2 nAB_R u = (cross2 u nFA_R / cross2 (Xrt_R - E3_R) nFA_R) * cross2 nAB_R (Xrt_R - E3_R) +
                (cross2 (Xrt_R - E3_R) u / cross2 (Xrt_R - E3_R) nFA_R) * cross2 nAB_R nFA_R := by
              conv_lhs => rw [hdec_u]
              unfold cross2; simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring
            rw [hlin]; nlinarith only [hc1_nn, hc2_nn, hc1, hc2]
          have hid : nAB_R.im * dot2 u (z - Q_R) = u.im * dot2 nAB_R (z - Q_R) - cross2 nAB_R u * (z.re - Q_R.re) := by
            unfold dot2 cross2; simp only [Complex.sub_re, Complex.sub_im]; ring
          rw [dot2_sub_right] at hid
          have hle : dot2 u z ≤ dot2 u Q_R := by nlinarith only [hid, hnAB_y, hu_im, h1, hcr_AB_u, hgeQ]
          exact le_trans (le_trans hle hQ_le_Xrt) (le_max_right _ _)
        · push Not at hgeQ
          have h115 : ((115 * (ONE / 256) : Int) : ℝ) / (ONE : ℝ) = 115 / 256 := by unfold ONE; norm_num
          have hP_y : 115 / 256 < P_R.im := by
            have hR : ((115 * (ONE / 256) : Int) : ℝ) / (ONE : ℝ) < (PIv.2.1 : ℝ) / (ONE : ℝ) := by
              rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast hkg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            linarith only [h115, hR, inVec2_P.2.1]
          have hQ_y : 115 / 256 < Q_R.im := by
            have hR : ((115 * (ONE / 256) : Int) : ℝ) / (ONE : ℝ) < (QIv.2.1 : ℝ) / (ONE : ℝ) := by
              rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast hkg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            linarith only [h115, hR, inVec2_Q.2.1]
          set θ : ℝ := (z.re - P_R.re) / (Q_R.re - P_R.re)
          have hPQ_pos : 0 < Q_R.re - P_R.re := by linarith only [hleP, hgeQ]
          have hθ : θ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith only [hleP]) hPQ_pos.le, (div_le_one hPQ_pos).mpr (by linarith only [hgeQ])⟩
          have hre : z.re = (1 - θ) * P_R.re + θ * Q_R.re := by dsimp only [θ]; field_simp [hPQ_pos.ne']; ring
          have him : z.im ≤ (1 - θ) * P_R.im + θ * Q_R.im := by nlinarith only [hy115, hP_y, hQ_y, hθ.1, hθ.2]
          have hdot : dot2 u z ≤ (1 - θ) * dot2 u P_R + θ * dot2 u Q_R := by unfold dot2; rw [hre]; nlinarith only [him, hu_im]
          have hm : (1 - θ) * dot2 u P_R + θ * dot2 u Q_R ≤ max (dot2 u P_R) (dot2 u Xrt_R) := by
            nlinarith only [le_max_left (dot2 u P_R) (dot2 u Xrt_R), le_max_right (dot2 u P_R) (dot2 u Xrt_R), hQ_le_Xrt, hθ.1, hθ.2]
          linarith only [hdot, hm]
    ·
      set wPN := P_R - N_real (-tau_R)
      by_cases hcr_PN : 0 ≤ cross2 wPN u
      · have hdet : 0 < cross2 wPN nFA_R := lt_of_lt_of_le (div_pos (by exact_mod_cast hkg.2.2.2.2.2.2.2.2.2.1) hO1)
          (inIv_v2Cross (inVec2_sub inVec2_P (inVec2_N_real (inIv_neg inIv_tau))) inVec2_nFA).1
        have hdec := conic_decomp_2d (v1 := wPN) (v2 := nFA_R) (w := u) hdet.ne'
        have h1 : dot2 wPN (z - P_R) ≤ 0 := by
          have hsp : z - P_R = (z - N_real (-tau_R)) - wPN := by dsimp only [wPN]; ring
          rw [hsp, dot2_sub_right, dot2_self, hP_Nmt_norm, one_pow]
          linarith only [dot2_le_norm_of_unit hP_Nmt_norm (z - N_real (-tau_R)), hNmt]
        have h2 : dot2 nFA_R (z - P_R) ≤ 0 := by rw [dot2_sub_right, hP_nFA]; have hz := (hOhex hzO).2.2.1; change dot2 nFA_R z ≤ 1 / 2 at hz; linarith only [hz]
        have hdot : dot2 u (z - P_R) ≤ 0 := by
          rw [hdec, dot2_add_left, dot2_smul_left, dot2_smul_left]
          exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (div_nonneg hcr_u_FA hdet.le) h1)
            (mul_nonpos_of_nonneg_of_nonpos (div_nonneg hcr_PN hdet.le) h2)
        rw [dot2_sub_right] at hdot; exact le_trans (by linarith only [hdot]) (le_max_left _ _)
      · push Not at hcr_PN
        have hdet : 0 < cross2 (Xrt_R - E3_R) wPN := lt_of_lt_of_le (div_pos (by exact_mod_cast hkg.2.2.2.2.2.2.2.2.2.2.1) hO1)
          (inIv_v2Cross (inVec2_sub inVec2_Xrt inVec2_E3) (inVec2_sub inVec2_P (inVec2_N_real (inIv_neg inIv_tau)))).1
        have hdec := conic_decomp_2d (v1 := Xrt_R - E3_R) (v2 := wPN) (w := u) hdet.ne'
        have ha_nn : 0 ≤ cross2 u wPN / cross2 (Xrt_R - E3_R) wPN := div_nonneg (by rw [cross2_swap]; linarith only [hcr_PN]) hdet.le
        have hb_nn : 0 ≤ cross2 (Xrt_R - E3_R) u / cross2 (Xrt_R - E3_R) wPN := div_nonneg hcr_XE_u hdet.le
        have h1 : dot2 (Xrt_R - E3_R) (z - Xrt_R) ≤ 0 := by
          have hsp : z - Xrt_R = (N_real (-tau_R) - Xrt_R) + (z - N_real (-tau_R)) := by ring
          have hbd := (inIv_v2Dot (inVec2_sub inVec2_Xrt inVec2_E3) (inVec2_sub (inVec2_N_real (inIv_neg inIv_tau)) inVec2_Xrt)).2
          have hR : ((v2Dot (v2Sub XrtIv E3Iv) (v2Sub (N_iv (ivNeg tauIv)) XrtIv)).2 : ℝ) / (ONE : ℝ) + 1 < 0 := by
            have h' : (((v2Dot (v2Sub XrtIv E3Iv) (v2Sub (N_iv (ivNeg tauIv)) XrtIv)).2 + ONE : Int) : ℝ) / (ONE : ℝ) < 0 :=
              div_neg_of_neg_of_pos (by exact_mod_cast hkg.2.2.2.2.2.2.2.2.2.2.2.1) hO1
            rw [Int.cast_add, add_div, div_self hO1.ne'] at h'; exact h'
          rw [hsp, dot2_add_right]
          linarith only [hbd, hR, dot2_le_norm_of_unit hXrt_E3_norm (z - N_real (-tau_R)), hNmt]
        have h2 : dot2 wPN (z - Xrt_R) ≤ 0 := by
          have hsp : z - Xrt_R = (N_real (-tau_R) - Xrt_R) + (z - N_real (-tau_R)) := by ring
          have hbd := (inIv_v2Dot (inVec2_sub inVec2_P (inVec2_N_real (inIv_neg inIv_tau))) (inVec2_sub (inVec2_N_real (inIv_neg inIv_tau)) inVec2_Xrt)).2
          have hR : ((v2Dot (v2Sub PIv (N_iv (ivNeg tauIv))) (v2Sub (N_iv (ivNeg tauIv)) XrtIv)).2 : ℝ) / (ONE : ℝ) + 1 < 0 := by
            have h' : (((v2Dot (v2Sub PIv (N_iv (ivNeg tauIv))) (v2Sub (N_iv (ivNeg tauIv)) XrtIv)).2 + ONE : Int) : ℝ) / (ONE : ℝ) < 0 :=
              div_neg_of_neg_of_pos (by exact_mod_cast hkg.2.2.2.2.2.2.2.2.2.2.2.2.1) hO1
            rw [Int.cast_add, add_div, div_self hO1.ne'] at h'; exact h'
          rw [hsp, dot2_add_right]
          linarith only [hbd, hR, dot2_le_norm_of_unit hP_Nmt_norm (z - N_real (-tau_R)), hNmt]
        have hdot : dot2 u (z - Xrt_R) ≤ 0 := by
          rw [hdec, dot2_add_left, dot2_smul_left, dot2_smul_left]
          exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha_nn h1) (mul_nonpos_of_nonneg_of_nonpos hb_nn h2)
        rw [dot2_sub_right] at hdot; exact le_trans (by linarith only [hdot]) (le_max_right _ _)
  have hO_nStar : ∀ z ∈ O, dot2 nStar_R z ≤ cStar_R := by
    intro z hzO
    have hcr1 : 0 ≤ cross2 nStar_R nFA_R := by
      have hp : (v2Cross NSTAR_IV nFAIv).1 > 0 := by decide +kernel
      exact le_of_lt (lt_of_lt_of_le (div_pos (by exact_mod_cast hp) hO1) (inIv_v2Cross inVec2_nStar inVec2_nFA).1)
    have hcr2 : 0 ≤ cross2 (Xrt_R - E3_R) nStar_R := by
      have hp : (v2Cross (v2Sub XrtIv E3Iv) NSTAR_IV).1 > 0 := by decide +kernel
      exact le_of_lt (lt_of_lt_of_le (div_pos (by exact_mod_cast hp) hO1) (inIv_v2Cross (inVec2_sub inVec2_Xrt inVec2_E3) inVec2_nStar).1)
    have hP_ns : dot2 nStar_R P_R ≤ cStar_R := by
      have hR : ((v2Dot NSTAR_IV PIv).2 : ℝ) / (ONE : ℝ) < (CSTAR_IV.1 : ℝ) / (ONE : ℝ) := by
        rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast hkg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      linarith only [(inIv_v2Dot inVec2_nStar inVec2_P).2, hR, inIv_cStar.1]
    have hXrt_ns : dot2 nStar_R Xrt_R ≤ cStar_R := by
      have hp : (v2Dot NSTAR_IV XrtIv).2 < CSTAR_IV.1 := by decide +kernel
      have hR : ((v2Dot NSTAR_IV XrtIv).2 : ℝ) / (ONE : ℝ) < (CSTAR_IV.1 : ℝ) / (ONE : ℝ) := by
        rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast hp
      linarith only [(inIv_v2Dot inVec2_nStar inVec2_Xrt).2, hR, inIv_cStar.1]
    by_cases hbdy : dot2 (z - G_R) uDC_R ≤ 0 ∨ dot2 (z - E3_R) uME_R ≤ 0 ∨ z.im ≤ 115 / 256 ∨ ‖z - N_real (-tau_R)‖ ≤ 1
    · exact le_trans ((hcone_bdy hnS_y_pos hcr1 hcr2).2 z hzO hbdy) (max_le hP_ns hXrt_ns)
    · push Not at hbdy
      by_cases hLth : ‖z - Lth_R‖ ≤ 1
      · have hsp : z = Lth_R + (z - Lth_R) := by ring
        have hR : ((v2Dot NSTAR_IV LthIv).2 : ℝ) / (ONE : ℝ) + 1 < (CSTAR_IV.1 : ℝ) / (ONE : ℝ) := by
          have h' : (((v2Dot NSTAR_IV LthIv).2 + ONE : Int) : ℝ) / (ONE : ℝ) < (CSTAR_IV.1 : ℝ) / (ONE : ℝ) := by
            rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast hkg.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          rw [Int.cast_add, add_div, div_self hO1.ne'] at h'; exact h'
        rw [hsp, dot2_add_right]
        have hns1 : ‖nStar_R‖ = 1 := norm_nStar
        linarith only [(inIv_v2Dot inVec2_nStar inVec2_Lth).2, dot2_le_norm_of_unit hns1 (z - Lth_R), hLth, hR, inIv_cStar.1]
      · push Not at hLth
        have hGE := orbiform_dist_G_E3_le_one hO hOS hzO hbdy.1.le hbdy.2.1.le
        have hbd := regHex_abs_bounds (hOhex hzO)
        have h154 : z.im ≤ 154 / 256 := by linarith only [(abs_le.mp hbd.2).2]
        obtain ⟨s, hs, t, ht, rfl⟩ := exists_st_of_upper_corner (abs_le.mp hbd.1) ⟨hbdy.2.2.1.le, h154⟩ hGE.1 hLth.le hGE.2 hbdy.2.2.2.le
        by_contra hgt; push Not at hgt
        exact hOAH (X_real s t) hzO ⟨s, hs, t, ht, rfl, Or.inr hgt⟩
  have hO_nBase : ∀ z ∈ O, dot2 nBase_R z ≤ cBase_R := by
    intro z hzO
    have hcr1 : 0 ≤ cross2 nBase_R nFA_R := by
      have hp : (v2Cross nBaseIv nFAIv).1 > 0 := by decide +kernel
      exact le_of_lt (lt_of_lt_of_le (div_pos (by exact_mod_cast hp) hO1) (inIv_v2Cross inVec2_nBase inVec2_nFA).1)
    have hcr2 : 0 ≤ cross2 (Xrt_R - E3_R) nBase_R := by
      have hp : (v2Cross (v2Sub XrtIv E3Iv) nBaseIv).1 > 0 := by decide +kernel
      exact le_of_lt (lt_of_lt_of_le (div_pos (by exact_mod_cast hp) hO1) (inIv_v2Cross (inVec2_sub inVec2_Xrt inVec2_E3) inVec2_nBase).1)
    have hP_nb : dot2 nBase_R P_R ≤ cBase_R := by
      have hp : (v2Dot nBaseIv PIv).2 < cBaseIv.1 := by decide +kernel
      have hR : ((v2Dot nBaseIv PIv).2 : ℝ) / (ONE : ℝ) < (cBaseIv.1 : ℝ) / (ONE : ℝ) := by
        rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast hp
      linarith only [(inIv_v2Dot inVec2_nBase inVec2_P).2, hR, inIv_cBase.1]
    have hXrt_nb : dot2 nBase_R Xrt_R ≤ cBase_R := by
      have hg := stage2_global_props ⟨by linarith only [th_R_pos], le_refl _⟩ ⟨by linarith only [tau_R_pos], le_refl _⟩
      have hcc := (circleCircleReal_dist (c1 := L_real th_R) (c2 := N_real tau_R) (flip := true) hg.1.1 hg.1.2.le).1
      have hsp : Xrt_R - Tah_R = (Xrt_R - Lth_R) - nBase_R := by unfold nBase_R; ring
      have h1 : dot2 nBase_R (Xrt_R - Tah_R) ≤ 0 := by
        have hnB1 : ‖nBase_R‖ = 1 := Tah_dist_and_perp.1
        rw [hsp, dot2_sub_right, dot2_self, hnB1, one_pow]
        linarith only [dot2_le_norm_of_unit hnB1 (Xrt_R - Lth_R), (show ‖Xrt_R - Lth_R‖ = 1 from hcc)]
      rw [dot2_sub_right, dot2_nBase_Tah] at h1; linarith only [h1]
    by_cases hbdy : dot2 (z - G_R) uDC_R ≤ 0 ∨ dot2 (z - E3_R) uME_R ≤ 0 ∨ z.im ≤ 115 / 256 ∨ ‖z - N_real (-tau_R)‖ ≤ 1
    · exact le_trans ((hcone_bdy hnB_y_pos hcr1 hcr2).2 z hzO hbdy) (max_le hP_nb hXrt_nb)
    · push Not at hbdy
      by_cases hLth : ‖z - Lth_R‖ ≤ 1
      · have hsp : z - Tah_R = (z - Lth_R) - nBase_R := by unfold nBase_R; ring
        have h1 : dot2 nBase_R (z - Tah_R) ≤ 0 := by
          have hnB1 : ‖nBase_R‖ = 1 := Tah_dist_and_perp.1
          rw [hsp, dot2_sub_right, dot2_self, hnB1, one_pow]
          linarith only [dot2_le_norm_of_unit hnB1 (z - Lth_R), hLth]
        rw [dot2_sub_right, dot2_nBase_Tah] at h1; linarith only [h1]
      · push Not at hLth
        by_cases hleQR : z.re ≤ QR_R.re
        · have hns := hO_nStar z hzO
          have hid : nStar_R.im * (dot2 nBase_R z - cBase_R) =
              nBase_R.im * (dot2 nStar_R z - cStar_R) + cross2 nBase_R nStar_R * (z.re - QR_R.re) := by
            rw [← dot2_nBase_QR, ← dot2_nStar_QR]; unfold dot2 cross2; ring
          nlinarith only [hid, hnS_y_pos, hnB_y_pos, hns, hcr_BS_pos, hleQR]
        · push Not at hleQR
          have hGE := orbiform_dist_G_E3_le_one hO hOS hzO hbdy.1.le hbdy.2.1.le
          have hbd := regHex_abs_bounds (hOhex hzO)
          obtain ⟨s, hs, t, ht, rfl⟩ := exists_st_of_upper_corner (abs_le.mp hbd.1) ⟨hbdy.2.2.1.le, by linarith only [(abs_le.mp hbd.2).2]⟩ hGE.1 hLth.le hGE.2 hbdy.2.2.2.le
          have hns := hO_nStar (X_real s t) hzO
          have hs_pos : 0 < s := by
            by_contra hle0; push Not at hle0
            have h1 := dot2_nStar_X_anti_s ht hs ⟨by linarith only [th_R_pos], th_R_pos.le⟩ hle0
            have ht_neg : t < 0 := by
              by_contra hge; push Not at hge
              have h2 := dot2_nStar_X_zero_gt_cStar ⟨hge, ht.2⟩
              linarith only [h1, h2, hns]
            have hre1 := X_real_re_mono_s ht hs ⟨by linarith only [th_R_pos], th_R_pos.le⟩ hle0
            have hre2 : (X_real 0 t).re < X00_R.re :=
              X_real_re_strictMono_t ⟨by linarith only [th_R_pos], th_R_pos.le⟩ ht ⟨by linarith only [tau_R_pos], tau_R_pos.le⟩ ht_neg
            linarith only [hre1, hre2, hX00_lt_QR, hleQR]
          by_contra hgt; push Not at hgt
          exact hOAH (X_real s t) hzO ⟨s, hs, t, ht, rfl, Or.inl (by unfold inAH_st; simp only [hs_pos, ↓reduceIte]; exact Or.inr hgt)⟩
  by_cases ht21 : tag = 21
  · subst ht21; simp only [beq_self_eq_true, ↓reduceIte] at hchk
    by_cases hny : p.2.1 ≤ 0
    · simp only [hny, ↓reduceIte] at hchk; cases hchk
    simp only [hny, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨harc, ⟨⟨⟨⟨hcr_u_FA, hcr_XE_u⟩, _⟩, hcr_u_B⟩, hcr_u_S⟩⟩, _⟩ := hchk
    have hu_im : 0 < (planeVec p).im := div_pos (by exact_mod_cast (show 0 < p.2.1 by omega)) hO1
    have hc_u_FA : 0 ≤ cross2 (planeVec p) nFA_R := le_trans (div_nonneg (by exact_mod_cast hcr_u_FA) hO1.le) (inIv_v2Cross (planeVec_inVec2 p) inVec2_nFA).1
    have hc_XE_u : 0 ≤ cross2 (Xrt_R - E3_R) (planeVec p) := le_trans (div_nonneg (by exact_mod_cast hcr_XE_u) hO1.le) (inIv_v2Cross (inVec2_sub inVec2_Xrt inVec2_E3) (planeVec_inVec2 p)).1
    have hc_u_B : 0 ≤ cross2 (planeVec p) nBase_R := le_trans (div_nonneg (by exact_mod_cast hcr_u_B) hO1.le) (inIv_v2Cross (planeVec_inVec2 p) inVec2_nBase).1
    have hc_u_S : 0 ≤ cross2 (planeVec p) nStar_R := le_trans (div_nonneg (by exact_mod_cast hcr_u_S) hO1.le) (inIv_v2Cross (planeVec_inVec2 p) inVec2_nStar).1
    have hTah_le : dot2 (planeVec p) Tah_R ≤ planeOff p := checkExactArcPlane_sound inVec2_Lth harc Tah_dist_and_perp.1.le
    have hXrt_le : dot2 (planeVec p) Xrt_R ≤ planeOff p := by
      have hg := stage2_global_props ⟨by linarith only [th_R_pos], le_refl _⟩ ⟨by linarith only [tau_R_pos], le_refl _⟩
      exact checkExactArcPlane_sound inVec2_Lth harc (circleCircleReal_dist (c1 := L_real th_R) (c2 := N_real tau_R) (flip := true) hg.1.1 hg.1.2.le).1.le
    have hQR_le_Tah : dot2 (planeVec p) QR_R ≤ dot2 (planeVec p) Tah_R := by
      have hid : nBase_R.im * dot2 (planeVec p) (QR_R - Tah_R) =
          (planeVec p).im * dot2 nBase_R (QR_R - Tah_R) + cross2 (planeVec p) nBase_R * (QR_R.re - Tah_R.re) := by
        unfold dot2 cross2; simp only [Complex.sub_re, Complex.sub_im]; ring
      rw [dot2_sub_right, dot2_sub_right, dot2_nBase_QR, dot2_nBase_Tah, sub_self, mul_zero, zero_add] at hid
      nlinarith only [hid, hnB_y_pos, hc_u_B, hQR_lt_Tah]
    have hP_le_QR : dot2 (planeVec p) P_R ≤ dot2 (planeVec p) QR_R := by
      have hP_ns : dot2 nStar_R P_R ≤ cStar_R := by
        have hR : ((v2Dot NSTAR_IV PIv).2 : ℝ) / (ONE : ℝ) < (CSTAR_IV.1 : ℝ) / (ONE : ℝ) := by
          rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast hkg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        linarith only [(inIv_v2Dot inVec2_nStar inVec2_P).2, hR, inIv_cStar.1]
      have hid : nStar_R.im * dot2 (planeVec p) (P_R - QR_R) =
          (planeVec p).im * dot2 nStar_R (P_R - QR_R) + cross2 (planeVec p) nStar_R * (P_R.re - QR_R.re) := by
        unfold dot2 cross2; simp only [Complex.sub_re, Complex.sub_im]; ring
      rw [dot2_sub_right, dot2_sub_right, dot2_nStar_QR] at hid
      nlinarith only [hid, hnS_y_pos, hu_im, hP_ns, hc_u_S, hP_lt_Phi, hPhi_lt_QL, hQL_lt_QR]
    intro z hzO
    change dot2 (planeVec p) z ≤ planeOff p
    by_cases hbdy : dot2 (z - G_R) uDC_R ≤ 0 ∨ dot2 (z - E3_R) uME_R ≤ 0 ∨ z.im ≤ 115 / 256 ∨ ‖z - N_real (-tau_R)‖ ≤ 1
    · exact le_trans ((hcone_bdy hu_im hc_u_FA hc_XE_u).2 z hzO hbdy) (max_le (le_trans hP_le_QR (le_trans hQR_le_Tah hTah_le)) hXrt_le)
    · push Not at hbdy
      by_cases hLth : ‖z - Lth_R‖ ≤ 1
      · exact checkExactArcPlane_sound inVec2_Lth harc hLth
      · push Not at hLth
        by_cases hz_QR : z.re ≤ QR_R.re
        · have hns := hO_nStar z hzO
          have hid : nStar_R.im * dot2 (planeVec p) (z - QR_R) =
              (planeVec p).im * dot2 nStar_R (z - QR_R) + cross2 (planeVec p) nStar_R * (z.re - QR_R.re) := by
            unfold dot2 cross2; simp only [Complex.sub_re, Complex.sub_im]; ring
          rw [dot2_sub_right, dot2_sub_right, dot2_nStar_QR] at hid
          have hle : dot2 (planeVec p) z ≤ dot2 (planeVec p) QR_R := by nlinarith only [hid, hnS_y_pos, hu_im, hns, hc_u_S, hz_QR]
          linarith only [hle, hQR_le_Tah, hTah_le]
        · push Not at hz_QR
          by_cases hz_Tah : z.re ≤ Tah_R.re
          · have hnb := hO_nBase z hzO
            have hid : nBase_R.im * dot2 (planeVec p) (z - Tah_R) =
                (planeVec p).im * dot2 nBase_R (z - Tah_R) + cross2 (planeVec p) nBase_R * (z.re - Tah_R.re) := by
              unfold dot2 cross2; simp only [Complex.sub_re, Complex.sub_im]; ring
            rw [dot2_sub_right, dot2_sub_right, dot2_nBase_Tah] at hid
            have hle : dot2 (planeVec p) z ≤ dot2 (planeVec p) Tah_R := by nlinarith only [hid, hnB_y_pos, hu_im, hnb, hc_u_B, hz_Tah]
            linarith only [hle, hTah_le]
          · push Not at hz_Tah
            have hGE := orbiform_dist_G_E3_le_one hO hOS hzO hbdy.1.le hbdy.2.1.le
            have hbd := regHex_abs_bounds (hOhex hzO)
            obtain ⟨s, hs, t, ht, rfl⟩ := exists_st_of_upper_corner (abs_le.mp hbd.1) ⟨hbdy.2.2.1.le, by linarith only [(abs_le.mp hbd.2).2]⟩ hGE.1 hLth.le hGE.2 hbdy.2.2.2.le
            have hns := hO_nStar (X_real s t) hzO
            have hs_pos : 0 < s := by
              by_contra hle0; push Not at hle0
              have h1 := dot2_nStar_X_anti_s ht hs ⟨by linarith only [th_R_pos], th_R_pos.le⟩ hle0
              have ht_neg : t < 0 := by
                by_contra hge; push Not at hge
                have h2 := dot2_nStar_X_zero_gt_cStar ⟨hge, ht.2⟩
                linarith only [h1, h2, hns]
              have hre1 := X_real_re_mono_s ht hs ⟨by linarith only [th_R_pos], th_R_pos.le⟩ hle0
              have hre2 : (X_real 0 t).re < X00_R.re :=
                X_real_re_strictMono_t ⟨by linarith only [th_R_pos], th_R_pos.le⟩ ht ⟨by linarith only [tau_R_pos], tau_R_pos.le⟩ ht_neg
              linarith only [hre1, hre2, hX00_lt_QR, hz_QR]
            have hcr_nn : 0 ≤ cross2 nBase_R (X_real s t - Tah_R) := by
              have hsp : X_real s t - Tah_R = (X_real s t - Lth_R) - nBase_R := by unfold nBase_R; ring
              have hcr_eq : cross2 nBase_R (X_real s t - Tah_R) = cross2 vLT_R (X_real s t - Lth_R) := by
                rw [hsp]; unfold vLT_R nBase_R cross2; simp only [Complex.sub_re, Complex.sub_im]; ring
              rw [hcr_eq]; by_contra hlt; push Not at hlt
              exact hOAH (X_real s t) hzO ⟨s, hs, t, ht, rfl, Or.inl (by unfold inAH_st; simp only [hs_pos, ↓reduceIte]; exact Or.inl hlt)⟩
            have hnb := hO_nBase (X_real s t) hzO
            have hnB_sq : nBase_R.re ^ 2 + nBase_R.im ^ 2 = 1 := by
              have h := congrArg (· ^ 2) Tah_dist_and_perp.1
              rw [Complex.sq_norm, Complex.normSq_apply] at h
              unfold nBase_R; simpa only [sq, one_pow, mul_one] using h
            have hdot_u_nB : 0 ≤ dot2 (planeVec p) nBase_R := by
              have hdet : 0 < cross2 (Xrt_R - E3_R) nFA_R := by
                have hp : (v2Cross (v2Sub XrtIv E3Iv) nFAIv).1 > 0 := by decide +kernel
                exact lt_of_lt_of_le (div_pos (by exact_mod_cast hp) hO1) (inIv_v2Cross (inVec2_sub inVec2_Xrt inVec2_E3) inVec2_nFA).1
              have hdec := conic_decomp_2d (v1 := Xrt_R - E3_R) (v2 := nFA_R) (w := planeVec p) hdet.ne'
              have h1 : 0 < dot2 (Xrt_R - E3_R) nBase_R := lt_of_lt_of_le (div_pos (by exact_mod_cast hkg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) hO1)
                (inIv_v2Dot (inVec2_sub inVec2_Xrt inVec2_E3) inVec2_nBase).1
              have h2 : 0 < dot2 nFA_R nBase_R := by
                have hp : (v2Dot nFAIv nBaseIv).1 > 0 := by decide +kernel
                exact lt_of_lt_of_le (div_pos (by exact_mod_cast hp) hO1) (inIv_v2Dot inVec2_nFA inVec2_nBase).1
              rw [hdec, dot2_add_left, dot2_smul_left, dot2_smul_left]
              exact add_nonneg (mul_nonneg (div_nonneg hc_u_FA hdet.le) h1.le) (mul_nonneg (div_nonneg hc_XE_u hdet.le) h2.le)
            have hid : dot2 (planeVec p) (X_real s t - Tah_R) =
                dot2 (planeVec p) nBase_R * dot2 nBase_R (X_real s t - Tah_R) -
                cross2 (planeVec p) nBase_R * cross2 nBase_R (X_real s t - Tah_R) := by
              have h1 : dot2 (planeVec p) (X_real s t - Tah_R) = (nBase_R.re ^ 2 + nBase_R.im ^ 2) * dot2 (planeVec p) (X_real s t - Tah_R) := by
                rw [hnB_sq, one_mul]
              rw [h1]; unfold dot2 cross2; ring
            rw [dot2_sub_right, dot2_sub_right, dot2_nBase_Tah] at hid
            have hle : dot2 (planeVec p) (X_real s t) ≤ dot2 (planeVec p) Tah_R := by
              nlinarith only [hid, hdot_u_nB, hnb, hc_u_B, hcr_nn]
            linarith only [hle, hTah_le]
  have hne21 : (tag == 21) = false := beq_false_of_ne ht21
  simp only [hne21, Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases ht22 : tag = 22
  · subst ht22; simp only [beq_self_eq_true, ↓reduceIte] at hchk
    intro z hzO; have hbd := regHex_abs_bounds (hOhex hzO)
    exact checkExactHalfPlane_sound inVec2_nBase inIv_cBase hchk hbd.1 hbd.2 (hO_nBase z hzO)
  have hne22 : (tag == 22) = false := beq_false_of_ne ht22
  simp only [hne22, Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases ht23 : tag = 23
  · subst ht23; simp only [beq_self_eq_true, ↓reduceIte] at hchk
    intro z hzO; have hbd := regHex_abs_bounds (hOhex hzO)
    exact checkExactHalfPlane_sound inVec2_nStar inIv_cStar hchk hbd.1 hbd.2 (hO_nStar z hzO)
  have hne23 : (tag == 23) = false := beq_false_of_ne ht23
  simp only [hne23, Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases ht24 : tag = 24
  · subst ht24; simp only [beq_self_eq_true, ↓reduceIte] at hchk
    unfold checkGammaLUpperPlane at hchk; dsimp only at hchk
    by_cases hny : p.2.1 ≤ 0
    · simp only [hny, ↓reduceIte] at hchk; cases hchk
    simp only [hny, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨⟨hcr_u_FA, hcr_XE_u⟩, hcr_u_PhiG⟩, hcr_B_u⟩, hokPans⟩, ⟨⟨⟨⟨hdP, hdQL⟩, hdQR⟩, hdTah⟩, hdXrt⟩⟩ := hchk
    have hny_pos : p.2.1 > 0 := by omega
    have hu_im : 0 < (planeVec p).im := div_pos (by exact_mod_cast hny_pos) hO1
    have hc_u_FA : 0 ≤ cross2 (planeVec p) nFA_R := le_trans (div_nonneg (by exact_mod_cast hcr_u_FA) hO1.le) (inIv_v2Cross (planeVec_inVec2 p) inVec2_nFA).1
    have hc_XE_u : 0 ≤ cross2 (Xrt_R - E3_R) (planeVec p) := le_trans (div_nonneg (by exact_mod_cast hcr_XE_u) hO1.le) (inIv_v2Cross (inVec2_sub inVec2_Xrt inVec2_E3) (planeVec_inVec2 p)).1
    have hc_u_PhiG : 0 ≤ cross2 (planeVec p) (PhiTah_R - G_R) := le_trans (div_nonneg (by exact_mod_cast hcr_u_PhiG) hO1.le) (inIv_v2Cross (planeVec_inVec2 p) (inVec2_sub inVec2_PhiTah inVec2_G)).1
    have hc_B_u : 0 ≤ cross2 nBase_R (planeVec p) := le_trans (div_nonneg (by exact_mod_cast hcr_B_u) hO1.le) (inIv_v2Cross inVec2_nBase (planeVec_inVec2 p)).1
    have hP_le : dot2 (planeVec p) P_R ≤ planeOff p := le_trans (inIv_v2Dot (planeVec_inVec2 p) inVec2_P).2 (by unfold planeOff; rw [div_le_div_iff_of_pos_right hO1]; exact_mod_cast hdP)
    have hQL_le : dot2 (planeVec p) QL_R ≤ planeOff p := le_trans (inIv_v2Dot (planeVec_inVec2 p) inVec2_QL).2 (by unfold planeOff; rw [div_le_div_iff_of_pos_right hO1]; exact_mod_cast hdQL)
    have hQR_le : dot2 (planeVec p) QR_R ≤ planeOff p := le_trans (inIv_v2Dot (planeVec_inVec2 p) inVec2_QR).2 (by unfold planeOff; rw [div_le_div_iff_of_pos_right hO1]; exact_mod_cast hdQR)
    have hTah_le : dot2 (planeVec p) Tah_R ≤ planeOff p := le_trans (inIv_v2Dot (planeVec_inVec2 p) inVec2_Tah).2 (by unfold planeOff; rw [div_le_div_iff_of_pos_right hO1]; exact_mod_cast hdTah)
    have hXrt_le : dot2 (planeVec p) Xrt_R ≤ planeOff p := le_trans (inIv_v2Dot (planeVec_inVec2 p) inVec2_Xrt).2 (by unfold planeOff; rw [div_le_div_iff_of_pos_right hO1]; exact_mod_cast hdXrt)
    have hzip_mem : ∀ ps ∈ panels320, (evalGammaLPanel ps).2 = true ∧ (evalGammaLPanel ps).1 ∈ evals320 := by
      have haux : ∀ (l1 : List GammaLPanelSpec) (l2 : List (Iv × Vec2Iv × Vec2Iv)),
          l1.length = l2.length →
          (l1.zip l2).all (fun pr => let r := evalGammaLPanel pr.1; r.2 && decide (r.1 == pr.2)) = true →
          ∀ ps ∈ l1, (evalGammaLPanel ps).2 = true ∧ (evalGammaLPanel ps).1 ∈ l2 := by
        intro l1; induction l1 with
        | nil => intro _ _ _ ps hps; cases hps
        | cons a tl1 ih =>
          intro l2 hlen hall ps hps
          cases l2 with
          | nil => simp at hlen
          | cons b tl2 =>
            simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hall
            rcases List.mem_cons.mp hps with rfl | hmem
            · exact ⟨hall.1.1, hall.1.2 ▸ List.mem_cons_self ..⟩
            · have hrec := ih tl2 (by simpa using hlen) hall.2 ps hmem
              exact ⟨hrec.1, List.mem_cons_of_mem _ hrec.2⟩
      exact haux panels320 evals320 hzip320.1 hzip320.2
    have hqR320 := qL_right_props htile320 hdom320 (fun ps hps => (hzip_mem ps hps).1) hsl320
    have hqL_le : ∀ lam ∈ Icc lamQL_R 1, dot2 (planeVec p) (q_L lam) ≤ planeOff p := by
      intro lam hlam
      by_cases hlo : lam < (lamQLIv.1 : ℝ) / (ONE : ℝ)
      · have h12 : lamQLIv.1 ≤ lamQLIv.2 := by decide +kernel
        have h12R : (lamQLIv.1 : ℝ) / (ONE : ℝ) ≤ (lamQLIv.2 : ℝ) / (ONE : ℝ) := by rw [div_le_div_iff_of_pos_right hO1]; exact_mod_cast h12
        have hin := inIv_rat 216591 (by decide : 0 < 1000000)
        have hR : (lamQLIv.2 : ℝ) / (ONE : ℝ) < ((ivRat 216591 1000000).1 : ℝ) / (ONE : ℝ) := by
          rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast s5_pan5_in_QLIv.2.2.2.2.2
        have hnormB : ((216591 : Int) : ℝ) / ((1000000 : Nat) : ℝ) = (216591 / 1000000 : ℝ) := by norm_num
        rw [hnormB] at hin
        have hmem5 : lam ∈ Icc (216582 / 1000000 : ℝ) (216591 / 1000000) :=
          ⟨le_trans lamQL_R_spec.1.1 hlam.1, by linarith only [hlo, h12R, hR, hin.1]⟩
        exact le_trans (inIv_v2Dot (planeVec_inVec2 p) (inVec2_qL_pan5 hmem5)).2
          (by unfold planeOff; rw [div_le_div_iff_of_pos_right hO1]; exact_mod_cast hdQL)
      · push Not at hlo
        obtain ⟨ps, hps, hlam_ps⟩ := checkGammaLPanelsTiling_cover htile320 hdom320 hlo hlam.2
        have hz := hzip_mem ps hps
        have hpan := List.all_eq_true.mp hokPans (evalGammaLPanel ps).1 hz.2
        exact evalGammaLPanel_tent_roof (hdom320 ps hps) hz.1 hny_pos hpan hlam_ps
    have hPhi_le : dot2 (planeVec p) PhiTah_R ≤ planeOff p := hqL_le 1 ⟨by linarith only [lamQL_R_spec.1.2], le_refl 1⟩
    intro z hzO
    change dot2 (planeVec p) z ≤ planeOff p
    by_cases hbdy : dot2 (z - G_R) uDC_R ≤ 0 ∨ dot2 (z - E3_R) uME_R ≤ 0 ∨ z.im ≤ 115 / 256 ∨ ‖z - N_real (-tau_R)‖ ≤ 1
    · exact le_trans ((hcone_bdy hu_im hc_u_FA hc_XE_u).2 z hzO hbdy) (max_le hP_le hXrt_le)
    · push Not at hbdy
      have hGE := orbiform_dist_G_E3_le_one hO hOS hzO hbdy.1.le hbdy.2.1.le
      by_cases hlePhi : z.re ≤ PhiTah_R.re
      ·
        set vPG := PhiTah_R - G_R
        have hvPG_norm : ‖vPG‖ = 1 := by
          have hsp1 := st_of_lam_spec ⟨zero_le_one, le_refl (1 : ℝ)⟩
          have hg := stage2_global_props (s := -th_R) (t := -tTah_R) ⟨le_refl _, by linarith only [th_R_pos]⟩
            ⟨by unfold tTah_R; linarith only [hsp1.2.1.2], by unfold tTah_R; linarith only [hsp1.2.1.1]⟩
          have hcc := (circleCircleReal_dist (c1 := L_real (-th_R)) (c2 := N_real (-tTah_R)) (flip := true) hg.1.1 hg.1.2.le).1
          have hPhi_eq : PhiTah_R = X_real (-th_R) (-tTah_R) := by unfold PhiTah_R q_L tTah_R; rw [s_of_lam_one]
          dsimp only [vPG]; rw [hPhi_eq, ← L_real_neg_th_eq_G]; exact hcc
        have hdot_v_zP : dot2 vPG (z - PhiTah_R) ≤ 0 := by
          have hsp : z - PhiTah_R = (z - G_R) - vPG := by dsimp only [vPG]; ring
          rw [hsp, dot2_sub_right, dot2_self, hvPG_norm, one_pow]
          linarith only [dot2_le_norm_of_unit hvPG_norm (z - G_R), hGE.1]
        have hvPG_y : 0 < vPG.im := by
          have hp : (v2Sub PhiTahIv GIv).2.1 > 0 := by decide +kernel
          exact lt_of_lt_of_le (div_pos (by exact_mod_cast hp) hO1) (inVec2_sub inVec2_PhiTah inVec2_G).2.1
        have hid : vPG.im * dot2 (planeVec p) (z - PhiTah_R) =
            (planeVec p).im * dot2 vPG (z - PhiTah_R) + cross2 (planeVec p) vPG * (z.re - PhiTah_R.re) := by
          unfold dot2 cross2; simp only [Complex.sub_re, Complex.sub_im]; ring
        rw [dot2_sub_right] at hid
        have hle : dot2 (planeVec p) z ≤ dot2 (planeVec p) PhiTah_R := by
          nlinarith only [hid, hvPG_y, hu_im, hdot_v_zP, hc_u_PhiG, hlePhi]
        linarith only [hle, hPhi_le]
      · push Not at hlePhi
        by_cases hleQL : z.re ≤ QL_R.re
        ·
          obtain ⟨lam, hlam, hq_re⟩ := intermediate_value_Icc' (by linarith only [lamQL_R_spec.1.2]) hqR320.1
            ⟨by simpa [PhiTah_R] using hlePhi.le, by simpa [QL_R] using hleQL⟩
          have hlam01 : lam ∈ Icc (0 : ℝ) 1 := ⟨by linarith only [hlam.1, lamQL_R_spec.1.1], hlam.2⟩
          have hsp := st_of_lam_spec hlam01
          have hms_mem : -s_of_lam lam ∈ Icc (-th_R) th_R := ⟨by linarith only [hsp.1.2], by linarith only [hsp.1.1]⟩
          have hmt_mem : -t_of_lam lam ∈ Icc (-tau_R) tau_R := ⟨by linarith only [hsp.2.1.2], by linarith only [hsp.2.1.1]⟩
          have hz_im_le : z.im ≤ (q_L lam).im := by
            by_contra hgt; push Not at hgt
            by_cases hLth : ‖z - Lth_R‖ ≤ 1
            ·
              have hq_gt1 : 1 < ‖q_L lam - Lth_R‖ := by
                have hms_lt : -s_of_lam lam < th_R := by linarith only [s_of_lam_nonneg hlam01, th_R_pos]
                have hlt_sq := norm_X_sub_L_gt_one_of_lt hms_mem hmt_mem ⟨by linarith only [th_R_pos], le_refl _⟩ hms_lt
                unfold q_L Lth_R; nlinarith only [hlt_sq, norm_nonneg (X_real (-s_of_lam lam) (-t_of_lam lam) - L_real th_R)]
              have hLth_y : Lth_R.im < (q_L lam).im := Lth_im_lt_X_im hms_mem hmt_mem
              have hsq_lt : ‖z - Lth_R‖ ^ 2 < ‖q_L lam - Lth_R‖ ^ 2 := by nlinarith only [hLth, hq_gt1, norm_nonneg (z - Lth_R)]
              dsimp only at hq_re
              rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
                Complex.sub_re, Complex.sub_im, Complex.sub_re, Complex.sub_im, hq_re] at hsq_lt
              nlinarith only [hsq_lt, hgt, hLth_y]
            · push Not at hLth
              have hbd := regHex_abs_bounds (hOhex hzO)
              obtain ⟨s, hs, t, ht, rfl⟩ := exists_st_of_upper_corner (abs_le.mp hbd.1) ⟨hbdy.2.2.1.le, by linarith only [(abs_le.mp hbd.2).2]⟩ hGE.1 hLth.le hGE.2 hbdy.2.2.2.le
              have hvm := vertical_st_mono hms_mem hmt_mem hs ht hq_re hgt
              have hs_pos : 0 < s_of_lam lam := by
                by_contra hle0; push Not at hle0
                have hnb : dot2 nBase_R (X_real (s_of_lam lam) (t_of_lam lam)) = cBase_R := by
                  rw [← p_lam_eq_X hlam01]
                  have hsp : p_lam lam = Tah_R + (1 - lam) • (X00_R - Tah_R) := by unfold p_lam vXT_R; module
                  rw [hsp, dot2_add_right, dot2_smul_right, dot2_nBase_Tah]
                  have hp : dot2 nBase_R (X00_R - Tah_R) = 0 := Tah_dist_and_perp.2
                  rw [hp]; ring
                have ht_le0 : t_of_lam lam ≤ 0 := by
                  by_contra hgt0; push Not at hgt0
                  have hup := inAH_right_upward_closed ⟨by linarith only [th_R_pos], th_R_pos.le⟩ hsp.1 hsp.2.1 hsp.2.1 hle0 (le_refl _)
                    ((inAH_right_at_zero_iff hsp.2.1).mpr hgt0)
                  rcases hup with hcr | hgt_b
                  · have hsplit : p_lam lam - Lth_R = (1 - lam) • (X00_R - Tah_R) + (Tah_R - Lth_R) := by unfold p_lam vXT_R; module
                    have hcr_X00 : 0 < cross2 vLT_R (X00_R - Tah_R) := by
                      have hp : (v2Cross vLTIv (v2Sub X00Iv TahIv)).1 > 0 := by decide +kernel
                      exact lt_of_lt_of_le (div_pos (by exact_mod_cast hp) hO1) (inIv_v2Cross inVec2_vLT (inVec2_sub inVec2_X00 inVec2_Tah)).1
                    have hcr_nn : 0 ≤ cross2 vLT_R (p_lam lam - Lth_R) := by
                      rw [hsplit]
                      have hlin : cross2 vLT_R ((1 - lam) • (X00_R - Tah_R) + (Tah_R - Lth_R)) =
                          (1 - lam) * cross2 vLT_R (X00_R - Tah_R) + cross2 vLT_R vLT_R := by
                        unfold cross2 vLT_R; simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring
                      rw [hlin, cross2_self, add_zero]; exact mul_nonneg (by linarith only [hlam01.2]) hcr_X00.le
                    rw [← p_lam_eq_X hlam01] at hcr; linarith only [hcr, hcr_nn]
                  · linarith only [hgt_b, hnb]
                have hp_le : (p_lam lam).re ≤ X00_R.re := by
                  rw [p_lam_eq_X hlam01]
                  exact le_trans (X_real_re_mono_s hsp.2.1 hsp.1 ⟨by linarith only [th_R_pos], th_R_pos.le⟩ hle0)
                    ((X_real_re_strictMono_t ⟨by linarith only [th_R_pos], th_R_pos.le⟩).monotoneOn hsp.2.1 ⟨by linarith only [tau_R_pos], tau_R_pos.le⟩ ht_le0)
                have hvxt_re : 0 < vXT_R.re := by
                  have hp : vXTIv.1.1 > 0 := by decide +kernel
                  exact lt_of_lt_of_le (div_pos (by exact_mod_cast hp) hO1) inVec2_vXT.1.1
                have hlam_pos : 0 < lam := by linarith only [hlam.1, lamQL_R_spec.1.1]
                unfold p_lam at hp_le; simp only [Complex.add_re, Complex.smul_re, smul_eq_mul] at hp_le
                nlinarith only [hp_le, hvxt_re, hlam_pos]
              have hAH_mid : inAH_st (-s_of_lam lam) t :=
                (inAH_st_neg_iff_of_lam hms_mem (by linarith only [hs_pos]) ht hlam01 (by ring)).mpr hvm.2
              have hAH_z : inAH_st s t := inAH_st_upward_closed hms_mem hs ht ht hvm.1.le (le_refl t) hAH_mid
              exact hOAH (X_real s t) hzO ⟨s, hs, t, ht, rfl, Or.inl hAH_z⟩
          have hdot_le : dot2 (planeVec p) z ≤ dot2 (planeVec p) (q_L lam) := by
            unfold dot2; rw [← hq_re]; nlinarith only [hz_im_le, hu_im]
          linarith only [hdot_le, hqL_le lam hlam]
        · push Not at hleQL
          by_cases hleQR : z.re ≤ QR_R.re
          ·
            have hns := hO_nStar z hzO
            set θ : ℝ := (z.re - QL_R.re) / (QR_R.re - QL_R.re)
            have hθ : θ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith only [hleQL]) (by linarith only [hQL_lt_QR]),
              (div_le_one (by linarith only [hQL_lt_QR])).mpr (by linarith only [hleQR])⟩
            have hre : z.re = (1 - θ) * QL_R.re + θ * QR_R.re := by dsimp only [θ]; field_simp [(by linarith only [hQL_lt_QR] : QR_R.re - QL_R.re ≠ 0)]; ring
            have him : z.im ≤ (1 - θ) * QL_R.im + θ * QR_R.im := by
              have hline : dot2 nStar_R ((1 - θ) • QL_R + θ • QR_R) = cStar_R := by
                rw [dot2_add_right, dot2_smul_right, dot2_smul_right, lamQL_R_spec.2, dot2_nStar_QR]; ring
              unfold dot2 at hline hns; simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] at hline
              rw [hre] at hns; nlinarith only [hline, hns, hnS_y_pos]
            have hdot : dot2 (planeVec p) z ≤ (1 - θ) * dot2 (planeVec p) QL_R + θ * dot2 (planeVec p) QR_R := by
              unfold dot2; rw [hre]; nlinarith only [him, hu_im]
            nlinarith only [hdot, hQL_le, hQR_le, hθ.1, hθ.2]
          · push Not at hleQR
            by_cases hleTah : z.re ≤ Tah_R.re
            ·
              have hnb := hO_nBase z hzO
              set θ : ℝ := (z.re - QR_R.re) / (Tah_R.re - QR_R.re)
              have hθ : θ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith only [hleQR]) (by linarith only [hQR_lt_Tah]),
                (div_le_one (by linarith only [hQR_lt_Tah])).mpr (by linarith only [hleTah])⟩
              have hre : z.re = (1 - θ) * QR_R.re + θ * Tah_R.re := by dsimp only [θ]; field_simp [(by linarith only [hQR_lt_Tah] : Tah_R.re - QR_R.re ≠ 0)]; ring
              have him : z.im ≤ (1 - θ) * QR_R.im + θ * Tah_R.im := by
                have hline : dot2 nBase_R ((1 - θ) • QR_R + θ • Tah_R) = cBase_R := by
                  rw [dot2_add_right, dot2_smul_right, dot2_smul_right, dot2_nBase_QR, dot2_nBase_Tah]; ring
                unfold dot2 at hline hnb; simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] at hline
                rw [hre] at hnb; nlinarith only [hline, hnb, hnB_y_pos]
              have hdot : dot2 (planeVec p) z ≤ (1 - θ) * dot2 (planeVec p) QR_R + θ * dot2 (planeVec p) Tah_R := by
                unfold dot2; rw [hre]; nlinarith only [him, hu_im]
              nlinarith only [hdot, hQR_le, hTah_le, hθ.1, hθ.2]
            ·
              push Not at hleTah
              have hnb := hO_nBase z hzO
              have hid : nBase_R.im * dot2 (planeVec p) (z - Tah_R) =
                  (planeVec p).im * dot2 nBase_R (z - Tah_R) - cross2 nBase_R (planeVec p) * (z.re - Tah_R.re) := by
                unfold dot2 cross2; simp only [Complex.sub_re, Complex.sub_im]; ring
              rw [dot2_sub_right, dot2_sub_right, dot2_nBase_Tah] at hid
              have hle : dot2 (planeVec p) z ≤ dot2 (planeVec p) Tah_R := by
                nlinarith only [hid, hnB_y_pos, hu_im, hnb, hc_B_u, hleTah]
              linarith only [hle, hTah_le]
  have hne24 : (tag == 24) = false := beq_false_of_ne ht24
  simp only [hne24, Bool.false_eq_true, ↓reduceIte] at hchk

theorem universal_cover_K_poly
    {kTagged : List (Nat × ExactPlane)} {kPlanes : List ExactPlane}
    {panels320 : List GammaLPanelSpec} {evals320 : List (Iv × Vec2Iv × Vec2Iv)}
    (hkPlanes_eq : kPlanes = kTagged.map Prod.snd)
    (hArea : checkKPolyArea 1 1108 1166 kPlanes = true)
    (hTab : ∀ e ∈ ANG_TABLE,
      0 < e.1.2 ∧ inVec2 (unitVec (degToRad e.1.1 e.1.2)) e.2.1 ∧
      (∀ z ∈ exactPolySet S_POLY_PLANES,
        dot2 (unitVec (degToRad e.1.1 e.1.2)) z ≤ (e.2.2.1.1 : ℝ) / (ONE : ℝ) ∧
        dot2 (-unitVec (degToRad e.1.1 e.1.2)) z ≤ (e.2.2.1.2 : ℝ) / (ONE : ℝ)))
    (hS3 : ∀ s t : ℝ, 0 ≤ s → s ≤ th_R → t ∈ Icc (-tau_R) tau_R →
      inAHstar_st s t → inAHstar_st (-s) (-t) →
      ∃ iP iN : Nat, iP < 11 ∧ 11 ≤ iN ∧ iN < 22 ∧
        ∃ stP stN : StripBox, STRIPS_DATA[iP]? = some stP ∧ STRIPS_DATA[iN]? = some stN ∧
          inStripReal stP s t ∧ inStripReal stN (-s) (-t))
    (hFeas : checkFeasiblePairs63 STRIPS_DATA COVERED_PAIRS_63 = true)
    (hS4 : ∀ pr ∈ COVERED_PAIRS_63, ∃ pc : PairCert,
      pc.1 = pr.1 ∧ pc.2.1 = pr.2 ∧
      let segs := pc.2.2.2.2.1;
      -(Int.ofNat segs.1.2) ≤ 2 * segs.1.1 ∧ 2 * segs.2.1.1 ≤ Int.ofNat segs.2.1.2 ∧
      -(Int.ofNat segs.2.2.2.2.1.2) ≤ 2 * segs.2.2.2.2.1.1 ∧ 2 * segs.2.2.2.2.2.1 ≤ Int.ofNat segs.2.2.2.2.2.2 ∧
      checkStage4Pair ANG_TABLE GAMMA_STAR_CHORDS STRIPS_DATA pc = true)
    (hCh : checkGammaStarChords GAMMA_STAR_CHORDS GAMMA_L_PANELS_20 P1_ARC_DEGS P4_ARC_DEGS = true)
    (hdom20 : ∀ ps ∈ GAMMA_L_PANELS_20, panelInDomain ps = true)
    (hsl20 : ∀ ps ∈ GAMMA_L_PANELS_20, (evalGammaLPanel ps).1.1.1 > s5_mStarHi)
    (htile320 : checkGammaLPanelsTiling panels320 = true)
    (hdom320 : ∀ ps ∈ panels320, panelInDomain ps = true)
    (hzip320 : panels320.length = evals320.length ∧
      (panels320.zip evals320).all (fun pr => let r := evalGammaLPanel pr.1; r.2 && decide (r.1 == pr.2)) = true)
    (hsl320 : ∀ ps ∈ panels320, (evalGammaLPanel ps).1.1.1 > s5_mStarHi)
    (hKTagged : ∀ tp ∈ kTagged, checkKPolyTaggedPlane evals320 tp.1 tp.2 = true) :
    lebesgueUniversalCoverConst < ENNReal.ofReal (211023203 / 250000000 : ℝ) ∧
    ∃ K : Set Plane, IsConvexUniversalCover K ∧
      volume K < ENNReal.ofReal (211023203 / 250000000 : ℝ) := by
  have hK_cov : IsConvexUniversalCover (exactPolySet kPlanes) := by
    refine ⟨convex_exactPolySet kPlanes, fun S hS => ?_⟩
    obtain ⟨O, hSO, hO⟩ := exists_orbiform_superset hS
    obtain ⟨g1, hg1⟩ := hO.exists_congruent_in_slantedPal σ_rad
    obtain ⟨g2, hg2_S, hg2_EH⟩ := prop10_avoid_EH (hO.image_isometry g1) hg1
    set O2 := g2 '' (g1 '' O)
    have hO2 : IsOrbiform O2 := (hO.image_isometry g1).image_isometry g2
    have hfin : ∃ g3 : Plane ≃ᵢ Plane, g3 '' O2 ⊆ slantedPal σ_rad ∧
        (∀ z ∈ g3 '' O2, z ∉ E_H) ∧ (∀ z ∈ g3 '' O2, ¬ inAHstar_pt z) := by
      by_cases hA1 : ∃ z ∈ O2, inAHstar_pt z
      · by_cases hA2 : ∃ z ∈ refl60 '' O2, inAHstar_pt z
        · obtain ⟨g3, hg3_S, hg3_EH, hg3_sep⟩ := double_entry_stage3_stage4 hO2 hg2_S hg2_EH hA1 hA2 hTab hS3 hFeas hS4
          exact ⟨g3, hg3_S, hg3_EH, checkGammaStarChords_sound (hO2.image_isometry g3) hCh hdom20 hsl20 hg3_sep⟩
        · push Not at hA2
          have hp9 := prop9_enter_AHstar hO2 hg2_S hA1
          exact ⟨reflIso (Real.pi / 3), hp9.2.2.1, hp9.2.2.2.1, hA2⟩
      · push Not at hA1
        exact ⟨IsometryEquiv.refl Plane,
          by rintro _ ⟨z, hz, rfl⟩; exact hg2_S hz,
          by rintro _ ⟨z, hz, rfl⟩; exact hg2_EH z hz,
          by rintro _ ⟨z, hz, rfl⟩; exact hA1 z hz⟩
    obtain ⟨g3, hg3_S, hg3_EH, hg3_AH⟩ := hfin
    have hsub : g3 '' O2 ⊆ exactPolySet kPlanes := by
      intro z hz p hp
      rw [hkPlanes_eq, List.mem_map] at hp
      obtain ⟨tp, htp_mem, rfl⟩ := hp
      exact checkKPolyTaggedPlane_sound (hO2.image_isometry g3) hg3_S hg3_EH hg3_AH
        htile320 hdom320 hzip320 hsl320 (hKTagged tp htp_mem) hz
    refine ⟨g1.trans (g2.trans g3), ?_⟩
    rintro _ ⟨x, hxS, rfl⟩
    exact hsub ⟨g2 (g1 x), ⟨g1 x, ⟨x, hSO hxS, rfl⟩, rfl⟩, rfl⟩
  exact ⟨lt_of_le_of_lt (lebesgueUniversalCoverConst_le_of_cover hK_cov) (exactPoly_volume_lt hArea),
    exactPolySet kPlanes, hK_cov, exactPoly_volume_lt hArea⟩

end C13b
