module

public import LebesgueCover.PolygonSound
public import LebesgueCover.Stage4Sound
public import LebesgueCover.Shards.Stage12
public import LebesgueCover.Data.SPoly
public import LebesgueCover.Shards.Ang01


@[expose] public section

open Set Real Complex Metric
open scoped ENNReal

namespace C13b


noncomputable def σ_rad : ℝ := degToRad 7747 5000

noncomputable def nBC_R : Plane := unitVec 0
noncomputable def nAB_R : Plane := unitVec (Real.pi / 3)
noncomputable def nFA_R : Plane := unitVec (2 * Real.pi / 3)
noncomputable def nEF_R : Plane := unitVec Real.pi
noncomputable def nDE_R : Plane := unitVec (-2 * Real.pi / 3)
noncomputable def nCD_R : Plane := unitVec (-Real.pi / 3)
noncomputable def nE0_R : Plane := unitVec (-5 * Real.pi / 6)

noncomputable def nC_R : Plane := unitVec (degToRad (-142253) 5000)
noncomputable def nE_R : Plane := unitVec (degToRad (-742253) 5000)
noncomputable def nF_R : Plane := unitVec (degToRad 757747 5000)
noncomputable def nB_R : Plane := unitVec (degToRad 157747 5000)
noncomputable def nDp_R : Plane := unitVec (degToRad (-457747) 5000)
noncomputable def nCp_R : Plane := unitVec (degToRad (-157747) 5000)
noncomputable def nEp_R : Plane := unitVec (degToRad (-757747) 5000)
noncomputable def nFp_R : Plane := unitVec (degToRad 742253 5000)

noncomputable def nStar_R : Plane := ⟨-(12201 : ℝ) / 32201, (29800 : ℝ) / 32201⟩
noncomputable def uAlong_R : Plane := ⟨(29800 : ℝ) / 32201, (12201 : ℝ) / 32201⟩
noncomputable def cStar_R : ℝ := (104381 : ℝ) / 200000

noncomputable def uDC_R : Plane := ⟨Real.sqrt 3 / 2, 1 / 2⟩
noncomputable def uME_R : Plane := ⟨-(Real.sqrt 3 / 2), 1 / 2⟩

noncomputable def A1_R : Plane := ⟨0, 1 / Real.sqrt 3⟩
noncomputable def B1_R : Plane := ⟨1 / 2, 1 / (2 * Real.sqrt 3)⟩
noncomputable def C1_R : Plane := ⟨1 / 2, -(1 / (2 * Real.sqrt 3))⟩
noncomputable def D1_R : Plane := ⟨0, -(1 / Real.sqrt 3)⟩
noncomputable def E1_R : Plane := ⟨-(1 / 2), -(1 / (2 * Real.sqrt 3))⟩
noncomputable def F1_R : Plane := ⟨-(1 / 2), 1 / (2 * Real.sqrt 3)⟩
noncomputable def Mmid_R : Plane := (D1_R + E1_R) / 2

noncomputable def lineInterReal (n1 : Plane) (d1 : ℝ) (n2 : Plane) (d2 : ℝ) : Plane :=
  let det := cross2 n1 n2
  ⟨(d1 * n2.im - d2 * n1.im) / det, (n1.re * d2 - n2.re * d1) / det⟩

lemma lineInterReal_eq {n1 n2 : Plane} {d1 d2 : ℝ} (hdet : cross2 n1 n2 ≠ 0) :
    dot2 n1 (lineInterReal n1 d1 n2 d2) = d1 ∧ dot2 n2 (lineInterReal n1 d1 n2 d2) = d2 := by
  unfold cross2 at hdet
  unfold dot2 lineInterReal cross2
  dsimp only
  constructor <;> (rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hdet]; ring)

lemma lineInterReal_inVec2 {n1 n2 : Plane} {d1 d2 : ℝ} {in1 in2 : Vec2Iv} {id1 id2 : Iv}
    (hn1 : inVec2 n1 in1) (hd1 : inIv d1 id1) (hn2 : inVec2 n2 in2) (hd2 : inIv d2 id2)
    (hok : (lineInterIv in1 id1 in2 id2).2 = true) :
    inVec2 (lineInterReal n1 d1 n2 d2) (lineInterIv in1 id1 in2 id2).1 := by
  have hdet_ne : cross2 n1 n2 ≠ 0 := by
    set detIv := v2Cross in1 in2
    have hnz : ¬ (detIv.1 ≤ 0 && detIv.2 ≥ 0) = true := by
      intro hbad; unfold lineInterIv at hok; simp only [detIv, hbad, ↓reduceIte] at hok; cases hok
    have hdet_iv := inIv_v2Cross hn1 hn2
    have hcases : detIv.1 > 0 ∨ detIv.2 < 0 := by
      have : ¬ (detIv.1 ≤ 0 ∧ detIv.2 ≥ 0) := by simpa using hnz
      omega
    rcases hcases with hp | hn
    · have : (0 : ℝ) < (detIv.1 : ℝ) / (ONE : ℝ) := div_pos (by exact_mod_cast hp) one_pos_R
      linarith only [this, hdet_iv.1]
    · have : (detIv.2 : ℝ) / (ONE : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hn) one_pos_R
      linarith only [this, hdet_iv.2]
  have hlr := lineInterReal_eq (d1 := d1) (d2 := d2) hdet_ne
  exact lineInterIv_sound hn1 hd1 hn2 hd2 hlr.1 hlr.2 hok

noncomputable def circleCircleReal (c1 c2 : Plane) (flipSign : Bool) : Plane :=
  let dx := c2.re - c1.re
  let dy := c2.im - c1.im
  let d2 := dx ^ 2 + dy ^ 2
  let d := Real.sqrt d2
  let h := Real.sqrt (1 - d2 / 4)
  let mx := (c1.re + c2.re) / 2
  let my := (c1.im + c2.im) / 2
  if flipSign then ⟨mx + (h / d) * dy, my - (h / d) * dx⟩
  else ⟨mx - (h / d) * dy, my + (h / d) * dx⟩

lemma circleCircleReal_dist_and_branch {c1 c2 : Plane} {flipSign : Bool}
    (hd2_pos : 0 < ‖c2 - c1‖ ^ 2) (hd2_le : ‖c2 - c1‖ ^ 2 ≤ 4) :
    let p := circleCircleReal c1 c2 flipSign
    ‖p - c1‖ = 1 ∧ ‖p - c2‖ = 1 ∧
    (if flipSign then cross2 (c2 - c1) (p - (c1 + c2) / 2) ≤ 0
     else 0 ≤ cross2 (c2 - c1) (p - (c1 + c2) / 2)) := by
  set dx := c2.re - c1.re; set dy := c2.im - c1.im
  set d2 := dx ^ 2 + dy ^ 2
  have hd2_eq : ‖c2 - c1‖ ^ 2 = d2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; dsimp only [d2, dx, dy]; ring
  rw [hd2_eq] at hd2_pos hd2_le
  set d := Real.sqrt d2; set h := Real.sqrt (1 - d2 / 4)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hd2_pos
  have hd_ne : d ≠ 0 := hd_pos.ne'
  have hd_sq : d ^ 2 = d2 := Real.sq_sqrt hd2_pos.le
  have hh_nn : 0 ≤ h := Real.sqrt_nonneg _
  have hh_sq : h ^ 2 = 1 - d2 / 4 := Real.sq_sqrt (by linarith only [hd2_le])
  have hnorm_eq : ∀ sgn : ℝ, sgn ^ 2 = 1 →
      let p : Plane := ⟨(c1.re + c2.re) / 2 + sgn * (h / d) * dy, (c1.im + c2.im) / 2 - sgn * (h / d) * dx⟩
      ‖p - c1‖ = 1 ∧ ‖p - c2‖ = 1 ∧ cross2 (c2 - c1) (p - (c1 + c2) / 2) = -sgn * (h * d) := by
    intro sgn hsgn
    set p : Plane := ⟨(c1.re + c2.re) / 2 + sgn * (h / d) * dy, (c1.im + c2.im) / 2 - sgn * (h / d) * dx⟩
    have h1 : ‖p - c1‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      dsimp only [p]
      have hx : (c1.re + c2.re) / 2 + sgn * (h / d) * dy - c1.re = dx / 2 + sgn * (h / d) * dy := by dsimp only [dx]; ring
      have hy : (c1.im + c2.im) / 2 - sgn * (h / d) * dx - c1.im = dy / 2 - sgn * (h / d) * dx := by dsimp only [dy]; ring
      rw [hx, hy]
      have hcal : (dx / 2 + sgn * (h / d) * dy) * (dx / 2 + sgn * (h / d) * dy) +
          (dy / 2 - sgn * (h / d) * dx) * (dy / 2 - sgn * (h / d) * dx) =
          d2 / 4 + sgn ^ 2 * (h ^ 2 / d ^ 2) * d2 := by dsimp only [d2]; field_simp [hd_ne]; ring
      rw [hcal, hsgn, hd_sq, hh_sq]; field_simp [hd2_pos.ne']; ring
    have h2 : ‖p - c2‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      dsimp only [p]
      have hx : (c1.re + c2.re) / 2 + sgn * (h / d) * dy - c2.re = -dx / 2 + sgn * (h / d) * dy := by dsimp only [dx]; ring
      have hy : (c1.im + c2.im) / 2 - sgn * (h / d) * dx - c2.im = -dy / 2 - sgn * (h / d) * dx := by dsimp only [dy]; ring
      rw [hx, hy]
      have hcal : (-dx / 2 + sgn * (h / d) * dy) * (-dx / 2 + sgn * (h / d) * dy) +
          (-dy / 2 - sgn * (h / d) * dx) * (-dy / 2 - sgn * (h / d) * dx) =
          d2 / 4 + sgn ^ 2 * (h ^ 2 / d ^ 2) * d2 := by dsimp only [d2]; field_simp [hd_ne]; ring
      rw [hcal, hsgn, hd_sq, hh_sq]; field_simp [hd2_pos.ne']; ring
    have h3 : cross2 (c2 - c1) (p - (c1 + c2) / 2) = -sgn * (h * d) := by
      unfold cross2
      simp only [Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
        Complex.add_re, Complex.add_im, p]
      have : dx * ((c1.im + c2.im) / 2 - sgn * (h / d) * dx - (c1.im + c2.im) / 2) -
          dy * ((c1.re + c2.re) / 2 + sgn * (h / d) * dy - (c1.re + c2.re) / 2) =
          -sgn * (h / d) * d2 := by dsimp only [d2]; ring
      rw [show c2.re - c1.re = dx from rfl, show c2.im - c1.im = dy from rfl, this, ← hd_sq]
      field_simp [hd_ne]
    exact ⟨by nlinarith only [h1, norm_nonneg (p - c1)], by nlinarith only [h2, norm_nonneg (p - c2)], h3⟩
  cases flipSign
  · simp only [circleCircleReal, Bool.false_eq_true, ↓reduceIte]
    have hres := hnorm_eq (-1) (by norm_num)
    have hpeq : (⟨(c1.re + c2.re) / 2 - h / d * dy, (c1.im + c2.im) / 2 + h / d * dx⟩ : Plane) =
        ⟨(c1.re + c2.re) / 2 + (-1) * (h / d) * dy, (c1.im + c2.im) / 2 - (-1) * (h / d) * dx⟩ := by
      apply Complex.ext <;> dsimp only <;> ring
    rw [hpeq]
    exact ⟨hres.1, hres.2.1, by rw [hres.2.2]; nlinarith only [hh_nn, hd_pos]⟩
  · simp only [circleCircleReal, ↓reduceIte]
    have hres := hnorm_eq 1 (by norm_num)
    have hpeq : (⟨(c1.re + c2.re) / 2 + h / d * dy, (c1.im + c2.im) / 2 - h / d * dx⟩ : Plane) =
        ⟨(c1.re + c2.re) / 2 + 1 * (h / d) * dy, (c1.im + c2.im) / 2 - 1 * (h / d) * dx⟩ := by
      apply Complex.ext <;> dsimp only <;> ring
    rw [hpeq]
    exact ⟨hres.1, hres.2.1, by rw [hres.2.2]; nlinarith only [hh_nn, hd_pos]⟩

lemma circleCircleReal_inVec2 {c1 c2 : Plane} {ic1 ic2 : Vec2Iv} {flipSign : Bool}
    (hc1 : inVec2 c1 ic1) (hc2 : inVec2 c2 ic2)
    (hok : (circleCircleUpperIv ic1 ic2 flipSign).2 = true) :
    inVec2 (circleCircleReal c1 c2 flipSign) (circleCircleUpperIv ic1 ic2 flipSign).1 := by
  set dxIv := ivSub ic2.1 ic1.1; set dyIv := ivSub ic2.2 ic1.2
  set d2Iv := ivAdd (ivSq dxIv) (ivSq dyIv)
  set rad2Iv := ivSub ONE_IV (ivDivNat d2Iv 4)
  set dIv := ivSqrt d2Iv
  have hguard : ¬ (d2Iv.1 ≤ 0 || rad2Iv.1 < 0 || dIv.1 ≤ 0) = true := by
    intro hbad; unfold circleCircleUpperIv at hok
    simp only [dxIv, dyIv, d2Iv, rad2Iv, dIv, hbad, ↓reduceIte] at hok; cases hok
  have hguard' : ¬ ((d2Iv.1 ≤ 0 ∨ rad2Iv.1 < 0) ∨ dIv.1 ≤ 0) := by
    simpa [Bool.or_eq_true, decide_eq_true_eq] using hguard
  have hd2_p : 0 < d2Iv.1 := by omega
  have hrad_nn : 0 ≤ rad2Iv.1 := by omega
  have hd2_in : inIv (‖c2 - c1‖ ^ 2) d2Iv := by
    have : ‖c2 - c1‖ ^ 2 = (c2.re - c1.re) ^ 2 + (c2.im - c1.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
    rw [this]; exact inIv_add (inIv_sq (inIv_sub hc2.1 hc1.1)) (inIv_sq (inIv_sub hc2.2 hc1.2))
  have hrad_in : inIv (1 - ‖c2 - c1‖ ^ 2 / ((4 : Nat) : ℝ)) rad2Iv :=
    inIv_sub inIv_one (inIv_divNat hd2_in (by decide : 0 < 4))
  have hd2_pos : 0 < ‖c2 - c1‖ ^ 2 := lt_of_lt_of_le (div_pos (by exact_mod_cast hd2_p) one_pos_R) hd2_in.1
  have hd2_le : ‖c2 - c1‖ ^ 2 ≤ 4 := by
    have h0 : (0 : ℝ) ≤ 1 - ‖c2 - c1‖ ^ 2 / ((4 : Nat) : ℝ) :=
      le_trans (div_nonneg (by exact_mod_cast hrad_nn) one_pos_R.le) hrad_in.1
    push_cast at h0; linarith only [h0]
  have hcc := circleCircleReal_dist_and_branch (flipSign := flipSign) hd2_pos hd2_le
  exact circleCircleUpperIv_sound hc1 hc2 hcc.1 hcc.2.1 hcc.2.2 hok


noncomputable def C3_R : Plane := lineInterReal nBC_R (1 / 2) nC_R (1 / 2)
noncomputable def C2_R : Plane := lineInterReal nCD_R (1 / 2) nC_R (1 / 2)
noncomputable def E3_R : Plane := lineInterReal nDE_R (1 / 2) nE_R (1 / 2)
noncomputable def E2_R : Plane := lineInterReal nEF_R (1 / 2) nE_R (1 / 2)
noncomputable def F3_R : Plane := lineInterReal nEF_R (1 / 2) nF_R (1 / 2)
noncomputable def F2_R : Plane := lineInterReal nFA_R (1 / 2) nF_R (1 / 2)
noncomputable def B3_R : Plane := lineInterReal nAB_R (1 / 2) nB_R (1 / 2)
noncomputable def B2_R : Plane := lineInterReal nBC_R (1 / 2) nB_R (1 / 2)
noncomputable def DpDE_R : Plane := lineInterReal nDE_R (1 / 2) nDp_R (1 / 2)
noncomputable def DpCD_R : Plane := lineInterReal nCD_R (1 / 2) nDp_R (1 / 2)
noncomputable def CpCD_R : Plane := lineInterReal nCD_R (1 / 2) nCp_R (1 / 2)

noncomputable def tG_R : ℝ :=
  let v := D1_R - F3_R
  let b := 2 * dot2 v uDC_R
  let c := dot2 v v - 1
  (-b + Real.sqrt (b ^ 2 - 4 * c)) / 2

noncomputable def G_R : Plane := D1_R + tG_R • uDC_R
noncomputable def K_R : Plane := F3_R + nC_R
noncomputable def I_R : Plane := B3_R + nE_R
noncomputable def H_R : Plane := C3_R + nEF_R
noncomputable def J_R : Plane := circleCircleReal B3_R C3_R true
noncomputable def P_R : Plane := G_R + nFA_R
noncomputable def Q_R : Plane := E3_R + nAB_R
noncomputable def X_R : Plane := circleCircleReal G_R E3_R true
noncomputable def tau_R : ℝ := dot2 (E3_R - Mmid_R) uME_R

noncomputable def L_real (s : ℝ) : Plane :=
  let xL := -(1 / 2 : ℝ) + Real.cos (-(Real.pi / 6) - s)
  ⟨xL, (xL - 1) / Real.sqrt 3⟩

noncomputable def N_real (t : ℝ) : Plane := Mmid_R + t • uME_R

noncomputable def X_real (s t : ℝ) : Plane := circleCircleReal (L_real s) (N_real t) true

noncomputable def th_R : ℝ := Real.pi / 6 - Real.arccos (G_R.re + 1 / 2)

noncomputable def Lth_R : Plane := L_real th_R
noncomputable def X00_R : Plane := X_real 0 0
noncomputable def Xrt_R : Plane := X_real th_R tau_R

noncomputable def Tah_R : Plane :=
  let v := X00_R - Lth_R
  let d2 := dot2 v v
  let k := 1 / d2
  let s := Real.sqrt (d2 - 1) / d2
  ⟨Lth_R.re + (k * v.re + s * v.im), Lth_R.im + (k * v.im - s * v.re)⟩

noncomputable def nBase_R : Plane := Tah_R - Lth_R
noncomputable def cBase_R : ℝ := dot2 nBase_R X00_R
noncomputable def vXT_R : Plane := Tah_R - X00_R
noncomputable def vLT_R : Plane := Tah_R - Lth_R
noncomputable def lamQR_R : ℝ := (cStar_R - dot2 nStar_R X00_R) / dot2 nStar_R vXT_R
noncomputable def QR_R : Plane := X00_R + lamQR_R • vXT_R

noncomputable def R_R : Plane := lineInterReal nF_R (1 / 2) nAB_R 0
noncomputable def S_R : Plane := ⟨1 / 2, R_R.im - Real.sqrt (1 - (1 / 2 - R_R.re) ^ 2)⟩
noncomputable def Told_R : Plane := circleCircleReal S_R B3_R false
noncomputable def U_R : Plane :=
  let uE0p : Plane := ⟨-(1 / 2), Real.sqrt 3 / 2⟩
  let p0 : Plane := (1 / 2 : ℝ) • nE0_R
  let v := p0 - C3_R
  let b := 2 * dot2 v uE0p
  let c := dot2 v v - 1
  let t := (-b + Real.sqrt (b ^ 2 - 4 * c)) / 2
  p0 + t • uE0p
noncomputable def uST_R : Plane := Told_R - S_R
noncomputable def uRS_R : Plane := S_R - R_R


lemma inVec2_nBC : inVec2 nBC_R nBCIv := by
  refine ⟨by simpa [nBC_R, nBCIv, unitVec] using inIv_one, by simpa [nBC_R, nBCIv, unitVec] using inIv_zero⟩

lemma inVec2_nAB : inVec2 nAB_R nABIv := by
  refine ⟨by simpa [nAB_R, nABIv, unitVec, Real.cos_pi_div_three] using inIv_half,
          by simpa [nAB_R, nABIv, unitVec, Real.sin_pi_div_three] using sqrt3_half_in_S3H_IV⟩

lemma inVec2_nFA : inVec2 nFA_R nFAIv := by
  have hc : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  exact ⟨by simpa [nFA_R, nFAIv, unitVec, hc] using inIv_neg inIv_half,
         by simpa [nFA_R, nFAIv, unitVec, hs] using sqrt3_half_in_S3H_IV⟩

lemma inVec2_nEF : inVec2 nEF_R nEFIv := by
  exact ⟨by simpa [nEF_R, nEFIv, unitVec] using inIv_neg inIv_one,
         by simpa [nEF_R, nEFIv, unitVec] using inIv_zero⟩

lemma inVec2_nDE : inVec2 nDE_R nDEIv := by
  have hc : Real.cos (-2 * Real.pi / 3) = -(1 / 2) := by
    rw [show -2 * Real.pi / 3 = -(Real.pi - Real.pi / 3) by ring, Real.cos_neg, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hs : Real.sin (-2 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    rw [show -2 * Real.pi / 3 = -(Real.pi - Real.pi / 3) by ring, Real.sin_neg, Real.sin_pi_sub, Real.sin_pi_div_three]
  exact ⟨by unfold nDE_R nDEIv unitVec; dsimp only; rw [hc]; exact inIv_neg inIv_half,
         by unfold nDE_R nDEIv unitVec; dsimp only; rw [hs]; exact inIv_neg sqrt3_half_in_S3H_IV⟩

lemma inVec2_nCD : inVec2 nCD_R nCDIv := by
  have hc : Real.cos (-Real.pi / 3) = 1 / 2 := by
    rw [show -Real.pi / 3 = -(Real.pi / 3) by ring, Real.cos_neg, Real.cos_pi_div_three]
  have hs : Real.sin (-Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    rw [show -Real.pi / 3 = -(Real.pi / 3) by ring, Real.sin_neg, Real.sin_pi_div_three]
  exact ⟨by simpa [nCD_R, nCDIv, unitVec, hc] using inIv_half,
         by simpa [nCD_R, nCDIv, unitVec, hs] using inIv_neg sqrt3_half_in_S3H_IV⟩

lemma inVec2_nE0 : inVec2 nE0_R nE0Iv := by
  have hc : Real.cos (-5 * Real.pi / 6) = -(Real.sqrt 3 / 2) := by
    rw [show -5 * Real.pi / 6 = -(Real.pi - Real.pi / 6) by ring, Real.cos_neg, Real.cos_pi_sub, Real.cos_pi_div_six]
  have hs : Real.sin (-5 * Real.pi / 6) = -(1 / 2) := by
    rw [show -5 * Real.pi / 6 = -(Real.pi - Real.pi / 6) by ring, Real.sin_neg, Real.sin_pi_sub, Real.sin_pi_div_six]
  exact ⟨by unfold nE0_R nE0Iv unitVec; dsimp only; rw [hc]; exact inIv_neg sqrt3_half_in_S3H_IV,
         by unfold nE0_R nE0Iv unitVec; dsimp only; rw [hs]; exact inIv_neg inIv_half⟩

lemma inVec2_uDC : inVec2 uDC_R uDCIv := ⟨sqrt3_half_in_S3H_IV, inIv_half⟩
lemma inVec2_uME : inVec2 uME_R uMEIv := ⟨inIv_neg sqrt3_half_in_S3H_IV, inIv_half⟩
lemma inVec2_nStar : inVec2 nStar_R NSTAR_IV :=
  ⟨by simpa [nStar_R, NSTAR_IV, NSTAR_X_IV, neg_div] using inIv_rat (-12201) (by decide : 0 < 32201),
   by simpa [nStar_R, NSTAR_IV, NSTAR_Y_IV] using inIv_rat 29800 (by decide : 0 < 32201)⟩
lemma inVec2_uAlong : inVec2 uAlong_R UALONG_IV :=
  ⟨by simpa [uAlong_R, UALONG_IV, NSTAR_Y_IV] using inIv_rat 29800 (by decide : 0 < 32201),
   by simpa [uAlong_R, UALONG_IV, NSTAR_X_IV, neg_div] using inIv_neg (inIv_rat (-12201) (by decide : 0 < 32201))⟩
lemma inIv_cStar : inIv cStar_R CSTAR_IV :=
  by simpa [cStar_R, CSTAR_IV] using inIv_rat 104381 (by decide : 0 < 200000)

lemma inVec2_D1 : inVec2 D1_R D1Iv := ⟨inIv_zero, inIv_neg inv_sqrt3_in_INV_S3_IV⟩
lemma inVec2_E1 : inVec2 E1_R E1Iv := by
  refine ⟨inIv_neg inIv_half, ?_⟩
  unfold E1_R E1Iv; dsimp only
  rw [show -(1 / (2 * Real.sqrt 3)) = -((1 / Real.sqrt 3) / ((2 : Nat) : ℝ)) by push_cast; ring]
  exact inIv_neg (inIv_divNat inv_sqrt3_in_INV_S3_IV (by decide : 0 < 2))
lemma inVec2_F1 : inVec2 F1_R F1Iv := by
  refine ⟨inIv_neg inIv_half, ?_⟩
  unfold F1_R F1Iv; dsimp only
  rw [show 1 / (2 * Real.sqrt 3) = (1 / Real.sqrt 3) / ((2 : Nat) : ℝ) by push_cast; ring]
  exact inIv_divNat inv_sqrt3_in_INV_S3_IV (by decide : 0 < 2)
lemma inVec2_B1 : inVec2 B1_R B1Iv := by
  refine ⟨inIv_half, ?_⟩
  unfold B1_R B1Iv; dsimp only
  rw [show 1 / (2 * Real.sqrt 3) = (1 / Real.sqrt 3) / ((2 : Nat) : ℝ) by push_cast; ring]
  exact inIv_divNat inv_sqrt3_in_INV_S3_IV (by decide : 0 < 2)
lemma inVec2_Mmid : inVec2 Mmid_R MmidIv := by
  constructor
  · simpa [Mmid_R, MmidIv] using inIv_divNat (inIv_add inVec2_D1.1 inVec2_E1.1) (by decide : 0 < 2)
  · simpa [Mmid_R, MmidIv] using inIv_divNat (inIv_add inVec2_D1.2 inVec2_E1.2) (by decide : 0 < 2)

private lemma stage1_ok_deg :
    (ivCosSinDeg (-142253) 5000).2 = true ∧ (ivCosSinDeg (-742253) 5000).2 = true ∧
    (ivCosSinDeg 757747 5000).2 = true ∧ (ivCosSinDeg 157747 5000).2 = true ∧
    (ivCosSinDeg (-457747) 5000).2 = true ∧ (ivCosSinDeg (-157747) 5000).2 = true ∧
    (ivCosSinDeg (-757747) 5000).2 = true ∧ (ivCosSinDeg 742253 5000).2 = true := by
  have h := stage1_ok; unfold checkStage1 at h; simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
         h.1.1.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.1.1.2,
         h.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.2,
         h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2⟩

lemma inVec2_nC : inVec2 nC_R nCIv := inIv_cosSinDeg (-142253) (by decide) stage1_ok_deg.1
lemma inVec2_nE : inVec2 nE_R nEIv := inIv_cosSinDeg (-742253) (by decide) stage1_ok_deg.2.1
lemma inVec2_nF : inVec2 nF_R nFIv := inIv_cosSinDeg 757747 (by decide) stage1_ok_deg.2.2.1
lemma inVec2_nB : inVec2 nB_R nBIv := inIv_cosSinDeg 157747 (by decide) stage1_ok_deg.2.2.2.1
lemma inVec2_nDp : inVec2 nDp_R nDpIv := inIv_cosSinDeg (-457747) (by decide) stage1_ok_deg.2.2.2.2.1
lemma inVec2_nCp : inVec2 nCp_R nCpIv := inIv_cosSinDeg (-157747) (by decide) stage1_ok_deg.2.2.2.2.2.1
lemma inVec2_nEp : inVec2 nEp_R nEpIv := inIv_cosSinDeg (-757747) (by decide) stage1_ok_deg.2.2.2.2.2.2.1
lemma inVec2_nFp : inVec2 nFp_R nFpIv := inIv_cosSinDeg 742253 (by decide) stage1_ok_deg.2.2.2.2.2.2.2

private lemma stage1_ok_inter :
    (lineInterIv nBCIv HALF_IV nCIv HALF_IV).2 = true ∧
    (lineInterIv nCDIv HALF_IV nCIv HALF_IV).2 = true ∧
    (lineInterIv nDEIv HALF_IV nEIv HALF_IV).2 = true ∧
    (lineInterIv nEFIv HALF_IV nEIv HALF_IV).2 = true ∧
    (lineInterIv nEFIv HALF_IV nFIv HALF_IV).2 = true ∧
    (lineInterIv nFAIv HALF_IV nFIv HALF_IV).2 = true ∧
    (lineInterIv nABIv HALF_IV nBIv HALF_IV).2 = true ∧
    (lineInterIv nBCIv HALF_IV nBIv HALF_IV).2 = true ∧
    (lineInterIv nDEIv HALF_IV nDpIv HALF_IV).2 = true ∧
    (lineInterIv nCDIv HALF_IV nDpIv HALF_IV).2 = true ∧
    (lineInterIv nCDIv HALF_IV nCpIv HALF_IV).2 = true ∧
    (lineInterIv nFIv HALF_IV nABIv ZERO_IV).2 = true ∧
    (circleCircleUpperIv B3Iv C3Iv true).2 = true ∧
    (circleCircleUpperIv GIv E3Iv true).2 = true ∧
    (circleCircleUpperIv SIv B3Iv false).2 = true := by
  have h := stage1_ok; unfold checkStage1 at h; simp only [Bool.and_eq_true] at h
  have hi := h.1.1.1.1.1.1.2
  exact ⟨hi.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1,
         hi.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
         hi.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
         hi.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
         hi.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
         hi.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
         hi.1.1.1.1.1.1.1.1.1.1.1.1.2,
         hi.1.1.1.1.1.1.1.1.1.1.1.2,
         hi.1.1.1.1.1.1.1.1.1.1.2,
         hi.1.1.1.1.1.1.1.1.1.2,
         hi.1.1.1.1.1.1.1.1.2,
         hi.1.1.1.1.1.1.1.2,
         hi.1.1.1.1.1.1.2,
         hi.1.1.1.1.1.2,
         hi.1.1.1.1.2⟩

lemma inVec2_C3 : inVec2 C3_R C3Iv := lineInterReal_inVec2 inVec2_nBC inIv_half inVec2_nC inIv_half stage1_ok_inter.1
lemma inVec2_C2 : inVec2 C2_R C2Iv := lineInterReal_inVec2 inVec2_nCD inIv_half inVec2_nC inIv_half stage1_ok_inter.2.1
lemma inVec2_E3 : inVec2 E3_R E3Iv := lineInterReal_inVec2 inVec2_nDE inIv_half inVec2_nE inIv_half stage1_ok_inter.2.2.1
lemma inVec2_E2 : inVec2 E2_R E2Iv := lineInterReal_inVec2 inVec2_nEF inIv_half inVec2_nE inIv_half stage1_ok_inter.2.2.2.1
lemma inVec2_F3 : inVec2 F3_R F3Iv := lineInterReal_inVec2 inVec2_nEF inIv_half inVec2_nF inIv_half stage1_ok_inter.2.2.2.2.1
lemma inVec2_F2 : inVec2 F2_R F2Iv := lineInterReal_inVec2 inVec2_nFA inIv_half inVec2_nF inIv_half stage1_ok_inter.2.2.2.2.2.1
lemma inVec2_B3 : inVec2 B3_R B3Iv := lineInterReal_inVec2 inVec2_nAB inIv_half inVec2_nB inIv_half stage1_ok_inter.2.2.2.2.2.2.1
lemma inVec2_B2 : inVec2 B2_R B2Iv := lineInterReal_inVec2 inVec2_nBC inIv_half inVec2_nB inIv_half stage1_ok_inter.2.2.2.2.2.2.2.1
lemma inVec2_DpDE : inVec2 DpDE_R DpDEIv := lineInterReal_inVec2 inVec2_nDE inIv_half inVec2_nDp inIv_half stage1_ok_inter.2.2.2.2.2.2.2.2.1
lemma inVec2_DpCD : inVec2 DpCD_R DpCDIv := lineInterReal_inVec2 inVec2_nCD inIv_half inVec2_nDp inIv_half stage1_ok_inter.2.2.2.2.2.2.2.2.2.1
lemma inVec2_CpCD : inVec2 CpCD_R CpCDIv := lineInterReal_inVec2 inVec2_nCD inIv_half inVec2_nCp inIv_half stage1_ok_inter.2.2.2.2.2.2.2.2.2.2.1
lemma inVec2_R : inVec2 R_R RIv := lineInterReal_inVec2 inVec2_nF inIv_half inVec2_nAB inIv_zero stage1_ok_inter.2.2.2.2.2.2.2.2.2.2.2.1

private theorem const_rad_checks :
    (let v := v2Sub D1Iv F3Iv
     let b := ivScaleInt (v2Dot v uDCIv) 2
     let c := ivSub (v2Dot v v) ONE_IV
     decide ((ivSub (ivSq b) (ivScaleInt c 4)).1 ≥ 0)) &&
    decide ((v2Dot (v2Sub GIv F3Iv) uDCIv).1 > 0 &&
            (v2Dot (v2Sub GIv F3Iv) (v2Sub F3Iv F2Iv)).1 > 0 &&
            (v2Dot (v2Sub GIv F3Iv) (v2Sub F3Iv F1Iv)).1 > 0) &&
    (let dx := ivSub HALF_IV RIv.1
     decide ((ivSub ONE_IV (ivSq dx)).1 ≥ 0)) &&
    (let uE0p : Vec2Iv := (ivNeg HALF_IV, S3H_IV)
     let p0 := v2Scale HALF_IV nE0Iv
     let v := v2Sub p0 C3Iv
     let b := ivScaleInt (v2Dot v uE0p) 2
     let c := ivSub (v2Dot v v) ONE_IV
     decide ((ivSub (ivSq b) (ivScaleInt c 4)).1 ≥ 0)) &&
    decide ((v2Dot NSTAR_IV vXTIv).2 < 0) = true := by decide +kernel

lemma inIv_tG : inIv tG_R tGIv := by
  have hc := const_rad_checks
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have hv := inVec2_sub inVec2_D1 inVec2_F3
  have hb : inIv (2 * dot2 (D1_R - F3_R) uDC_R) (ivScaleInt (v2Dot (v2Sub D1Iv F3Iv) uDCIv) 2) := by
    simpa [mul_comm] using inIv_scaleInt (inIv_v2Dot hv inVec2_uDC) 2
  have hcc := inIv_sub (inIv_v2Dot hv hv) inIv_one
  have h4c : inIv (4 * (dot2 (D1_R - F3_R) (D1_R - F3_R) - 1))
      (ivScaleInt (ivSub (v2Dot (v2Sub D1Iv F3Iv) (v2Sub D1Iv F3Iv)) ONE_IV) 4) := by
    simpa [mul_comm] using inIv_scaleInt hcc 4
  have hdisc := inIv_sub (inIv_sq hb) h4c
  have hrt := inIv_sqrt hdisc hc.1.1.1.1
  have hdiv := inIv_divNat (inIv_add (inIv_neg hb) hrt) (by decide : 0 < 2)
  simpa [tG_R, tGIv] using hdiv

lemma inVec2_G : inVec2 G_R GIv := by
  unfold G_R GIv
  simpa [Complex.real_smul] using inVec2_add inVec2_D1 (inVec2_scale inIv_tG inVec2_uDC)

lemma inVec2_P : inVec2 P_R PIv := inVec2_add inVec2_G inVec2_nFA
lemma inVec2_Q : inVec2 Q_R QIv := inVec2_add inVec2_E3 inVec2_nAB
lemma inVec2_K : inVec2 K_R KIv := inVec2_add inVec2_F3 inVec2_nC
lemma inVec2_I : inVec2 I_R IIv := inVec2_add inVec2_B3 inVec2_nE
lemma inVec2_H : inVec2 H_R HIv := inVec2_add inVec2_C3 inVec2_nEF
lemma inVec2_J : inVec2 J_R JIv := circleCircleReal_inVec2 inVec2_B3 inVec2_C3 stage1_ok_inter.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma inVec2_X : inVec2 X_R XIv := circleCircleReal_inVec2 inVec2_G inVec2_E3 stage1_ok_inter.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma inIv_tau : inIv tau_R tauIv := inIv_v2Dot (inVec2_sub inVec2_E3 inVec2_Mmid) inVec2_uME

lemma inVec2_S : inVec2 S_R SIv := by
  have hc := const_rad_checks
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have hdx := inIv_sub inIv_half inVec2_R.1
  have hrad := inIv_sub inIv_one (inIv_sq hdx)
  have hrt := inIv_sqrt hrad hc.1.1.2
  exact ⟨inIv_half, inIv_sub inVec2_R.2 hrt⟩

lemma inVec2_Told : inVec2 Told_R ToldIv :=
  circleCircleReal_inVec2 inVec2_S inVec2_B3 stage1_ok_inter.2.2.2.2.2.2.2.2.2.2.2.2.2.2

lemma inVec2_U : inVec2 U_R UIv := by
  have hc := const_rad_checks
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have huE0p : inVec2 (⟨-(1 / 2), Real.sqrt 3 / 2⟩ : Plane) (ivNeg HALF_IV, S3H_IV) :=
    ⟨inIv_neg inIv_half, sqrt3_half_in_S3H_IV⟩
  have hp0 : inVec2 ((1 / 2 : ℝ) • nE0_R) (v2Scale HALF_IV nE0Iv) := by
    simpa [Complex.real_smul] using inVec2_scale inIv_half inVec2_nE0
  have hv := inVec2_sub hp0 inVec2_C3
  have hb : inIv (2 * dot2 ((1 / 2 : ℝ) • nE0_R - C3_R) ⟨-(1 / 2), Real.sqrt 3 / 2⟩)
      (ivScaleInt (v2Dot (v2Sub (v2Scale HALF_IV nE0Iv) C3Iv) (ivNeg HALF_IV, S3H_IV)) 2) := by
    simpa [mul_comm] using inIv_scaleInt (inIv_v2Dot hv huE0p) 2
  have hcc := inIv_sub (inIv_v2Dot hv hv) inIv_one
  have h4c : inIv (4 * (dot2 ((1 / 2 : ℝ) • nE0_R - C3_R) ((1 / 2 : ℝ) • nE0_R - C3_R) - 1))
      (ivScaleInt (ivSub (v2Dot (v2Sub (v2Scale HALF_IV nE0Iv) C3Iv) (v2Sub (v2Scale HALF_IV nE0Iv) C3Iv)) ONE_IV) 4) := by
    simpa [mul_comm] using inIv_scaleInt hcc 4
  have hdisc := inIv_sub (inIv_sq hb) h4c
  have hrt := inIv_sqrt hdisc hc.1.2
  have ht := inIv_divNat (inIv_add (inIv_neg hb) hrt) (by decide : 0 < 2)
  have ht' : inIv ((-2 * dot2 ((1 / 2 : ℝ) • nE0_R - C3_R) ⟨-(1 / 2), Real.sqrt 3 / 2⟩ +
      Real.sqrt ((2 * dot2 ((1 / 2 : ℝ) • nE0_R - C3_R) ⟨-(1 / 2), Real.sqrt 3 / 2⟩) ^ 2 -
        4 * (dot2 ((1 / 2 : ℝ) • nE0_R - C3_R) ((1 / 2 : ℝ) • nE0_R - C3_R) - 1))) / 2)
      (ivDivNat (ivAdd (ivNeg (ivScaleInt (v2Dot (v2Sub (v2Scale HALF_IV nE0Iv) C3Iv) (ivNeg HALF_IV, S3H_IV)) 2))
        (ivSqrt (ivSub (ivSq (ivScaleInt (v2Dot (v2Sub (v2Scale HALF_IV nE0Iv) C3Iv) (ivNeg HALF_IV, S3H_IV)) 2))
          (ivScaleInt (ivSub (v2Dot (v2Sub (v2Scale HALF_IV nE0Iv) C3Iv) (v2Sub (v2Scale HALF_IV nE0Iv) C3Iv)) ONE_IV) 4)))) 2) := by
    simpa [neg_mul] using ht
  unfold U_R UIv
  simpa [Complex.real_smul, neg_mul] using inVec2_add hp0 (inVec2_scale ht' huE0p)

lemma inVec2_uST : inVec2 uST_R uSTIv := inVec2_sub inVec2_Told inVec2_S
lemma inVec2_uRS : inVec2 uRS_R uRSIv := inVec2_sub inVec2_S inVec2_R

lemma G_dist_F3 : ‖G_R - F3_R‖ = 1 := by
  have hc := const_rad_checks; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have hv := inVec2_sub inVec2_D1 inVec2_F3
  have hb : inIv (2 * dot2 (D1_R - F3_R) uDC_R) (ivScaleInt (v2Dot (v2Sub D1Iv F3Iv) uDCIv) 2) := by
    simpa [mul_comm] using inIv_scaleInt (inIv_v2Dot hv inVec2_uDC) 2
  have hcc := inIv_sub (inIv_v2Dot hv hv) inIv_one
  have h4c : inIv (4 * (dot2 (D1_R - F3_R) (D1_R - F3_R) - 1))
      (ivScaleInt (ivSub (v2Dot (v2Sub D1Iv F3Iv) (v2Sub D1Iv F3Iv)) ONE_IV) 4) := by
    simpa [mul_comm] using inIv_scaleInt hcc 4
  have hdisc_in := inIv_sub (inIv_sq hb) h4c
  have hdisc_lo : (0 : ℝ) ≤ ((ivSub (ivSq (ivScaleInt (v2Dot (v2Sub D1Iv F3Iv) uDCIv) 2))
      (ivScaleInt (ivSub (v2Dot (v2Sub D1Iv F3Iv) (v2Sub D1Iv F3Iv)) ONE_IV) 4)).1 : ℝ) / (ONE : ℝ) :=
    div_nonneg (by exact_mod_cast hc.1.1.1.1) one_pos_R.le
  have hdisc_nn : 0 ≤ (2 * dot2 (D1_R - F3_R) uDC_R) ^ 2 - 4 * (dot2 (D1_R - F3_R) (D1_R - F3_R) - 1) :=
    le_trans hdisc_lo hdisc_in.1
  have huDC_norm : ‖uDC_R‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; unfold uDC_R; dsimp only
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith only [hs3]
  have hsq : ‖G_R - F3_R‖ ^ 2 = 1 := by
    have heq : G_R - F3_R = (D1_R - F3_R) + tG_R • uDC_R := by unfold G_R; ring
    rw [heq, norm_add_sq_dot2, dot2_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, huDC_norm, mul_one, ← dot2_self]
    set b := 2 * dot2 (D1_R - F3_R) uDC_R
    set c := dot2 (D1_R - F3_R) (D1_R - F3_R) - 1
    have hrt_sq : Real.sqrt (b ^ 2 - 4 * c) ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt hdisc_nn
    have ht_eq : tG_R = (-b + Real.sqrt (b ^ 2 - 4 * c)) / 2 := rfl
    rw [ht_eq]
    have hquad : ((-b + Real.sqrt (b ^ 2 - 4 * c)) / 2) ^ 2 + b * ((-b + Real.sqrt (b ^ 2 - 4 * c)) / 2) + c = 0 := by
      nlinarith only [hrt_sq]
    dsimp only [b, c] at hquad
    linarith only [hquad]
  nlinarith only [hsq, norm_nonneg (G_R - F3_R)]

lemma inVec2_L_real {s : ℝ} {sIv : Iv} (hs : inIv s sIv) (hok : (L_iv sIv).2 = true) :
    inVec2 (L_real s) (L_iv sIv).1 := by
  unfold L_iv at hok ⊢
  dsimp only at hok ⊢
  have hphi : inIv (-(Real.pi / 6) - s) (ivSub (ivNeg (ivDivNat PI_IV 6)) sIv) :=
    inIv_sub (inIv_neg (inIv_divNat pi_in_PI_IV (by decide : 0 < 6))) hs
  have hcs := inIv_cosSin hphi hok
  have hx : inIv (-(1 / 2 : ℝ) + Real.cos (-(Real.pi / 6) - s)) (ivAdd (ivNeg HALF_IV) (ivCosSin (ivSub (ivNeg (ivDivNat PI_IV 6)) sIv)).1.1) :=
    inIv_add (inIv_neg inIv_half) hcs.1
  have hy : inIv ((-(1 / 2 : ℝ) + Real.cos (-(Real.pi / 6) - s) - 1) / Real.sqrt 3)
      (ivMul (ivSub (ivAdd (ivNeg HALF_IV) (ivCosSin (ivSub (ivNeg (ivDivNat PI_IV 6)) sIv)).1.1) ONE_IV) INV_S3_IV) := by
    rw [div_eq_mul_one_div]
    exact inIv_mul (inIv_sub hx inIv_one) inv_sqrt3_in_INV_S3_IV
  exact ⟨hx, hy⟩

lemma inVec2_N_real {t : ℝ} {tIv : Iv} (ht : inIv t tIv) : inVec2 (N_real t) (N_iv tIv) := by
  unfold N_real N_iv
  simpa [Complex.real_smul] using inVec2_add inVec2_Mmid (inVec2_scale ht inVec2_uME)

lemma inVec2_X_real {s t : ℝ} {sIv tIv : Iv} (hs : inIv s sIv) (ht : inIv t tIv)
    (hok : (X_iv sIv tIv).2 = true) : inVec2 (X_real s t) (X_iv sIv tIv).1 := by
  unfold X_iv at hok ⊢
  dsimp only at hok ⊢
  have hL_ok : (L_iv sIv).2 = true := by
    by_contra h; have hbf := Bool.eq_false_iff.mpr h; simp [hbf] at hok
  simp only [hL_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  exact circleCircleReal_inVec2 (inVec2_L_real hs hL_ok) (inVec2_N_real ht) hok


private lemma tri_dot_le_of_verts {n1 n2 v1 v2 v3 q w : Plane}
    (hdet : cross2 n1 n2 ≠ 0)
    (hv3_1 : dot2 n1 v3 = 1 / 2) (hv3_2 : dot2 n2 v3 = 1 / 2)
    (hv1_2 : dot2 n2 v1 = 1 / 2) (hv2_1 : dot2 n1 v2 = 1 / 2)
    (hv1_pos : 0 < dot2 n1 (v1 - v3)) (hv2_neg : dot2 n2 (v2 - v3) < 0)
    (hq1 : 1 / 2 ≤ dot2 n1 q) (hq2 : dot2 n2 q ≤ 1 / 2)
    (hw1 : dot2 w (v1 - v3) ≤ 0) (hw2 : dot2 w (v2 - v3) ≤ 0) :
    dot2 w q ≤ dot2 w v3 := by
  set α := dot2 n1 (q - v3) / dot2 n1 (v1 - v3)
  set β := dot2 n2 (q - v3) / dot2 n2 (v2 - v3)
  have hα0 : 0 ≤ α := div_nonneg (by rw [dot2_sub_right, hv3_1]; linarith only [hq1]) hv1_pos.le
  have hβ0 : 0 ≤ β := div_nonneg_of_nonpos (by rw [dot2_sub_right, hv3_2]; linarith only [hq2]) hv2_neg.le
  have hbasis : q - v3 = α • (v1 - v3) + β • (v2 - v3) := by
    have hd1 : dot2 n1 (q - v3) = dot2 n1 (α • (v1 - v3) + β • (v2 - v3)) := by
      rw [dot2_add_right, dot2_smul_right, dot2_smul_right,
        show dot2 n1 (v2 - v3) = 0 by rw [dot2_sub_right, hv2_1, hv3_1, sub_self],
        mul_zero, add_zero, div_mul_cancel₀ _ hv1_pos.ne']
    have hd2 : dot2 n2 (q - v3) = dot2 n2 (α • (v1 - v3) + β • (v2 - v3)) := by
      rw [dot2_add_right, dot2_smul_right, dot2_smul_right,
        show dot2 n2 (v1 - v3) = 0 by rw [dot2_sub_right, hv1_2, hv3_2, sub_self],
        mul_zero, zero_add, div_mul_cancel₀ _ hv2_neg.ne]
    set d := (q - v3) - (α • (v1 - v3) + β • (v2 - v3))
    have hz1 : dot2 n1 d = 0 := by rw [dot2_sub_right, hd1, sub_self]
    have hz2 : dot2 n2 d = 0 := by rw [dot2_sub_right, hd2, sub_self]
    unfold dot2 at hz1 hz2
    have hdx : cross2 n1 n2 * d.re = 0 := by unfold cross2; linear_combination n2.im * hz1 - n1.im * hz2
    have hdy : cross2 n1 n2 * d.im = 0 := by unfold cross2; linear_combination -n2.re * hz1 + n1.re * hz2
    have hd0 : d = 0 := Complex.ext ((mul_eq_zero.mp hdx).resolve_left hdet) ((mul_eq_zero.mp hdy).resolve_left hdet)
    linear_combination hd0
  have hsub : dot2 w q - dot2 w v3 = α * dot2 w (v1 - v3) + β * dot2 w (v2 - v3) := by
    rw [← dot2_sub_right, hbasis, dot2_add_right, dot2_smul_right, dot2_smul_right]
  linarith only [hsub, mul_nonpos_of_nonneg_of_nonpos hα0 hw1, mul_nonpos_of_nonneg_of_nonpos hβ0 hw2]

private lemma sprague_F_tri_geom :
    cross2 nF_R nEF_R ≠ 0 ∧
    dot2 nF_R F3_R = 1 / 2 ∧ dot2 nEF_R F3_R = 1 / 2 ∧
    dot2 nEF_R F1_R = 1 / 2 ∧ dot2 nF_R F2_R = 1 / 2 ∧
    0 < dot2 nF_R (F1_R - F3_R) ∧ dot2 nEF_R (F2_R - F3_R) < 0 := by
  have hO1 := one_pos_R
  have hdet_pos : 0 < cross2 nF_R nEF_R := by
    have hp : (v2Cross nFIv nEFIv).1 > 0 := by decide +kernel
    have hR : (0 : ℝ) < ((v2Cross nFIv nEFIv).1 : ℝ) / (ONE : ℝ) := div_pos (by exact_mod_cast hp) hO1
    linarith only [(inIv_v2Cross inVec2_nF inVec2_nEF).1, hR]
  have hF3_eq : dot2 nEF_R F3_R = 1 / 2 ∧ dot2 nF_R F3_R = 1 / 2 := by
    apply lineInterReal_eq
    have hp : (v2Cross nEFIv nFIv).2 < 0 := by decide +kernel
    have hR : ((v2Cross nEFIv nFIv).2 : ℝ) / (ONE : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hp) hO1
    linarith only [(inIv_v2Cross inVec2_nEF inVec2_nF).2, hR]
  have hF2_eq : dot2 nFA_R F2_R = 1 / 2 ∧ dot2 nF_R F2_R = 1 / 2 := by
    apply lineInterReal_eq
    have hp : (v2Cross nFAIv nFIv).1 > 0 := by decide +kernel
    have hR : (0 : ℝ) < ((v2Cross nFAIv nFIv).1 : ℝ) / (ONE : ℝ) := div_pos (by exact_mod_cast hp) hO1
    linarith only [(inIv_v2Cross inVec2_nFA inVec2_nF).1, hR]
  have hF1_EF : dot2 nEF_R F1_R = 1 / 2 := by unfold dot2 nEF_R F1_R unitVec; simp
  have hF1_F : 0 < dot2 nF_R (F1_R - F3_R) := by
    have hp : (v2Dot nFIv (v2Sub F1Iv F3Iv)).1 > 0 := by decide +kernel
    have hR : (0 : ℝ) < ((v2Dot nFIv (v2Sub F1Iv F3Iv)).1 : ℝ) / (ONE : ℝ) := div_pos (by exact_mod_cast hp) hO1
    linarith only [(inIv_v2Dot inVec2_nF (inVec2_sub inVec2_F1 inVec2_F3)).1, hR]
  have hF2_EF : dot2 nEF_R (F2_R - F3_R) < 0 := by
    have hn : (v2Dot nEFIv (v2Sub F2Iv F3Iv)).2 < 0 := by decide +kernel
    have hR : ((v2Dot nEFIv (v2Sub F2Iv F3Iv)).2 : ℝ) / (ONE : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hn) hO1
    linarith only [(inIv_v2Dot inVec2_nEF (inVec2_sub inVec2_F2 inVec2_F3)).2, hR]
  exact ⟨hdet_pos.ne', hF3_eq.2, hF3_eq.1, hF1_EF, hF2_eq.2, hF1_F, hF2_EF⟩

private lemma sprague_B_tri_geom :
    cross2 nB_R nAB_R ≠ 0 ∧
    dot2 nB_R B3_R = 1 / 2 ∧ dot2 nAB_R B3_R = 1 / 2 ∧
    dot2 nAB_R B1_R = 1 / 2 ∧ dot2 nB_R B2_R = 1 / 2 ∧
    0 < dot2 nB_R (B1_R - B3_R) ∧ dot2 nAB_R (B2_R - B3_R) < 0 := by
  have hO1 := one_pos_R
  have hdet_pos : 0 < cross2 nB_R nAB_R := by
    have hp : (v2Cross nBIv nABIv).1 > 0 := by decide +kernel
    have hR : (0 : ℝ) < ((v2Cross nBIv nABIv).1 : ℝ) / (ONE : ℝ) := div_pos (by exact_mod_cast hp) hO1
    linarith only [(inIv_v2Cross inVec2_nB inVec2_nAB).1, hR]
  have hB3_eq : dot2 nAB_R B3_R = 1 / 2 ∧ dot2 nB_R B3_R = 1 / 2 := by
    apply lineInterReal_eq
    have hp : (v2Cross nABIv nBIv).2 < 0 := by decide +kernel
    have hR : ((v2Cross nABIv nBIv).2 : ℝ) / (ONE : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hp) hO1
    linarith only [(inIv_v2Cross inVec2_nAB inVec2_nB).2, hR]
  have hB2_eq : dot2 nBC_R B2_R = 1 / 2 ∧ dot2 nB_R B2_R = 1 / 2 := by
    apply lineInterReal_eq
    have hp : (v2Cross nBCIv nBIv).1 > 0 := by decide +kernel
    have hR : (0 : ℝ) < ((v2Cross nBCIv nBIv).1 : ℝ) / (ONE : ℝ) := div_pos (by exact_mod_cast hp) hO1
    linarith only [(inIv_v2Cross inVec2_nBC inVec2_nB).1, hR]
  have hB1_AB : dot2 nAB_R B1_R = 1 / 2 := by
    unfold dot2 nAB_R B1_R unitVec; rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
    have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hs3]; ring
  have hB1_B : 0 < dot2 nB_R (B1_R - B3_R) := by
    have hp : (v2Dot nBIv (v2Sub B1Iv B3Iv)).1 > 0 := by decide +kernel
    have hR : (0 : ℝ) < ((v2Dot nBIv (v2Sub B1Iv B3Iv)).1 : ℝ) / (ONE : ℝ) := div_pos (by exact_mod_cast hp) hO1
    linarith only [(inIv_v2Dot inVec2_nB (inVec2_sub inVec2_B1 inVec2_B3)).1, hR]
  have hB2_AB : dot2 nAB_R (B2_R - B3_R) < 0 := by
    have hn : (v2Dot nABIv (v2Sub B2Iv B3Iv)).2 < 0 := by decide +kernel
    have hR : ((v2Dot nABIv (v2Sub B2Iv B3Iv)).2 : ℝ) / (ONE : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hn) hO1
    linarith only [(inIv_v2Dot inVec2_nAB (inVec2_sub inVec2_B2 inVec2_B3)).2, hR]
  exact ⟨hdet_pos.ne', hB3_eq.2, hB3_eq.1, hB1_AB, hB2_eq.2, hB1_B, hB2_AB⟩

theorem IsOrbiform.subset_S_poly {O : Set Plane} (hO : IsOrbiform O)
    (hOP : O ⊆ slantedPal σ_rad) : O ⊆ exactPolySet S_POLY_PLANES := by
  have hO1 := one_pos_R
  have hOhex : O ⊆ regHex := fun z hz => (hOP hz).1
  have hreg_bounds : ∀ z ∈ regHex, |z.re| ≤ 1 / 2 ∧ |z.im| ≤ 3 / 5 := by
    intro z hz
    have hnorm := regHex_norm_le hz
    have hs3 : (5 / 3 : ℝ) < Real.sqrt 3 := by
      have : (5 / 3 : ℝ) ^ 2 < 3 := by norm_num
      have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith only [this, hsq, Real.sqrt_nonneg 3]
    have him : |z.im| ≤ 3 / 5 := by
      have h1 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
      have h2 : 1 / Real.sqrt 3 ≤ 3 / 5 := by
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
        linarith only [hs3]
      linarith only [h1, hnorm, h2]
    have hre : |z.re| ≤ 1 / 2 := by
      rw [abs_le]
      have h0 : z.re ≤ 1 / 2 := by simpa [dot2, unitVec] using hz.1
      have h3 : -z.re ≤ 1 / 2 := by simpa [dot2, unitVec] using hz.2.2.2.1
      exact ⟨by linarith only [h3], h0⟩
    exact ⟨hre, him⟩
  have hC_cut : ∀ z ∈ O, dot2 nC_R z ≤ 1 / 2 := by
    intro z hz
    have heq : degToRad (-142253) 5000 = -Real.pi / 6 + σ_rad := by unfold σ_rad degToRad; ring
    have h := (hOP hz).2.1
    simpa [nC_R, heq] using h
  have hE_cut : ∀ z ∈ O, dot2 nE_R z ≤ 1 / 2 := by
    intro z hz
    have heq : degToRad (-742253) 5000 = -5 * Real.pi / 6 + σ_rad := by unfold σ_rad degToRad; ring
    have h := (hOP hz).2.2
    simpa [nE_R, heq] using h
  have hex_qF : ∃ q ∈ O, dot2 nEF_R q ≤ 1 / 2 ∧ dot2 nFA_R q ≤ 1 / 2 ∧ 1 / 2 ≤ dot2 nF_R q := by
    have hnF_eq : nF_R = -nC_R := by
      unfold nF_R nC_R
      have : degToRad 757747 5000 = degToRad (-142253) 5000 + Real.pi := by unfold degToRad; ring
      rw [this, unitVec_add_pi]
    obtain ⟨q, hqO, hqeq, _⟩ := hO.exists_support_point nF_R
    have hcw : supportFn O nC_R + supportFn O (-nC_R) = 1 :=
      hO.constant_width (norm_unitVec (degToRad (-142253) 5000))
    have hC_le : supportFn O nC_R ≤ 1 / 2 := (hO.supportFn_le_iff nC_R (1 / 2)).mpr hC_cut
    have hF_ge : 1 / 2 ≤ dot2 nF_R q := by rw [hqeq, hnF_eq]; linarith only [hcw, hC_le]
    exact ⟨q, hqO, (hOhex hqO).2.2.2.1, (hOhex hqO).2.2.1, hF_ge⟩
  have hex_qB : ∃ q ∈ O, dot2 nAB_R q ≤ 1 / 2 ∧ dot2 nBC_R q ≤ 1 / 2 ∧ 1 / 2 ≤ dot2 nB_R q := by
    have hnB_eq : nB_R = -nE_R := by
      unfold nB_R nE_R
      have : degToRad 157747 5000 = degToRad (-742253) 5000 + Real.pi := by unfold degToRad; ring
      rw [this, unitVec_add_pi]
    obtain ⟨q, hqO, hqeq, _⟩ := hO.exists_support_point nB_R
    have hcw : supportFn O nE_R + supportFn O (-nE_R) = 1 :=
      hO.constant_width (norm_unitVec (degToRad (-742253) 5000))
    have hE_le : supportFn O nE_R ≤ 1 / 2 := (hO.supportFn_le_iff nE_R (1 / 2)).mpr hE_cut
    have hB_ge : 1 / 2 ≤ dot2 nB_R q := by rw [hqeq, hnB_eq]; linarith only [hcw, hE_le]
    exact ⟨q, hqO, (hOhex hqO).2.1, (hOhex hqO).1, hB_ge⟩
  have hex_qC : ∃ q ∈ O, q.re = 1 / 2 ∧ C3_R.im ≤ q.im := by
    obtain ⟨q, hqO, hqeq, _⟩ := hO.exists_support_point nBC_R
    have hcw : supportFn O nBC_R + supportFn O (-nBC_R) = 1 :=
      hO.constant_width (norm_unitVec 0)
    have hBC_le : supportFn O nBC_R ≤ 1 / 2 := (hO.supportFn_le_iff _ _).mpr fun x hx => (hOhex hx).1
    have hEF_le : supportFn O (-nBC_R) ≤ 1 / 2 := by
      have : -nBC_R = nEF_R := by unfold nBC_R nEF_R; rw [← unitVec_add_pi 0, zero_add]
      rw [this]; exact (hO.supportFn_le_iff _ _).mpr fun x hx => (hOhex hx).2.2.2.1
    have hqre : q.re = 1 / 2 := by
      have : dot2 nBC_R q = 1 / 2 := by rw [hqeq]; linarith only [hcw, hBC_le, hEF_le]
      simpa [dot2, nBC_R, unitVec] using this
    have hC3_eq : dot2 nBC_R C3_R = 1 / 2 ∧ dot2 nC_R C3_R = 1 / 2 := by
      apply lineInterReal_eq
      have hcr := inIv_v2Cross inVec2_nBC inVec2_nC
      have hneg : (v2Cross nBCIv nCIv).2 < 0 := by decide +kernel
      have : ((v2Cross nBCIv nCIv).2 : ℝ) / (ONE : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hneg) hO1
      linarith only [hcr.2, this]
    have hC3_re : C3_R.re = 1 / 2 := by simpa [dot2, nBC_R, unitVec] using hC3_eq.1
    have hnC_im_neg : nC_R.im < 0 := by
      have hneg : nCIv.2.2 < 0 := by decide +kernel
      have : (nCIv.2.2 : ℝ) / (ONE : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hneg) hO1
      linarith only [inVec2_nC.2.2, this]
    have hq_le : dot2 nC_R q ≤ dot2 nC_R C3_R := by rw [hC3_eq.2]; exact hC_cut q hqO
    have hdiff : nC_R.im * (q.im - C3_R.im) ≤ 0 := by
      unfold dot2 at hq_le; rw [hqre, hC3_re] at hq_le; linarith only [hq_le]
    exact ⟨q, hqO, hqre, by nlinarith only [hnC_im_neg, hdiff]⟩
  have hex_qE : ∃ q ∈ O, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ q = (1 - t) • E3_R + t • D1_R := by
    obtain ⟨q, hqO, hqeq, _⟩ := hO.exists_support_point nDE_R
    have hcw : supportFn O nDE_R + supportFn O (-nDE_R) = 1 :=
      hO.constant_width (norm_unitVec (-2 * Real.pi / 3))
    have hDE_le : supportFn O nDE_R ≤ 1 / 2 := (hO.supportFn_le_iff _ _).mpr fun x hx => (hOhex hx).2.2.2.2.1
    have hAB_le : supportFn O (-nDE_R) ≤ 1 / 2 := by
      have : -nDE_R = nAB_R := by
        unfold nDE_R nAB_R
        rw [← unitVec_add_pi (-2 * Real.pi / 3), show -2 * Real.pi / 3 + Real.pi = Real.pi / 3 by ring]
      rw [this]; exact (hO.supportFn_le_iff _ _).mpr fun x hx => (hOhex hx).2.1
    have hqDE : dot2 nDE_R q = 1 / 2 := by rw [hqeq]; linarith only [hcw, hDE_le, hAB_le]
    have hqCD : dot2 nCD_R q ≤ 1 / 2 := (hOhex hqO).2.2.2.2.2
    have hqE : dot2 nE_R q ≤ 1 / 2 := hE_cut q hqO
    have hE3_eq : dot2 nDE_R E3_R = 1 / 2 ∧ dot2 nE_R E3_R = 1 / 2 := by
      apply lineInterReal_eq
      have hcr := inIv_v2Cross inVec2_nDE inVec2_nE
      have hneg : (v2Cross nDEIv nEIv).2 < 0 := by decide +kernel
      have : ((v2Cross nDEIv nEIv).2 : ℝ) / (ONE : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hneg) hO1
      linarith only [hcr.2, this]
    have hD1_DE : dot2 nDE_R D1_R = 1 / 2 := by
      unfold dot2 nDE_R D1_R unitVec
      rw [show -2 * Real.pi / 3 = -(Real.pi - Real.pi / 3) by ring, Real.sin_neg, Real.sin_pi_sub, Real.sin_pi_div_three]
      have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hs3]; ring
    have hD1_CD : dot2 nCD_R D1_R = 1 / 2 := by
      unfold dot2 nCD_R D1_R unitVec
      rw [show -Real.pi / 3 = -(Real.pi / 3) by ring, Real.sin_neg, Real.sin_pi_div_three]
      have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hs3]; ring
    have hE3_re_lt : E3_R.re < D1_R.re := by
      have h : E3Iv.1.2 < D1Iv.1.1 := by decide +kernel
      have hR : (E3Iv.1.2 : ℝ) / (ONE : ℝ) < (D1Iv.1.1 : ℝ) / (ONE : ℝ) := by
        rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast h
      linarith only [inVec2_E3.1.2, inVec2_D1.1.1, hR]
    set t : ℝ := (q.re - E3_R.re) / (D1_R.re - E3_R.re)
    have hden_pos : 0 < D1_R.re - E3_R.re := by linarith only [hE3_re_lt]
    have hnDE_im_ne : nDE_R.im ≠ 0 := by
      have hneg : nDEIv.2.2 < 0 := by decide +kernel
      have : (nDEIv.2.2 : ℝ) / (ONE : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hneg) hO1
      linarith only [inVec2_nDE.2.2, this]
    have hq_eq : q = (1 - t) • E3_R + t • D1_R := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, t]; field_simp [hden_pos.ne']; ring
      · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
        have h1 : nDE_R.re * (q.re - E3_R.re) + nDE_R.im * (q.im - E3_R.im) = 0 := by
          unfold dot2 at hqDE hE3_eq; linarith only [hqDE, hE3_eq.1]
        have h2 : nDE_R.re * (D1_R.re - E3_R.re) + nDE_R.im * (D1_R.im - E3_R.im) = 0 := by
          unfold dot2 at hD1_DE hE3_eq; linarith only [hD1_DE, hE3_eq.1]
        have h3 : nDE_R.im * (q.im - ((1 - t) * E3_R.im + t * D1_R.im)) = 0 := by
          have : q.re - E3_R.re = t * (D1_R.re - E3_R.re) := by dsimp only [t]; field_simp [hden_pos.ne']
          linear_combination h1 - t * h2 - nDE_R.re * this
        have h4 : q.im - ((1 - t) * E3_R.im + t * D1_R.im) = 0 := (mul_eq_zero.mp h3).resolve_left hnDE_im_ne
        linarith only [h4]
    have ht_le1 : t ≤ 1 := by
      have h1 : dot2 nCD_R (D1_R - E3_R) > 0 := by
        have hp : (v2Dot nCDIv (v2Sub D1Iv E3Iv)).1 > 0 := by decide +kernel
        have hR : (0 : ℝ) < ((v2Dot nCDIv (v2Sub D1Iv E3Iv)).1 : ℝ) / (ONE : ℝ) := div_pos (by exact_mod_cast hp) hO1
        linarith only [(inIv_v2Dot inVec2_nCD (inVec2_sub inVec2_D1 inVec2_E3)).1, hR]
      have h2 : dot2 nCD_R q = dot2 nCD_R D1_R + (t - 1) * dot2 nCD_R (D1_R - E3_R) := by
        rw [hq_eq, dot2_add_right, dot2_smul_right, dot2_smul_right, dot2_sub_right]; ring
      rw [hD1_CD] at h2; nlinarith only [hqCD, h1, h2]
    have ht_ge0 : 0 ≤ t := by
      have h1 : dot2 nE_R (D1_R - E3_R) < 0 := by
        have hn : (v2Dot nEIv (v2Sub D1Iv E3Iv)).2 < 0 := by decide +kernel
        have hR : ((v2Dot nEIv (v2Sub D1Iv E3Iv)).2 : ℝ) / (ONE : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hn) hO1
        linarith only [(inIv_v2Dot inVec2_nE (inVec2_sub inVec2_D1 inVec2_E3)).2, hR]
      have h2 : dot2 nE_R q = dot2 nE_R E3_R + t * dot2 nE_R (D1_R - E3_R) := by
        rw [hq_eq, dot2_add_right, dot2_smul_right, dot2_smul_right, dot2_sub_right]; ring
      rw [hE3_eq.2] at h2; nlinarith only [hqE, h1, h2]
    exact ⟨q, hqO, t, ht_ge0, ht_le1, hq_eq⟩
  have hex_qG : ∃ q ∈ O, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ q = (1 - t) • G_R + t • D1_R := by
    obtain ⟨q, hqO, hqeq, _⟩ := hO.exists_support_point nCD_R
    have hcw : supportFn O nCD_R + supportFn O (-nCD_R) = 1 :=
      hO.constant_width (norm_unitVec (-Real.pi / 3))
    have hCD_le : supportFn O nCD_R ≤ 1 / 2 := (hO.supportFn_le_iff _ _).mpr fun x hx => (hOhex hx).2.2.2.2.2
    have hFA_le : supportFn O (-nCD_R) ≤ 1 / 2 := by
      have : -nCD_R = nFA_R := by
        unfold nCD_R nFA_R
        rw [← unitVec_add_pi (-Real.pi / 3), show -Real.pi / 3 + Real.pi = 2 * Real.pi / 3 by ring]
      rw [this]; exact (hO.supportFn_le_iff _ _).mpr fun x hx => (hOhex hx).2.2.1
    have hqCD : dot2 nCD_R q = 1 / 2 := by rw [hqeq]; linarith only [hcw, hCD_le, hFA_le]
    have hqDE : dot2 nDE_R q ≤ 1 / 2 := (hOhex hqO).2.2.2.2.1
    have hD1_CD : dot2 nCD_R D1_R = 1 / 2 := by
      unfold dot2 nCD_R D1_R unitVec
      rw [show -Real.pi / 3 = -(Real.pi / 3) by ring, Real.sin_neg, Real.sin_pi_div_three]
      have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hs3]; ring
    have hD1_DE : dot2 nDE_R D1_R = 1 / 2 := by
      unfold dot2 nDE_R D1_R unitVec
      rw [show -2 * Real.pi / 3 = -(Real.pi - Real.pi / 3) by ring, Real.sin_neg, Real.sin_pi_sub, Real.sin_pi_div_three]
      have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hs3]; ring
    have huDC_CD : dot2 nCD_R uDC_R = 0 := by
      unfold dot2 nCD_R uDC_R unitVec
      rw [show -Real.pi / 3 = -(Real.pi / 3) by ring, Real.cos_neg, Real.sin_neg,
        Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
    have hG_CD : dot2 nCD_R G_R = 1 / 2 := by
      unfold G_R; rw [dot2_add_right, dot2_smul_right, hD1_CD, huDC_CD]; ring
    set s : ℝ := dot2 (q - D1_R) uDC_R
    have hq_ray : q = D1_R + s • uDC_R := by
      have hperp : dot2 nCD_R (q - D1_R) = 0 := by rw [dot2_sub_right, hqCD, hD1_CD, sub_self]
      have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hc : Real.cos (-Real.pi / 3) = 1 / 2 := by rw [show -Real.pi / 3 = -(Real.pi / 3) by ring, Real.cos_neg, Real.cos_pi_div_three]
      have hsi : Real.sin (-Real.pi / 3) = -(Real.sqrt 3 / 2) := by rw [show -Real.pi / 3 = -(Real.pi / 3) by ring, Real.sin_neg, Real.sin_pi_div_three]
      unfold dot2 nCD_R unitVec at hperp; rw [hc, hsi] at hperp
      simp only [Complex.sub_re, Complex.sub_im] at hperp
      apply Complex.ext
      · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, s, dot2, uDC_R, Complex.sub_re, Complex.sub_im]
        linear_combination (1 / 2) * hperp - ((q.re - D1_R.re) / 4) * hs3
      · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, s, dot2, uDC_R, Complex.sub_re, Complex.sub_im]
        linear_combination (-(Real.sqrt 3 / 2)) * hperp - ((q.im - D1_R.im) / 4) * hs3
    have hs_nn : 0 ≤ s := by
      have hdot : dot2 nDE_R uDC_R < 0 := by
        have hn : (v2Dot nDEIv uDCIv).2 < 0 := by decide +kernel
        have hR : ((v2Dot nDEIv uDCIv).2 : ℝ) / (ONE : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hn) hO1
        linarith only [(inIv_v2Dot inVec2_nDE inVec2_uDC).2, hR]
      have : dot2 nDE_R q = 1 / 2 + s * dot2 nDE_R uDC_R := by
        rw [hq_ray, dot2_add_right, dot2_smul_right, hD1_DE]
      nlinarith only [hqDE, hdot, this]
    have hs_le : s ≤ tG_R := by
      by_contra hgt
      push Not at hgt
      obtain ⟨qF, hqFO, hqF_EF, _, hqF_F⟩ := hex_qF
      have hc := const_rad_checks; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hGF_uDC : 0 < dot2 (G_R - F3_R) uDC_R :=
        lt_of_lt_of_le (div_pos (by exact_mod_cast hc.1.1.1.2.1.1) hO1)
          (inIv_v2Dot (inVec2_sub inVec2_G inVec2_F3) inVec2_uDC).1
      have hGF_F2 : 0 < dot2 (G_R - F3_R) (F3_R - F2_R) :=
        lt_of_lt_of_le (div_pos (by exact_mod_cast hc.1.1.1.2.1.2) hO1)
          (inIv_v2Dot (inVec2_sub inVec2_G inVec2_F3) (inVec2_sub inVec2_F3 inVec2_F2)).1
      have hGF_F1 : 0 < dot2 (G_R - F3_R) (F3_R - F1_R) :=
        lt_of_lt_of_le (div_pos (by exact_mod_cast hc.1.1.1.2.2) hO1)
          (inIv_v2Dot (inVec2_sub inVec2_G inVec2_F3) (inVec2_sub inVec2_F3 inVec2_F1)).1
      have hFG := sprague_F_tri_geom
      have hle_qF : dot2 (G_R - F3_R) qF ≤ dot2 (G_R - F3_R) F3_R :=
        tri_dot_le_of_verts hFG.1 hFG.2.1 hFG.2.2.1 hFG.2.2.2.1 hFG.2.2.2.2.1
          hFG.2.2.2.2.2.1 hFG.2.2.2.2.2.2 hqF_F hqF_EF
          (by rw [show F1_R - F3_R = -(F3_R - F1_R) by ring, dot2_neg_right]; linarith only [hGF_F1])
          (by rw [show F2_R - F3_R = -(F3_R - F2_R) by ring, dot2_neg_right]; linarith only [hGF_F2])
      have hdot_gt1 : 1 < dot2 (G_R - F3_R) (q - qF) := by
        have hdecomp : q - qF = (G_R - F3_R) + (s - tG_R) • uDC_R + (F3_R - qF) := by
          rw [hq_ray]; unfold G_R; simp only [sub_smul]; abel
        rw [hdecomp, dot2_add_right, dot2_add_right, dot2_smul_right, dot2_self, G_dist_F3, one_pow]
        have h1 : 0 < (s - tG_R) * dot2 (G_R - F3_R) uDC_R := mul_pos (by linarith only [hgt]) hGF_uDC
        have h2 : 0 ≤ dot2 (G_R - F3_R) (F3_R - qF) := by rw [dot2_sub_right]; linarith only [hle_qF]
        linarith only [h1, h2]
      have hdist_le1 : ‖q - qF‖ ≤ 1 := by simpa [Complex.dist_eq] using hO.2.1 q hqO qF hqFO
      have hcs := dot2_le_norm_of_unit G_dist_F3 (q - qF)
      linarith only [hdot_gt1, hcs, hdist_le1]
    have htG_pos : 0 < tG_R := by
      have hp : tGIv.1 > 0 := by decide +kernel
      have hR : (0 : ℝ) < (tGIv.1 : ℝ) / (ONE : ℝ) := div_pos (by exact_mod_cast hp) hO1
      linarith only [inIv_tG.1, hR]
    set t : ℝ := 1 - s / tG_R
    refine ⟨q, hqO, t, by dsimp only [t]; rw [sub_nonneg, div_le_one htG_pos]; exact hs_le,
            by dsimp only [t]; linarith only [div_nonneg hs_nn htG_pos.le], ?_⟩
    rw [hq_ray]; unfold G_R
    have : 1 - t = s / tG_R := by dsimp only [t]; ring
    rw [this, smul_add, smul_smul, div_mul_cancel₀ _ htG_pos.ne']
    have : (1 - t) • D1_R + t • D1_R = D1_R := by rw [← add_smul, sub_add_cancel, one_smul]
    calc D1_R + s • uDC_R = ((1 - t) • D1_R + t • D1_R) + s • uDC_R := by rw [this]
      _ = (s / tG_R) • D1_R + s • uDC_R + t • D1_R := by rw [← ‹1 - t = s / tG_R›]; abel
  intro z hzO p hp_mem
  have hS_all := List.all_eq_true.mp s_poly_tagged_ok
  rw [S_POLY_PLANES, List.mem_map] at hp_mem
  obtain ⟨⟨tag, p'⟩, htp_mem, rfl⟩ := hp_mem
  have hchk := hS_all (tag, p') htp_mem
  have hz_reg := hreg_bounds z (hOhex hzO)
  match tag with
  | 0 =>
    simp only [checkSPolyTaggedPlane, beq_self_eq_true, ↓reduceIte] at hchk
    exact checkExactHalfPlane_sound inVec2_nBC inIv_half hchk hz_reg.1 hz_reg.2 (hOhex hzO).1
  | 1 =>
    simp only [checkSPolyTaggedPlane, (by decide : (1 == 0) = false), beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hchk
    exact checkExactHalfPlane_sound inVec2_nAB inIv_half hchk hz_reg.1 hz_reg.2 (hOhex hzO).2.1
  | 2 =>
    simp only [checkSPolyTaggedPlane, (by decide : (2 == 0) = false), (by decide : (2 == 1) = false), beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hchk
    exact checkExactHalfPlane_sound inVec2_nFA inIv_half hchk hz_reg.1 hz_reg.2 (hOhex hzO).2.2.1
  | 3 =>
    simp only [checkSPolyTaggedPlane, (by decide : (3 == 0) = false), (by decide : (3 == 1) = false), (by decide : (3 == 2) = false), beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hchk
    exact checkExactHalfPlane_sound inVec2_nEF inIv_half hchk hz_reg.1 hz_reg.2 (hOhex hzO).2.2.2.1
  | 4 =>
    simp only [checkSPolyTaggedPlane, (by decide : (4 == 0) = false), (by decide : (4 == 1) = false), (by decide : (4 == 2) = false), (by decide : (4 == 3) = false), beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hchk
    exact checkExactHalfPlane_sound inVec2_nE inIv_half hchk hz_reg.1 hz_reg.2 (hE_cut z hzO)
  | 5 =>
    simp only [checkSPolyTaggedPlane, (by decide : (5 == 0) = false), (by decide : (5 == 1) = false), (by decide : (5 == 2) = false), (by decide : (5 == 3) = false), (by decide : (5 == 4) = false), beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hchk
    exact checkExactHalfPlane_sound inVec2_nDE inIv_half hchk hz_reg.1 hz_reg.2 (hOhex hzO).2.2.2.2.1
  | 6 =>
    simp only [checkSPolyTaggedPlane, (by decide : (6 == 0) = false), (by decide : (6 == 1) = false), (by decide : (6 == 2) = false), (by decide : (6 == 3) = false), (by decide : (6 == 4) = false), (by decide : (6 == 5) = false), beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hchk
    exact checkExactHalfPlane_sound inVec2_nCD inIv_half hchk hz_reg.1 hz_reg.2 (hOhex hzO).2.2.2.2.2
  | 7 =>
    simp only [checkSPolyTaggedPlane, (by decide : (7 == 0) = false), (by decide : (7 == 1) = false), (by decide : (7 == 2) = false), (by decide : (7 == 3) = false), (by decide : (7 == 4) = false), (by decide : (7 == 5) = false), (by decide : (7 == 6) = false), beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hchk
    exact checkExactHalfPlane_sound inVec2_nC inIv_half hchk hz_reg.1 hz_reg.2 (hC_cut z hzO)
  | 10 =>
    change (checkExactArcPlane p' F3Iv && decide ((v2Dot ((p'.1, p'.1), (p'.2.1, p'.2.1)) (v2Sub F2Iv F3Iv)).2 ≤ 0 &&
      (v2Dot ((p'.1, p'.1), (p'.2.1, p'.2.1)) (v2Sub F1Iv F3Iv)).2 ≤ 0)) = true at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨qF, hqFO, hqF_EF, _, hqF_F⟩ := hex_qF
    have h1 : dot2 (planeVec p') (F2_R - F3_R) ≤ 0 :=
      le_trans (inIv_v2Dot (planeVec_inVec2 p') (inVec2_sub inVec2_F2 inVec2_F3)).2
        (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hchk.2.1) hO1.le)
    have h2 : dot2 (planeVec p') (F1_R - F3_R) ≤ 0 :=
      le_trans (inIv_v2Dot (planeVec_inVec2 p') (inVec2_sub inVec2_F1 inVec2_F3)).2
        (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hchk.2.2) hO1.le)
    have hFG := sprague_F_tri_geom
    have hdot_le := tri_dot_le_of_verts hFG.1 hFG.2.1 hFG.2.2.1 hFG.2.2.2.1 hFG.2.2.2.2.1
      hFG.2.2.2.2.2.1 hFG.2.2.2.2.2.2 hqF_F hqF_EF h2 h1
    have hball := checkExactArcPlane_sound inVec2_F3 hchk.1 (z := F3_R + (z - qF)) (by
      rw [add_sub_cancel_left]; simpa [Complex.dist_eq] using hO.2.1 z hzO qF hqFO)
    change dot2 (planeVec p') z ≤ planeOff p'
    have hsplit : dot2 (planeVec p') z = dot2 (planeVec p') (F3_R + (z - qF)) + (dot2 (planeVec p') qF - dot2 (planeVec p') F3_R) := by
      rw [dot2_add_right, dot2_sub_right]; ring
    linarith only [hsplit, hdot_le, (show dot2 (planeVec p') (F3_R + (z - qF)) ≤ planeOff p' from hball)]
  | 11 =>
    change (checkExactArcPlane p' B3Iv && decide ((v2Dot ((p'.1, p'.1), (p'.2.1, p'.2.1)) (v2Sub B2Iv B3Iv)).2 ≤ 0 &&
      (v2Dot ((p'.1, p'.1), (p'.2.1, p'.2.1)) (v2Sub B1Iv B3Iv)).2 ≤ 0)) = true at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨qB, hqBO, hqB_AB, _, hqB_B⟩ := hex_qB
    have h1 : dot2 (planeVec p') (B2_R - B3_R) ≤ 0 :=
      le_trans (inIv_v2Dot (planeVec_inVec2 p') (inVec2_sub inVec2_B2 inVec2_B3)).2
        (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hchk.2.1) hO1.le)
    have h2 : dot2 (planeVec p') (B1_R - B3_R) ≤ 0 :=
      le_trans (inIv_v2Dot (planeVec_inVec2 p') (inVec2_sub inVec2_B1 inVec2_B3)).2
        (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hchk.2.2) hO1.le)
    have hBG := sprague_B_tri_geom
    have hdot_le := tri_dot_le_of_verts hBG.1 hBG.2.1 hBG.2.2.1 hBG.2.2.2.1 hBG.2.2.2.2.1
      hBG.2.2.2.2.2.1 hBG.2.2.2.2.2.2 hqB_B hqB_AB h2 h1
    have hball := checkExactArcPlane_sound inVec2_B3 hchk.1 (z := B3_R + (z - qB)) (by
      rw [add_sub_cancel_left]; simpa [Complex.dist_eq] using hO.2.1 z hzO qB hqBO)
    change dot2 (planeVec p') z ≤ planeOff p'
    have hsplit : dot2 (planeVec p') z = dot2 (planeVec p') (B3_R + (z - qB)) + (dot2 (planeVec p') qB - dot2 (planeVec p') B3_R) := by
      rw [dot2_add_right, dot2_sub_right]; ring
    linarith only [hsplit, hdot_le, (show dot2 (planeVec p') (B3_R + (z - qB)) ≤ planeOff p' from hball)]
  | 12 =>
    change (checkExactArcPlane p' C3Iv && decide (p'.2.1 ≤ 0)) = true at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨qC, hqCO, hqC_re, hqC_im⟩ := hex_qC
    have hC3_re : C3_R.re = 1 / 2 := by
      have hC3_eq : dot2 nBC_R C3_R = 1 / 2 := (lineInterReal_eq (by
        have hneg : (v2Cross nBCIv nCIv).2 < 0 := by decide +kernel
        have hR : ((v2Cross nBCIv nCIv).2 : ℝ) / (ONE : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hneg) hO1
        linarith only [(inIv_v2Cross inVec2_nBC inVec2_nC).2, hR])).1
      simpa [dot2, nBC_R, unitVec] using hC3_eq
    have hdot_le : dot2 (planeVec p') qC ≤ dot2 (planeVec p') C3_R := by
      have hny : (planeVec p').im ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hchk.2) hO1.le
      unfold dot2; rw [hqC_re, hC3_re]; nlinarith only [hny, hqC_im]
    have hball := checkExactArcPlane_sound inVec2_C3 hchk.1 (z := C3_R + (z - qC)) (by
      rw [add_sub_cancel_left]; simpa [Complex.dist_eq] using hO.2.1 z hzO qC hqCO)
    change dot2 (planeVec p') z ≤ planeOff p'
    have hsplit : dot2 (planeVec p') z = dot2 (planeVec p') (C3_R + (z - qC)) + (dot2 (planeVec p') qC - dot2 (planeVec p') C3_R) := by
      rw [dot2_add_right, dot2_sub_right]; ring
    linarith only [hsplit, hdot_le, (show dot2 (planeVec p') (C3_R + (z - qC)) ≤ planeOff p' from hball)]
  | 13 =>
    change (checkExactArcPlane p' E3Iv && decide ((v2Dot ((p'.1, p'.1), (p'.2.1, p'.2.1)) (v2Sub D1Iv E3Iv)).2 ≤ 0)) = true at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨qE, hqEO, t, ht0, _, hqE_eq⟩ := hex_qE
    have h1 : dot2 (planeVec p') (D1_R - E3_R) ≤ 0 :=
      le_trans (inIv_v2Dot (planeVec_inVec2 p') (inVec2_sub inVec2_D1 inVec2_E3)).2
        (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hchk.2) hO1.le)
    have hdot_le : dot2 (planeVec p') qE ≤ dot2 (planeVec p') E3_R := by
      have : dot2 (planeVec p') qE - dot2 (planeVec p') E3_R = t * dot2 (planeVec p') (D1_R - E3_R) := by
        rw [hqE_eq, dot2_add_right, dot2_smul_right, dot2_smul_right, dot2_sub_right]; ring
      linarith only [this, mul_nonpos_of_nonneg_of_nonpos ht0 h1]
    have hball := checkExactArcPlane_sound inVec2_E3 hchk.1 (z := E3_R + (z - qE)) (by
      rw [add_sub_cancel_left]; simpa [Complex.dist_eq] using hO.2.1 z hzO qE hqEO)
    change dot2 (planeVec p') z ≤ planeOff p'
    have hsplit : dot2 (planeVec p') z = dot2 (planeVec p') (E3_R + (z - qE)) + (dot2 (planeVec p') qE - dot2 (planeVec p') E3_R) := by
      rw [dot2_add_right, dot2_sub_right]; ring
    linarith only [hsplit, hdot_le, (show dot2 (planeVec p') (E3_R + (z - qE)) ≤ planeOff p' from hball)]
  | 14 =>
    change (checkExactArcPlane p' GIv && decide ((v2Dot ((p'.1, p'.1), (p'.2.1, p'.2.1)) (v2Sub D1Iv GIv)).2 ≤ 0)) = true at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨qG, hqGO, t, ht0, _, hqG_eq⟩ := hex_qG
    have h1 : dot2 (planeVec p') (D1_R - G_R) ≤ 0 :=
      le_trans (inIv_v2Dot (planeVec_inVec2 p') (inVec2_sub inVec2_D1 inVec2_G)).2
        (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hchk.2) hO1.le)
    have hdot_le : dot2 (planeVec p') qG ≤ dot2 (planeVec p') G_R := by
      have : dot2 (planeVec p') qG - dot2 (planeVec p') G_R = t * dot2 (planeVec p') (D1_R - G_R) := by
        rw [hqG_eq, dot2_add_right, dot2_smul_right, dot2_smul_right, dot2_sub_right]; ring
      linarith only [this, mul_nonpos_of_nonneg_of_nonpos ht0 h1]
    have hball := checkExactArcPlane_sound inVec2_G hchk.1 (z := G_R + (z - qG)) (by
      rw [add_sub_cancel_left]; simpa [Complex.dist_eq] using hO.2.1 z hzO qG hqGO)
    change dot2 (planeVec p') z ≤ planeOff p'
    have hsplit : dot2 (planeVec p') z = dot2 (planeVec p') (G_R + (z - qG)) + (dot2 (planeVec p') qG - dot2 (planeVec p') G_R) := by
      rw [dot2_add_right, dot2_sub_right]; ring
    linarith only [hsplit, hdot_le, (show dot2 (planeVec p') (G_R + (z - qG)) ≤ planeOff p' from hball)]
  | 8 =>
    simp [checkSPolyTaggedPlane] at hchk
  | 9 =>
    simp [checkSPolyTaggedPlane] at hchk
  | n + 15 =>
    have hne : ∀ k ≤ 14, (n + 15 == k) = false := fun k hk => beq_false_of_ne (by omega)
    simp only [checkSPolyTaggedPlane,
      hne 0 (by decide), hne 1 (by decide), hne 2 (by decide), hne 3 (by decide),
      hne 4 (by decide), hne 5 (by decide), hne 6 (by decide), hne 7 (by decide),
      hne 10 (by decide), hne 11 (by decide), hne 12 (by decide), hne 13 (by decide),
      hne 14 (by decide), Bool.false_eq_true, ↓reduceIte] at hchk

end C13b
