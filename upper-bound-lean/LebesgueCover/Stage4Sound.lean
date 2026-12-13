module

public import LebesgueCover.PolygonSound


@[expose] public section

open Set Real Complex Metric
open scoped ENNReal

namespace C13b


noncomputable def degToRad (num : Int) (den : Nat) : ℝ :=
  ((num : ℝ) / (den : ℝ)) * (Real.pi / 180)

lemma unitVec_eq_of_sub_int_mul_two_pi {α β : ℝ} (k : ℤ) (h : α - β = (k : ℝ) * (2 * Real.pi)) :
    unitVec α = unitVec β := by
  have hα : α = β + (k : ℝ) * (2 * Real.pi) := by linarith only [h]
  rw [hα]
  apply Complex.ext <;> simp [unitVec, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

lemma ratDegEqMod360_sound {aNum bNum : Int} {aDen bDen : Nat}
    (hok : ratDegEqMod360 aNum aDen bNum bDen = true) :
    0 < aDen ∧ 0 < bDen ∧ unitVec (degToRad aNum aDen) = unitVec (degToRad bNum bDen) := by
  have hne : aDen ≠ 0 ∧ bDen ≠ 0 := by
    by_contra h
    unfold ratDegEqMod360 at hok
    have hb : (aDen == 0 || bDen == 0) = true := by
      rcases not_and_or.mp h with h1 | h2
      · have h1' : aDen = 0 := not_not.mp h1; simp [h1']
      · have h2' : bDen = 0 := not_not.mp h2; simp [h2']
    simp [hb] at hok
  have ha : 0 < aDen := Nat.pos_of_ne_zero hne.1
  have hb : 0 < bDen := Nat.pos_of_ne_zero hne.2
  have hbf : (aDen == 0 || bDen == 0) = false := by
    simp [beq_false_of_ne hne.1, beq_false_of_ne hne.2]
  unfold ratDegEqMod360 at hok
  simp only [hbf, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, beq_iff_eq] at hok
  set diff : Int := aNum * Int.ofNat bDen - bNum * Int.ofNat aDen
  set unit : Int := 360 * Int.ofNat (aDen * bDen)
  have hdiv : diff = (diff / unit) * unit := by
    have hmod : diff % unit = 0 := hok
    have h := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hmod)
    exact h.symm
  have haR : (aDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.1
  have hbR : (bDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.2
  refine ⟨ha, hb, unitVec_eq_of_sub_int_mul_two_pi (diff / unit) ?_⟩
  have hdivR : (aNum : ℝ) * (bDen : ℝ) - (bNum : ℝ) * (aDen : ℝ) =
      ((diff / unit : Int) : ℝ) * (360 * ((aDen : ℝ) * (bDen : ℝ))) := by
    have h' : (diff : ℝ) = ((diff / unit : Int) : ℝ) * (unit : ℝ) := by exact_mod_cast hdiv
    dsimp only [diff, unit] at h'
    simp only [Int.ofNat_eq_natCast] at h'
    push_cast at h'
    exact h'
  unfold degToRad
  field_simp [haR, hbR]
  nlinarith only [hdivR]

lemma ratDegMatchHalf_sound {aNum bNum : Int} {aDen bDen : Nat}
    (hok : (ratDegMatchHalf aNum aDen bNum bDen).1 = true) :
    0 < aDen ∧ 0 < bDen ∧
    unitVec (degToRad aNum aDen) =
      if (ratDegMatchHalf aNum aDen bNum bDen).2 then -unitVec (degToRad bNum bDen)
      else unitVec (degToRad bNum bDen) := by
  unfold ratDegMatchHalf at hok ⊢
  by_cases h1 : ratDegEqMod360 aNum aDen bNum bDen = true
  · simp only [h1, ↓reduceIte, Bool.false_eq_true]
    exact ratDegEqMod360_sound h1
  · have h1f : ratDegEqMod360 aNum aDen bNum bDen = false := Bool.eq_false_iff.mpr h1
    simp only [h1f, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    by_cases h2 : ratDegEqMod360 aNum aDen (bNum + 180 * Int.ofNat bDen) bDen = true
    · simp only [h2, ↓reduceIte]
      obtain ⟨ha, hb, hu⟩ := ratDegEqMod360_sound h2
      have hbR : (bDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hb)
      have hshift : degToRad (bNum + 180 * Int.ofNat bDen) bDen = degToRad bNum bDen + Real.pi := by
        unfold degToRad; simp only [Int.ofNat_eq_natCast]; push_cast; field_simp [hbR]
      rw [hshift, unitVec_add_pi] at hu
      exact ⟨ha, hb, hu⟩
    · have h2f : ratDegEqMod360 aNum aDen (bNum + 180 * (bDen : Int)) bDen = false :=
        Bool.eq_false_iff.mpr (by simpa [Int.ofNat_eq_natCast] using h2)
      simp only [Int.ofNat_eq_natCast, h2f, Bool.false_eq_true, ↓reduceIte] at hok

lemma checkLocalAngleCol_sound {entries : List AngEntry} {col : Nat} {degNum : Int} {degDen : Nat}
    (hok : checkLocalAngleCol entries entries.length col degNum degDen = true) :
    ∃ _hlt : col < 2 * entries.length, 0 < degDen ∧
    let M := entries.length
    if hk : col < M then
      unitVec (degToRad degNum degDen) = unitVec (degToRad (entries[col]'hk).1.1 (entries[col]'hk).1.2)
    else
      unitVec (degToRad degNum degDen) = -unitVec (degToRad (entries[col - M]'(by omega)).1.1 (entries[col - M]'(by omega)).1.2) := by
  set M := entries.length
  set j := if col < M then col else col - M
  unfold checkLocalAngleCol at hok
  dsimp only at hok
  cases hget : entries[j]? with
  | none => simp [M, j, hget] at hok
  | some e =>
    simp only [M, j, hget, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    have hj_lt : j < M := by
      by_contra hge; rw [List.getElem?_eq_none (by omega)] at hget; cases hget
    have he_eq : e = entries[j]'hj_lt := by
      rw [List.getElem?_eq_getElem hj_lt] at hget; exact Option.some.inj hget.symm
    have hcol_lt : col < 2 * M := by dsimp only [j] at hj_lt; split_ifs at hj_lt <;> omega
    obtain ⟨hdp, _, hu⟩ := ratDegMatchHalf_sound hok.1
    rw [hok.2] at hu
    refine ⟨hcol_lt, hdp, ?_⟩
    by_cases hlt : col < M
    · have hj_eq : j = col := by dsimp only [j]; simp [hlt]
      have hbf : decide (col ≥ M) = false := decide_eq_false (by omega)
      simp only [M, hlt, ↓reduceDIte]
      rw [hbf] at hu
      simpa [he_eq, hj_eq] using hu
    · have hj_eq : j = col - M := by dsimp only [j]; simp [hlt]
      have hbt : decide (col ≥ M) = true := decide_eq_true (by omega)
      simp only [M, hlt, ↓reduceDIte]
      rw [hbt] at hu
      simpa [he_eq, hj_eq] using hu

noncomputable def modeIso (mode : Nat) : Plane ≃ᵢ Plane :=
  if mode = 0 then rotIso Real.pi
  else if mode = 1 then reflIso (5 * Real.pi / 6)
  else if mode = 2 then rotIso (4 * Real.pi / 3)
  else reflIso (Real.pi / 6)

lemma reflIso_k_pi_div_six_regHex (k : ℤ) {p : Plane} (hp : p ∈ regHex) :
    reflIso (k * (Real.pi / 6)) p ∈ regHex := by
  have hmod : ∀ m : ℤ, dot2 (unitVec (m * (Real.pi / 3))) p ≤ 1 / 2 := by
    intro m
    set r : ℤ := m % 6
    have hr0 : 0 ≤ r := Int.emod_nonneg m (by decide)
    have hr6 : r < 6 := Int.emod_lt_of_pos m (by decide)
    have hm_eq : (m : ℝ) * (Real.pi / 3) - (r : ℝ) * (Real.pi / 3) = ((m / 6 : ℤ) : ℝ) * (2 * Real.pi) := by
      have hdiv : m = 6 * (m / 6) + r := by dsimp only [r]; omega
      have hdivR : (m : ℝ) = 6 * (m / 6 : ℤ) + (r : ℝ) := by exact_mod_cast hdiv
      rw [hdivR]; ring
    rw [unitVec_eq_of_sub_int_mul_two_pi (m / 6) hm_eq]
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hp
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
    rcases hcases with h | h | h | h | h | h <;> rw [h]
    · simpa using h0
    · simpa using h1
    · simpa [show (2 : ℝ) * (Real.pi / 3) = 2 * Real.pi / 3 by ring] using h2
    · simpa [show (3 : ℝ) * (Real.pi / 3) = Real.pi by ring] using h3
    · rw [unitVec_eq_of_sub_int_mul_two_pi 1 (show ((4 : ℤ) : ℝ) * (Real.pi / 3) - (-2 * Real.pi / 3) = (1 : ℤ) * (2 * Real.pi) by push_cast; ring)]
      exact h4
    · rw [unitVec_eq_of_sub_int_mul_two_pi 1 (show ((5 : ℤ) : ℝ) * (Real.pi / 3) - (-Real.pi / 3) = (1 : ℤ) * (2 * Real.pi) by push_cast; ring)]
      exact h5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dot2_unitVec_reflIso, show 2 * ((k : ℝ) * (Real.pi / 6)) - 0 = (k : ℝ) * (Real.pi / 3) by ring]; exact hmod k
  · rw [dot2_unitVec_reflIso, show 2 * ((k : ℝ) * (Real.pi / 6)) - Real.pi / 3 = ((k - 1 : ℤ) : ℝ) * (Real.pi / 3) by push_cast; ring]; exact hmod (k - 1)
  · rw [dot2_unitVec_reflIso, show 2 * ((k : ℝ) * (Real.pi / 6)) - 2 * Real.pi / 3 = ((k - 2 : ℤ) : ℝ) * (Real.pi / 3) by push_cast; ring]; exact hmod (k - 2)
  · rw [dot2_unitVec_reflIso, show 2 * ((k : ℝ) * (Real.pi / 6)) - Real.pi = ((k - 3 : ℤ) : ℝ) * (Real.pi / 3) by push_cast; ring]; exact hmod (k - 3)
  · rw [dot2_unitVec_reflIso, show 2 * ((k : ℝ) * (Real.pi / 6)) - (-2 * Real.pi / 3) = ((k + 2 : ℤ) : ℝ) * (Real.pi / 3) by push_cast; ring]; exact hmod (k + 2)
  · rw [dot2_unitVec_reflIso, show 2 * ((k : ℝ) * (Real.pi / 6)) - (-Real.pi / 3) = ((k + 1 : ℤ) : ℝ) * (Real.pi / 3) by push_cast; ring]; exact hmod (k + 1)

lemma modeIso_regHex (mode : Nat) {p : Plane} (hp : p ∈ regHex) : modeIso mode p ∈ regHex := by
  unfold modeIso
  split_ifs
  · have h := rotIso_k_pi_div_three_regHex 3 hp
    rw [show ((3 : ℤ) : ℝ) * (Real.pi / 3) = Real.pi by push_cast; ring] at h; exact h
  · have h := reflIso_k_pi_div_six_regHex 5 hp
    rw [show ((5 : ℤ) : ℝ) * (Real.pi / 6) = 5 * Real.pi / 6 by push_cast; ring] at h; exact h
  · have h := rotIso_k_pi_div_three_regHex 4 hp
    rw [show ((4 : ℤ) : ℝ) * (Real.pi / 3) = 4 * Real.pi / 3 by push_cast; ring] at h; exact h
  · have h := reflIso_k_pi_div_six_regHex 1 hp
    rw [show ((1 : ℤ) : ℝ) * (Real.pi / 6) = Real.pi / 6 by push_cast; ring] at h; exact h

lemma hAng_modeIso {M : Set Plane} (hM : IsOrbiform M) (mode : Nat)
    (bNum : Int) {bDen : Nat} (hb : 0 < bDen) :
    let gd := modeGammaDeg mode bNum bDen
    hAng (modeIso mode '' M) (degToRad bNum bDen) = hAng M (degToRad gd.1 gd.2) := by
  have hbR : (bDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hb)
  dsimp only
  unfold modeIso modeGammaDeg
  by_cases h0 : mode = 0
  · subst h0
    simp only [↓reduceIte, beq_self_eq_true, hM.hAng_rot]
    congr 1; unfold degToRad; simp only [Int.ofNat_eq_natCast]; push_cast; field_simp [hbR]
  · by_cases h1 : mode = 1
    · subst h1
      have h10 : (1 : Nat) ≠ 0 := by decide
      have hb10 : ((1 : Nat) == 0) = false := by decide
      simp only [h10, hb10, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hM.hAng_refl]
      congr 1; unfold degToRad; simp only [Int.ofNat_eq_natCast]; push_cast; field_simp [hbR]; ring
    · by_cases h2 : mode = 2
      · subst h2
        have h20 : (2 : Nat) ≠ 0 := by decide
        have h21 : (2 : Nat) ≠ 1 := by decide
        have hb20 : ((2 : Nat) == 0) = false := by decide
        have hb21 : ((2 : Nat) == 1) = false := by decide
        simp only [h20, h21, hb20, hb21, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hM.hAng_rot]
        congr 1; unfold degToRad; simp only [Int.ofNat_eq_natCast]; push_cast; field_simp [hbR]; ring
      · have hb0 : (mode == 0) = false := beq_false_of_ne h0
        have hb1 : (mode == 1) = false := beq_false_of_ne h1
        have hb2 : (mode == 2) = false := beq_false_of_ne h2
        simp only [h0, h1, h2, hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte, hM.hAng_refl]
        congr 1; unfold degToRad; simp only [Int.ofNat_eq_natCast]; push_cast; field_simp [hbR]; ring


def InBoxHull (p : Plane) (pts : List Vec2Iv) : Prop :=
  pts ≠ [] ∧ ∀ u : Plane, ∀ uIv : Vec2Iv, inVec2 u uIv →
    (∃ q ∈ pts, ((v2Dot q uIv).1 : ℝ) / (ONE : ℝ) ≤ dot2 u p) ∧
    (∃ q ∈ pts, dot2 u p ≤ ((v2Dot q uIv).2 : ℝ) / (ONE : ℝ))

lemma inBoxHull_of_inVec2 {p : Plane} {b : Vec2Iv} (hp : inVec2 p b) : InBoxHull p [b] := by
  refine ⟨List.cons_ne_nil _ _, fun u uIv hu => ?_⟩
  have hd := inIv_v2Dot hp hu
  rw [dot2_comm] at hd
  exact ⟨⟨b, List.mem_cons_self, hd.1⟩, ⟨b, List.mem_cons_self, hd.2⟩⟩

lemma inBoxHull_seg {p a b : Plane} {ia ib : Vec2Iv} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hp : p = (1 - t) • a + t • b)
    (ha : inVec2 a ia) (hb : inVec2 b ib) : InBoxHull p [ia, ib] := by
  refine ⟨List.cons_ne_nil _ _, fun u uIv hu => ?_⟩
  have hda := inIv_v2Dot ha hu; rw [dot2_comm] at hda
  have hdb := inIv_v2Dot hb hu; rw [dot2_comm] at hdb
  have hdot : dot2 u p = (1 - t) * dot2 u a + t * dot2 u b := by
    rw [hp, dot2_add_right, dot2_smul_right, dot2_smul_right]
  constructor
  · rcases le_total (dot2 u a) (dot2 u b) with hle | hge
    · refine ⟨ia, List.mem_cons_self, ?_⟩
      have : dot2 u a ≤ dot2 u p := by nlinarith only [ht0, ht1, hle, hdot]
      linarith only [hda.1, this]
    · refine ⟨ib, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
      have : dot2 u b ≤ dot2 u p := by nlinarith only [ht0, ht1, hge, hdot]
      linarith only [hdb.1, this]
  · rcases le_total (dot2 u a) (dot2 u b) with hle | hge
    · refine ⟨ib, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
      have : dot2 u p ≤ dot2 u b := by nlinarith only [ht0, ht1, hle, hdot]
      linarith only [hdb.2, this]
    · refine ⟨ia, List.mem_cons_self, ?_⟩
      have : dot2 u p ≤ dot2 u a := by nlinarith only [ht0, ht1, hge, hdot]
      linarith only [hda.2, this]

lemma inBoxHull_quad {p : Plane} {c00 c01 c10 c11 : Plane} {i00 i01 i10 i11 : Vec2Iv}
    {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hp : p = ((1 - s) * (1 - t)) • c00 + ((1 - s) * t) • c01 + (s * (1 - t)) • c10 + (s * t) • c11)
    (h00 : inVec2 c00 i00) (h01 : inVec2 c01 i01) (h10 : inVec2 c10 i10) (h11 : inVec2 c11 i11) :
    InBoxHull p [i00, i01, i10, i11] := by
  refine ⟨List.cons_ne_nil _ _, fun u uIv hu => ?_⟩
  have d00 := inIv_v2Dot h00 hu; rw [dot2_comm] at d00
  have d01 := inIv_v2Dot h01 hu; rw [dot2_comm] at d01
  have d10 := inIv_v2Dot h10 hu; rw [dot2_comm] at d10
  have d11 := inIv_v2Dot h11 hu; rw [dot2_comm] at d11
  set w00 := (1 - s) * (1 - t); set w01 := (1 - s) * t; set w10 := s * (1 - t); set w11 := s * t
  have hw00 : 0 ≤ w00 := mul_nonneg (by linarith) (by linarith)
  have hw01 : 0 ≤ w01 := mul_nonneg (by linarith) ht0
  have hw10 : 0 ≤ w10 := mul_nonneg hs0 (by linarith)
  have hw11 : 0 ≤ w11 := mul_nonneg hs0 ht0
  have hwsum : w00 + w01 + w10 + w11 = 1 := by dsimp only [w00, w01, w10, w11]; ring
  have hdot : dot2 u p = w00 * dot2 u c00 + w01 * dot2 u c01 + w10 * dot2 u c10 + w11 * dot2 u c11 := by
    rw [hp, dot2_add_right, dot2_add_right, dot2_add_right,
      dot2_smul_right, dot2_smul_right, dot2_smul_right, dot2_smul_right]
  have hmin : ∀ (a b c d : ℝ), min (min a b) (min c d) ≤ w00 * a + w01 * b + w10 * c + w11 * d := by
    intro a b c d
    set mn := min (min a b) (min c d)
    have ha : mn ≤ a := (min_le_left _ _).trans (min_le_left _ _)
    have hb : mn ≤ b := (min_le_left _ _).trans (min_le_right _ _)
    have hc : mn ≤ c := (min_le_right _ _).trans (min_le_left _ _)
    have hd : mn ≤ d := (min_le_right _ _).trans (min_le_right _ _)
    have h1 := mul_le_mul_of_nonneg_left ha hw00
    have h2 := mul_le_mul_of_nonneg_left hb hw01
    have h3 := mul_le_mul_of_nonneg_left hc hw10
    have h4 := mul_le_mul_of_nonneg_left hd hw11
    have h5 : (w00 + w01 + w10 + w11) * mn = mn := by rw [hwsum, one_mul]
    linarith only [h1, h2, h3, h4, h5]
  have hmax : ∀ (a b c d : ℝ), w00 * a + w01 * b + w10 * c + w11 * d ≤ max (max a b) (max c d) := by
    intro a b c d
    set mx := max (max a b) (max c d)
    have ha : a ≤ mx := (le_max_left _ _).trans (le_max_left _ _)
    have hb : b ≤ mx := (le_max_right _ _).trans (le_max_left _ _)
    have hc : c ≤ mx := (le_max_left _ _).trans (le_max_right _ _)
    have hd : d ≤ mx := (le_max_right _ _).trans (le_max_right _ _)
    have h1 := mul_le_mul_of_nonneg_left ha hw00
    have h2 := mul_le_mul_of_nonneg_left hb hw01
    have h3 := mul_le_mul_of_nonneg_left hc hw10
    have h4 := mul_le_mul_of_nonneg_left hd hw11
    have h5 : (w00 + w01 + w10 + w11) * mx = mx := by rw [hwsum, one_mul]
    linarith only [h1, h2, h3, h4, h5]
  constructor
  · have hm := hmin (dot2 u c00) (dot2 u c01) (dot2 u c10) (dot2 u c11)
    rw [← hdot] at hm
    rcases min_choice (min (dot2 u c00) (dot2 u c01)) (min (dot2 u c10) (dot2 u c11)) with hL | hR
    · rw [hL] at hm
      rcases min_choice (dot2 u c00) (dot2 u c01) with h0 | h1
      · exact ⟨i00, by simp, by linarith only [hm, h0, d00.1]⟩
      · exact ⟨i01, by simp, by linarith only [hm, h1, d01.1]⟩
    · rw [hR] at hm
      rcases min_choice (dot2 u c10) (dot2 u c11) with h0 | h1
      · exact ⟨i10, by simp, by linarith only [hm, h0, d10.1]⟩
      · exact ⟨i11, by simp, by linarith only [hm, h1, d11.1]⟩
  · have hm := hmax (dot2 u c00) (dot2 u c01) (dot2 u c10) (dot2 u c11)
    rw [← hdot] at hm
    rcases max_choice (max (dot2 u c00) (dot2 u c01)) (max (dot2 u c10) (dot2 u c11)) with hL | hR
    · rw [hL] at hm
      rcases max_choice (dot2 u c00) (dot2 u c01) with h0 | h1
      · exact ⟨i00, by simp, by linarith only [hm, h0, d00.2]⟩
      · exact ⟨i01, by simp, by linarith only [hm, h1, d01.2]⟩
    · rw [hR] at hm
      rcases max_choice (dot2 u c10) (dot2 u c11) with h0 | h1
      · exact ⟨i10, by simp, by linarith only [hm, h0, d10.2]⟩
      · exact ⟨i11, by simp, by linarith only [hm, h1, d11.2]⟩

lemma buildBoxBounds_go_length (ptSets : List (List Vec2Iv)) (idxDp idxFp : Nat × Bool)
    (j0 : Nat) (es : List AngEntry) (accLo accHi : List Int) :
    (buildBoxBounds.go ptSets idxDp idxFp j0 es accLo accHi).1.length = accLo.length + es.length ∧
    (buildBoxBounds.go ptSets idxDp idxFp j0 es accLo accHi).2.length = accHi.length + es.length := by
  induction es generalizing j0 accLo accHi with
  | nil => simp [buildBoxBounds.go]
  | cons e rest ih =>
    unfold buildBoxBounds.go
    dsimp only
    exact ⟨by rw [(ih _ _ _).1]; simp; omega, by rw [(ih _ _ _).2]; simp; omega⟩

lemma buildBoxBounds_length (entries : List AngEntry) (ptSets : List (List Vec2Iv))
    (idxDp idxFp : Nat × Bool) :
    (buildBoxBounds entries ptSets idxDp idxFp).1.length = entries.length ∧
    (buildBoxBounds entries ptSets idxDp idxFp).2.length = entries.length := by
  unfold buildBoxBounds
  have h := buildBoxBounds_go_length ptSets idxDp idxFp 0 entries [] []
  simpa using h

lemma buildBoxBounds_sound {O : Set Plane} (hO : IsOrbiform O)
    {entries : List AngEntry} {ptSets : List (List Vec2Iv)}
    {idxDp idxFp : Nat × Bool}
    (hent : ∀ j : Fin entries.length,
      let e := entries[j.1]'j.2
      let u := unitVec (degToRad e.1.1 e.1.2)
      inVec2 u e.2.1 ∧
      supportFn O u ≤ (e.2.2.1.1 : ℝ) / (ONE : ℝ) ∧
      supportFn O (-u) ≤ (e.2.2.1.2 : ℝ) / (ONE : ℝ))
    (hpts : ∀ pts ∈ ptSets, ∃ p ∈ O, InBoxHull p pts)
    (hDp : ∀ j : Fin entries.length, j.1 = idxDp.1 →
      if idxDp.2 then 1 / 2 ≤ supportFn O (unitVec (degToRad (entries[j.1]'j.2).1.1 (entries[j.1]'j.2).1.2))
      else supportFn O (unitVec (degToRad (entries[j.1]'j.2).1.1 (entries[j.1]'j.2).1.2)) ≤ 1 / 2)
    (hFp : ∀ j : Fin entries.length, j.1 = idxFp.1 →
      if idxFp.2 then 1 / 2 ≤ supportFn O (unitVec (degToRad (entries[j.1]'j.2).1.1 (entries[j.1]'j.2).1.2))
      else supportFn O (unitVec (degToRad (entries[j.1]'j.2).1.1 (entries[j.1]'j.2).1.2)) ≤ 1 / 2) :
    let lh := buildBoxBounds entries ptSets idxDp idxFp
    lh.1.length = entries.length ∧ lh.2.length = entries.length ∧
    ∀ j : Fin entries.length,
      ((lh.1[j.1]'(by rw [(buildBoxBounds_length entries ptSets idxDp idxFp).1]; exact j.2) : Int) : ℝ) / (ONE : ℝ) ≤
        supportFn O (unitVec (degToRad (entries[j.1]'j.2).1.1 (entries[j.1]'j.2).1.2)) ∧
      supportFn O (unitVec (degToRad (entries[j.1]'j.2).1.1 (entries[j.1]'j.2).1.2)) ≤
        ((lh.2[j.1]'(by rw [(buildBoxBounds_length entries ptSets idxDp idxFp).2]; exact j.2) : Int) : ℝ) / (ONE : ℝ) := by
  have hO1 := one_pos_R
  have hhalf_eq : (HALF_IV.1 : ℝ) / (ONE : ℝ) = 1 / 2 ∧ (HALF_IV.2 : ℝ) / (ONE : ℝ) = 1 / 2 := by
    constructor <;> (unfold HALF_IV ONE; norm_num)
  have hminMax : ∀ (uIv : Vec2Iv) (pts : List Vec2Iv) (curLo curHi : Int),
      (buildBoxBounds.minMaxDots uIv pts curLo curHi).1 ≤ curLo ∧
      curHi ≤ (buildBoxBounds.minMaxDots uIv pts curLo curHi).2 ∧
      ∀ q ∈ pts, (buildBoxBounds.minMaxDots uIv pts curLo curHi).1 ≤ (v2Dot q uIv).1 ∧
                 (v2Dot q uIv).2 ≤ (buildBoxBounds.minMaxDots uIv pts curLo curHi).2 := by
    intro uIv pts
    induction pts with
    | nil => intro cL cH; exact ⟨le_rfl, le_rfl, fun _ h => by cases h⟩
    | cons hd tl ih =>
      intro cL cH
      unfold buildBoxBounds.minMaxDots
      set d := v2Dot hd uIv
      set nLo := if d.1 < cL then d.1 else cL
      set nHi := if d.2 > cH then d.2 else cH
      have hrec := ih nLo nHi
      have hL1 : nLo ≤ cL := by dsimp only [nLo]; split_ifs <;> omega
      have hL2 : nLo ≤ d.1 := by dsimp only [nLo]; split_ifs <;> omega
      have hH1 : cH ≤ nHi := by dsimp only [nHi]; split_ifs <;> omega
      have hH2 : d.2 ≤ nHi := by dsimp only [nHi]; split_ifs <;> omega
      refine ⟨hrec.1.trans hL1, hH1.trans hrec.2.1, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | htl
      · exact ⟨hrec.1.trans hL2, hH2.trans hrec.2.1⟩
      · exact hrec.2.2 q htl
  have happly : ∀ (uReal : Plane) (uIv : Vec2Iv) (sets : List (List Vec2Iv)) (lj hj : Int),
      ‖uReal‖ = 1 → inVec2 uReal uIv →
      (∀ pts ∈ sets, ∃ p ∈ O, InBoxHull p pts) →
      (lj : ℝ) / (ONE : ℝ) ≤ supportFn O uReal →
      supportFn O uReal ≤ (hj : ℝ) / (ONE : ℝ) →
      ((buildBoxBounds.applySets uIv sets lj hj).1 : ℝ) / (ONE : ℝ) ≤ supportFn O uReal ∧
      supportFn O uReal ≤ ((buildBoxBounds.applySets uIv sets lj hj).2 : ℝ) / (ONE : ℝ) := by
    intro uReal uIv sets
    induction sets with
    | nil => intro lj hj _ _ _ h1 h2; exact ⟨h1, h2⟩
    | cons pts rest ih =>
      intro lj hj hu1 huIv hsets h1 h2
      have hrest : ∀ ps ∈ rest, ∃ p ∈ O, InBoxHull p ps := fun ps hps => hsets ps (List.mem_cons_of_mem _ hps)
      cases pts with
      | nil => exact ih lj hj hu1 huIv hrest h1 h2
      | cons p0 ps =>
        obtain ⟨p, hpO, _, hbox_p⟩ := hsets (p0 :: ps) List.mem_cons_self
        obtain ⟨⟨qL, hqL, hdL⟩, ⟨qH, hqH, hdH⟩⟩ := hbox_p uReal uIv huIv
        unfold buildBoxBounds.applySets
        set d0 := v2Dot p0 uIv
        set mm := buildBoxBounds.minMaxDots uIv ps d0.1 d0.2
        have hmm := hminMax uIv ps d0.1 d0.2
        have hmm_L : mm.1 ≤ (v2Dot qL uIv).1 := by
          rcases List.mem_cons.mp hqL with rfl | htl
          · exact hmm.1
          · exact (hmm.2.2 qL htl).1
        have hmm_H : (v2Dot qH uIv).2 ≤ mm.2 := by
          rcases List.mem_cons.mp hqH with rfl | htl
          · exact hmm.2.1
          · exact (hmm.2.2 qH htl).2
        have hL_le : (mm.1 : ℝ) / (ONE : ℝ) ≤ supportFn O uReal := by
          have hq : (mm.1 : ℝ) / (ONE : ℝ) ≤ ((v2Dot qL uIv).1 : ℝ) / (ONE : ℝ) := by
            rw [div_le_div_iff_of_pos_right hO1]; exact_mod_cast hmm_L
          exact hq.trans (hdL.trans (hO.dot2_le_supportFn uReal hpO))
        have hH_ge : supportFn O uReal ≤ ((ONE + mm.2 : Int) : ℝ) / (ONE : ℝ) := by
          have hq : ((v2Dot qH uIv).2 : ℝ) / (ONE : ℝ) ≤ (mm.2 : ℝ) / (ONE : ℝ) := by
            rw [div_le_div_iff_of_pos_right hO1]; exact_mod_cast hmm_H
          have hneg : dot2 (-uReal) p ≤ supportFn O (-uReal) := hO.dot2_le_supportFn (-uReal) hpO
          rw [dot2_neg_left] at hneg
          have hcw := hO.constant_width hu1
          have h1R : ((ONE + mm.2 : Int) : ℝ) / (ONE : ℝ) = 1 + (mm.2 : ℝ) / (ONE : ℝ) := by
            push_cast; rw [add_div, div_self hO1.ne']
          linarith only [hq, hdH, hneg, hcw, h1R]
        have hnL : ((if mm.1 > lj then mm.1 else lj : Int) : ℝ) / (ONE : ℝ) ≤ supportFn O uReal := by
          split_ifs <;> assumption
        have hnH : supportFn O uReal ≤ ((if ONE + mm.2 < hj then ONE + mm.2 else hj : Int) : ℝ) / (ONE : ℝ) := by
          split_ifs <;> assumption
        exact ih _ _ hu1 huIv hrest hnL hnH
  have hgo : ∀ (j0 : Nat) (es : List AngEntry) (accLo accHi : List Int),
      (∀ k : Fin es.length,
        let e := es[k.1]'k.2
        let u := unitVec (degToRad e.1.1 e.1.2)
        inVec2 u e.2.1 ∧
        supportFn O u ≤ (e.2.2.1.1 : ℝ) / (ONE : ℝ) ∧
        supportFn O (-u) ≤ (e.2.2.1.2 : ℝ) / (ONE : ℝ)) →
      (∀ k : Fin es.length, j0 + k.1 = idxDp.1 →
        if idxDp.2 then 1 / 2 ≤ supportFn O (unitVec (degToRad (es[k.1]'k.2).1.1 (es[k.1]'k.2).1.2))
        else supportFn O (unitVec (degToRad (es[k.1]'k.2).1.1 (es[k.1]'k.2).1.2)) ≤ 1 / 2) →
      (∀ k : Fin es.length, j0 + k.1 = idxFp.1 →
        if idxFp.2 then 1 / 2 ≤ supportFn O (unitVec (degToRad (es[k.1]'k.2).1.1 (es[k.1]'k.2).1.2))
        else supportFn O (unitVec (degToRad (es[k.1]'k.2).1.1 (es[k.1]'k.2).1.2)) ≤ 1 / 2) →
      let r := buildBoxBounds.go ptSets idxDp idxFp j0 es accLo accHi
      (∀ i : Nat, (hi : i < accLo.length) → r.1[i]'(by rw [(buildBoxBounds_go_length ptSets idxDp idxFp j0 es accLo accHi).1]; omega) = accLo.reverse[i]'(by simp [hi])) ∧
      (∀ i : Nat, (hi : i < accHi.length) → r.2[i]'(by rw [(buildBoxBounds_go_length ptSets idxDp idxFp j0 es accLo accHi).2]; omega) = accHi.reverse[i]'(by simp [hi])) ∧
      (∀ k : Fin es.length,
        ((r.1[accLo.length + k.1]'(by rw [(buildBoxBounds_go_length ptSets idxDp idxFp j0 es accLo accHi).1]; omega) : Int) : ℝ) / (ONE : ℝ) ≤
          supportFn O (unitVec (degToRad (es[k.1]'k.2).1.1 (es[k.1]'k.2).1.2)) ∧
        supportFn O (unitVec (degToRad (es[k.1]'k.2).1.1 (es[k.1]'k.2).1.2)) ≤
          ((r.2[accHi.length + k.1]'(by rw [(buildBoxBounds_go_length ptSets idxDp idxFp j0 es accLo accHi).2]; omega) : Int) : ℝ) / (ONE : ℝ)) := by
    intro j0 es
    induction es generalizing j0 with
    | nil =>
      intro accLo accHi _ _ _
      refine ⟨fun i hi => by simp [buildBoxBounds.go], fun i hi => by simp [buildBoxBounds.go],
              fun k => by exact Fin.elim0 k⟩
    | cons e rest ih =>
      intro accLo accHi he hD hF
      have he0 := he ⟨0, by simp⟩
      set u0 := unitVec (degToRad e.1.1 e.1.2)
      have hu0_norm : ‖u0‖ = 1 := norm_unitVec _
      have hlj0 : ((ONE - e.2.2.1.2 : Int) : ℝ) / (ONE : ℝ) ≤ supportFn O u0 := by
        have hcw := hO.constant_width hu0_norm
        have hneg_le : supportFn O (-u0) ≤ (e.2.2.1.2 : ℝ) / (ONE : ℝ) := he0.2.2
        have hsub : ((ONE - e.2.2.1.2 : Int) : ℝ) / (ONE : ℝ) = 1 - (e.2.2.1.2 : ℝ) / (ONE : ℝ) := by
          push_cast; rw [sub_div, div_self hO1.ne']
        linarith only [hneg_le, hcw, hsub]
      have hbh := happly u0 e.2.1 ptSets (ONE - e.2.2.1.2) e.2.2.1.1 hu0_norm he0.1 hpts hlj0 he0.2.1
      set bh := buildBoxBounds.applySets e.2.1 ptSets (ONE - e.2.2.1.2) e.2.2.1.1
      set l1 := if j0 == idxDp.1 && idxDp.2 && HALF_IV.1 > bh.1 then HALF_IV.1 else bh.1
      set mutLo := if j0 == idxFp.1 && idxFp.2 && HALF_IV.1 > l1 then HALF_IV.1 else l1
      set h1 := if j0 == idxDp.1 && !idxDp.2 && HALF_IV.2 < bh.2 then HALF_IV.2 else bh.2
      set mutHi := if j0 == idxFp.1 && !idxFp.2 && HALF_IV.2 < h1 then HALF_IV.2 else h1
      have hmutLo : (mutLo : ℝ) / (ONE : ℝ) ≤ supportFn O u0 := by
        have hl1 : (l1 : ℝ) / (ONE : ℝ) ≤ supportFn O u0 := by
          dsimp only [l1]; split_ifs with hc
          · simp only [Bool.and_eq_true, beq_iff_eq] at hc
            have h := hD ⟨0, by simp⟩ (by simpa using hc.1.1)
            rw [hc.1.2] at h; simp only [↓reduceIte, List.getElem_cons_zero] at h
            rw [hhalf_eq.1]; exact h
          · exact hbh.1
        dsimp only [mutLo]; split_ifs with hc
        · simp only [Bool.and_eq_true, beq_iff_eq] at hc
          have h := hF ⟨0, by simp⟩ (by simpa using hc.1.1)
          rw [hc.1.2] at h; simp only [↓reduceIte, List.getElem_cons_zero] at h
          rw [hhalf_eq.1]; exact h
        · exact hl1
      have hmutHi : supportFn O u0 ≤ (mutHi : ℝ) / (ONE : ℝ) := by
        have hh1 : supportFn O u0 ≤ (h1 : ℝ) / (ONE : ℝ) := by
          dsimp only [h1]; split_ifs with hc
          · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
            have h := hD ⟨0, by simp⟩ (by simpa using hc.1.1)
            rw [hc.1.2] at h; simp only [Bool.false_eq_true, ↓reduceIte, List.getElem_cons_zero] at h
            rw [hhalf_eq.2]; exact h
          · exact hbh.2
        dsimp only [mutHi]; split_ifs with hc
        · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
          have h := hF ⟨0, by simp⟩ (by simpa using hc.1.1)
          rw [hc.1.2] at h; simp only [Bool.false_eq_true, ↓reduceIte, List.getElem_cons_zero] at h
          rw [hhalf_eq.2]; exact h
        · exact hh1
      have hrec := ih (j0 + 1) (mutLo :: accLo) (mutHi :: accHi)
        (fun k => he ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩)
        (fun k hk => hD ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ (by dsimp only; omega))
        (fun k hk => hF ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ (by dsimp only; omega))
      have hstep : buildBoxBounds.go ptSets idxDp idxFp j0 (e :: rest) accLo accHi =
          buildBoxBounds.go ptSets idxDp idxFp (j0 + 1) rest (mutLo :: accLo) (mutHi :: accHi) := rfl
      refine ⟨?_, ?_, ?_⟩
      · intro i hi; simp only [hstep, hrec.1 i (by simp; omega), List.reverse_cons, List.getElem_append_left, List.length_reverse, hi]
      · intro i hi; simp only [hstep, hrec.2.1 i (by simp; omega), List.reverse_cons, List.getElem_append_left, List.length_reverse, hi]
      · rintro ⟨kn, hk_lt⟩
        cases kn with
        | zero =>
          have hL := hrec.1 accLo.length (by simp)
          have hH := hrec.2.1 accHi.length (by simp)
          have hLe : (buildBoxBounds.go ptSets idxDp idxFp (j0 + 1) rest (mutLo :: accLo) (mutHi :: accHi)).1[accLo.length + 0]'(by rw [(buildBoxBounds_go_length _ _ _ _ _ _ _).1]; simp; omega) = mutLo := by
            simpa [List.reverse_cons, List.getElem_append_right] using hL
          have hHe : (buildBoxBounds.go ptSets idxDp idxFp (j0 + 1) rest (mutLo :: accLo) (mutHi :: accHi)).2[accHi.length + 0]'(by rw [(buildBoxBounds_go_length _ _ _ _ _ _ _).2]; simp; omega) = mutHi := by
            simpa [List.reverse_cons, List.getElem_append_right] using hH
          simp only [hstep, hLe, hHe, List.getElem_cons_zero]
          exact ⟨hmutLo, hmutHi⟩
        | succ k' =>
          have h2 := hrec.2.2 ⟨k', by simp at hk_lt; omega⟩
          have heL : (mutLo :: accLo).length + k' = accLo.length + (k' + 1) := by simp; omega
          have heH : (mutHi :: accHi).length + k' = accHi.length + (k' + 1) := by simp; omega
          simp only [hstep, ← heL, ← heH, List.getElem_cons_succ]
          exact h2
  have hres := hgo 0 entries [] [] hent (fun j hj => hDp j (by simpa using hj)) (fun j hj => hFp j (by simpa using hj))
  refine ⟨(buildBoxBounds_length entries ptSets idxDp idxFp).1, (buildBoxBounds_length entries ptSets idxDp idxFp).2, ?_⟩
  intro j; simpa [buildBoxBounds] using hres.2.2 j


theorem evalBetaPadded_sound {O : Set Plane} (hO : IsOrbiform O) (hOhex : O ⊆ regHex)
    {angTable entries : List AngEntry}
    (htab : ∀ e ∈ angTable, 0 < e.1.2 ∧ inVec2 (unitVec (degToRad e.1.1 e.1.2)) e.2.1)
    {lo hi : List Int} {cm cp c0r : List Iv}
    (hM2 : 2 ≤ entries.length)
    (hlo_len : lo.length = entries.length) (hhi_len : hi.length = entries.length)
    (hcm_len : cm.length = entries.length) (hcp_len : cp.length = entries.length) (hc0_len : c0r.length = entries.length)
    (hbox : ∀ j : Fin entries.length,
      ((lo[j.1]'(by omega) : Int) : ℝ) / (ONE : ℝ) ≤
        supportFn O (unitVec (degToRad (entries[j.1]'j.2).1.1 (entries[j.1]'j.2).1.2)) ∧
      supportFn O (unitVec (degToRad (entries[j.1]'j.2).1.1 (entries[j.1]'j.2).1.2)) ≤
        ((hi[j.1]'(by omega) : Int) : ℝ) / (ONE : ℝ))
    (htri : ∀ j : Fin entries.length,
      let uReal : Fin entries.length → Plane := fun i => unitVec (degToRad (entries[i.1]'i.2).1.1 (entries[i.1]'i.2).1.2)
      let uPrev : Plane := if j.1 = 0 then -uReal ⟨entries.length - 1, by omega⟩ else uReal ⟨j.1 - 1, by omega⟩
      let uCurr : Plane := uReal j
      let uNext : Plane := if h1 : j.1 + 1 < entries.length then uReal ⟨j.1 + 1, h1⟩ else -uReal ⟨0, by omega⟩
      inIv (cross2 uCurr uNext) (cm[j.1]'(by omega)) ∧
      inIv (cross2 uPrev uCurr) (cp[j.1]'(by omega)) ∧
      inIv (cross2 uPrev uNext) (c0r[j.1]'(by omega)) ∧
      0 < (cm[j.1]'(by omega)).1 ∧ 0 < (cp[j.1]'(by omega)).1 ∧ 0 < (c0r[j.1]'(by omega)).1)
    {mode : Nat} {midNum : Int} {midDen : Nat} (hmidD : 0 < midDen)
    {halfRad : Iv} (hhR_nn : 0 ≤ halfRad.1)
    {betaNum : Int} {betaDen : Nat} (hbD : 0 < betaDen) {bc : BetaCert}
    (hok : (evalBetaPadded angTable entries entries.length lo hi cm cp c0r mode midNum midDen halfRad betaNum betaDen bc).2 = true)
    {φ t_rad : ℝ} {tr : Plane}
    (_hT0 : hexDiscrepancy O φ = 0)
    (htr : ∀ γ : ℝ, hAng (transIso tr '' (rotIso φ '' O)) γ =
        hAng O (γ - φ)
        - (Real.cos γ - Real.sin γ / Real.sqrt 3) * (hAng O (-φ) - 1 / 2)
        - (2 * Real.sin γ / Real.sqrt 3) * (hAng O (Real.pi / 3 - φ) - 1 / 2))
    (htr2 : ∀ γ : ℝ, hAng (transIso tr '' (rotIso φ '' O)) γ =
        hAng O (γ - φ)
        - (Real.cos γ + Real.sin γ / Real.sqrt 3) * (hAng O (Real.pi / 3 - φ) - 1 / 2)
        - (-Real.cos γ + Real.sin γ / Real.sqrt 3) * (hAng O (2 * Real.pi / 3 - φ) - 1 / 2))
    (hdist : |φ - degToRad midNum midDen| ≤ t_rad) (ht_in : inIv t_rad halfRad) :
    hAng (modeIso mode '' (transIso tr '' (rotIso φ '' O))) (degToRad betaNum betaDen) ≤
      ((evalBetaPadded angTable entries entries.length lo hi cm cp c0r mode midNum midDen halfRad betaNum betaDen bc).1 : ℝ) / (ONE : ℝ) := by
  have hO1 := one_pos_R
  have hO_rad : ∀ p ∈ O, ‖p‖ ≤ 1 / Real.sqrt 3 := fun p hp => regHex_norm_le (hOhex hp)
  have hinv_s3_nn : 0 ≤ INV_S3_IV.1 := by unfold INV_S3_IV; decide
  have hinv_s3_pos : (0 : ℝ) ≤ 1 / Real.sqrt 3 := by positivity
  set M := entries.length
  let uReal : Fin M → Plane := fun i => unitVec (degToRad (entries[i.1]'i.2).1.1 (entries[i.1]'i.2).1.2)
  have hunit : ∀ j : Fin M, ‖uReal j‖ = 1 := fun j => norm_unitVec _
  set gd := modeGammaDeg mode betaNum betaDen
  have hgd_den : 0 < gd.2 := by
    dsimp only [gd, modeGammaDeg]; split_ifs <;> exact hbD
  have hmode_eq := hAng_modeIso ((hO.image_isometry (rotIso φ)).image_isometry (transIso tr)) mode betaNum hbD
  rw [hmode_eq]
  set γ : ℝ := degToRad gd.1 gd.2
  set mid : ℝ := degToRad midNum midDen
  have hmidD_R : (midDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hmidD)
  have hgdD_R : (gd.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hgd_den)
  have hgm_eq : degToRad (gd.1 * Int.ofNat midDen - midNum * Int.ofNat gd.2) (gd.2 * midDen) = γ - mid := by
    unfold γ mid degToRad; simp only [Int.ofNat_eq_natCast]; push_cast; field_simp [hmidD_R, hgdD_R]
  have h0m_eq : degToRad (-midNum) midDen = -mid := by
    unfold mid degToRad; push_cast; ring
  have h60m_eq : degToRad (60 * Int.ofNat midDen - midNum) midDen = Real.pi / 3 - mid := by
    unfold mid degToRad; simp only [Int.ofNat_eq_natCast]; push_cast; field_simp [hmidD_R]; ring
  have h120m_eq : degToRad (120 * Int.ofNat midDen - midNum) midDen = 2 * Real.pi / 3 - mid := by
    unfold mid degToRad; simp only [Int.ofNat_eq_natCast]; push_cast; field_simp [hmidD_R]; ring
  unfold evalBetaPadded at hok ⊢
  dsimp only at hok ⊢
  cases hge : angTable[bc.2.1]? with
  | none => simp [hge] at hok
  | some ge =>
    simp only [hge] at hok ⊢
    have hge_mem : ge ∈ angTable := List.mem_of_getElem? hge
    have hge_in := (htab ge hge_mem).2
    have hgd_match : ratDegEqMod360 (modeGammaDeg mode betaNum betaDen).1 (modeGammaDeg mode betaNum betaDen).2 ge.1.1 ge.1.2 = true := by
      by_contra h
      have hbf : ratDegEqMod360 (modeGammaDeg mode betaNum betaDen).1 (modeGammaDeg mode betaNum betaDen).2 ge.1.1 ge.1.2 = false := Bool.eq_false_iff.mpr h
      simp [hbf] at hok
    simp only [hgd_match, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    have hγ_vec := (ratDegEqMod360_sound hgd_match).2.2
    have hcg_in : inIv (Real.cos γ) ge.2.1.1 := by
      have hr := congrArg Complex.re hγ_vec
      change Real.cos γ = Real.cos (degToRad ge.1.1 ge.1.2) at hr
      rw [hr]; exact hge_in.1
    have hsg_in : inIv (Real.sin γ) ge.2.1.2 := by
      have hi := congrArg Complex.im hγ_vec
      change Real.sin γ = Real.sin (degToRad ge.1.1 ge.1.2) at hi
      rw [hi]; exact hge_in.2
    set col0 := bc.2.2.1.1; set col1 := bc.2.2.1.2.1; set col2 := bc.2.2.1.2.2
    let hFull : Fin (2 * M) → ℝ := fun k =>
      if hk : k.1 < M then supportFn O (uReal ⟨k.1, hk⟩) else supportFn O (-uReal ⟨k.1 - M, by omega⟩)
    have hcol_val : ∀ (col : Nat) (dN : Int) (dD : Nat),
        checkLocalAngleCol entries M col dN dD = true →
        ∃ hlt : col < 2 * M, hFull ⟨col, hlt⟩ = hAng O (degToRad dN dD) := by
      intro col dN dD hc
      obtain ⟨hlt, _, hu⟩ := checkLocalAngleCol_sound hc
      refine ⟨hlt, ?_⟩
      dsimp only [hFull, hAng]
      dsimp only at hu
      by_cases h1 : col < M
      · simp only [show col < entries.length from h1, ↓reduceDIte] at hu
        simp only [h1, ↓reduceDIte]; rw [hu]
      · simp only [show ¬ col < entries.length from h1, ↓reduceDIte] at hu
        simp only [h1, ↓reduceDIte]; rw [hu]
    have hlip_bound : ∀ (c1R c2R : ℝ) (c1Iv c2Iv : Iv) (θ1 θ2 : ℝ) (c0t : Iv)
        (ok0 ok1 ok2 : Bool) (hcol0 : checkLocalAngleCol entries M col0 (gd.1 * Int.ofNat midDen - midNum * Int.ofNat gd.2) (gd.2 * midDen) = true)
        (hcol1 : ∃ hlt : col1 < 2 * M, hFull ⟨col1, hlt⟩ = hAng O θ1)
        (hcol2 : ∃ hlt : col2 < 2 * M, hFull ⟨col2, hlt⟩ = hAng O θ2)
        (hc1_in : inIv c1R c1Iv) (hc2_in : inIv c2R c2Iv)
        (hc0_in : inIv (-(c1R + c2R) / 2) c0t)
        (hdr_ok : (evalDualCyclic M lo hi cm cp c0r [(col0, ONE_IV), (col1, c1Iv), (col2, c2Iv)] c0t bc.2.2.2).2 = true),
        hAng O (γ - φ) + c1R * (hAng O (θ1 + (mid - φ)) - 1 / 2) + c2R * (hAng O (θ2 + (mid - φ)) - 1 / 2) ≤
          (((evalDualCyclic M lo hi cm cp c0r [(col0, ONE_IV), (col1, c1Iv), (col2, c2Iv)] c0t bc.2.2.2).1 +
            (ivMulPos (ivMulPos (ONE + ivAbsHi c1Iv + ivAbsHi c2Iv, ONE + ivAbsHi c1Iv + ivAbsHi c2Iv) INV_S3_IV) halfRad).2 : Int) : ℝ) / (ONE : ℝ) := by
      intro c1R c2R c1Iv c2Iv θ1 θ2 c0t _ _ _ hcol0 ⟨hlt1, hF1⟩ ⟨hlt2, hF2⟩ hc1_in hc2_in hc0_in hdr_ok
      obtain ⟨hlt0, hF0⟩ := hcol_val col0 _ _ hcol0
      rw [hgm_eq] at hF0
      set cVals : List (Nat × ℝ) := [(col0, 1), (col1, c1R), (col2, c2R)]
      have hdual := evalDualCyclic_sound hO hM2 uReal hunit hlo_len hhi_len hcm_len hcp_len hc0_len
        hc0_in (by rfl : [(col0, ONE_IV), (col1, c1Iv), (col2, c2Iv)].length = cVals.length)
        (by
          intro i hi
          have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
          rcases hi3 with rfl | rfl | rfl
          · exact ⟨rfl, hlt0, inIv_one⟩
          · exact ⟨rfl, hlt1, hc1_in⟩
          · exact ⟨rfl, hlt2, hc2_in⟩)
        hbox htri hdr_ok
      have hsum_eval : -(c1R + c2R) / 2 + ∑ i ∈ Finset.range cVals.length,
          (if hi_i : i < cVals.length then
            (cVals[i]'hi_i).2 * hFull ⟨(cVals[i]'hi_i).1, by
              have : i = 0 ∨ i = 1 ∨ i = 2 := by simp [cVals] at hi_i; omega
              rcases this with rfl | rfl | rfl <;> assumption⟩
          else 0) =
          hAng O (γ - mid) + c1R * (hAng O θ1 - 1 / 2) + c2R * (hAng O θ2 - 1 / 2) := by
        simp only [cVals, List.length_cons, List.length_nil, Nat.reduceAdd,
          Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        simp only [Nat.lt_succ_self, Nat.zero_lt_succ, (by decide : 1 < 3), ↓reduceDIte,
          List.getElem_cons_zero, List.getElem_cons_succ, hF0, hF1, hF2]
        ring
      have hmid_le : hAng O (γ - mid) + c1R * (hAng O θ1 - 1 / 2) + c2R * (hAng O θ2 - 1 / 2) ≤
          ((evalDualCyclic M lo hi cm cp c0r [(col0, ONE_IV), (col1, c1Iv), (col2, c2Iv)] c0t bc.2.2.2).1 : ℝ) / (ONE : ℝ) := by
        rw [← hsum_eval]; exact hdual
      have h0_dev : |hAng O (γ - φ) - hAng O (γ - mid)| ≤ (1 / Real.sqrt 3) * |φ - mid| := by
        have h := hO.abs_hAng_sub_le hinv_s3_pos hO_rad (γ - φ) (γ - mid)
        have heq : |(γ - φ) - (γ - mid)| = |φ - mid| := by
          rw [show (γ - φ) - (γ - mid) = -(φ - mid) by ring, abs_neg]
        rwa [heq] at h
      have h1_dev : |hAng O (θ1 + (mid - φ)) - hAng O θ1| ≤ (1 / Real.sqrt 3) * |φ - mid| := by
        have h := hO.abs_hAng_sub_le hinv_s3_pos hO_rad (θ1 + (mid - φ)) θ1
        have heq : |(θ1 + (mid - φ)) - θ1| = |φ - mid| := by
          rw [show (θ1 + (mid - φ)) - θ1 = -(φ - mid) by ring, abs_neg]
        rwa [heq] at h
      have h2_dev : |hAng O (θ2 + (mid - φ)) - hAng O θ2| ≤ (1 / Real.sqrt 3) * |φ - mid| := by
        have h := hO.abs_hAng_sub_le hinv_s3_pos hO_rad (θ2 + (mid - φ)) θ2
        have heq : |(θ2 + (mid - φ)) - θ2| = |φ - mid| := by
          rw [show (θ2 + (mid - φ)) - θ2 = -(φ - mid) by ring, abs_neg]
        rwa [heq] at h
      have hdiff_le : (hAng O (γ - φ) + c1R * (hAng O (θ1 + (mid - φ)) - 1 / 2) + c2R * (hAng O (θ2 + (mid - φ)) - 1 / 2)) -
          (hAng O (γ - mid) + c1R * (hAng O θ1 - 1 / 2) + c2R * (hAng O θ2 - 1 / 2)) ≤
          (1 + |c1R| + |c2R|) * (1 / Real.sqrt 3) * t_rad := by
        have ht0 : hAng O (γ - φ) - hAng O (γ - mid) ≤ (1 / Real.sqrt 3) * t_rad :=
          (le_abs_self _).trans (h0_dev.trans (mul_le_mul_of_nonneg_left hdist hinv_s3_pos))
        have ht1 : c1R * (hAng O (θ1 + (mid - φ)) - hAng O θ1) ≤ |c1R| * ((1 / Real.sqrt 3) * t_rad) := by
          calc c1R * (hAng O (θ1 + (mid - φ)) - hAng O θ1)
              ≤ |c1R * (hAng O (θ1 + (mid - φ)) - hAng O θ1)| := le_abs_self _
            _ = |c1R| * |hAng O (θ1 + (mid - φ)) - hAng O θ1| := abs_mul _ _
            _ ≤ |c1R| * ((1 / Real.sqrt 3) * t_rad) :=
                mul_le_mul_of_nonneg_left (h1_dev.trans (mul_le_mul_of_nonneg_left hdist hinv_s3_pos)) (abs_nonneg _)
        have ht2 : c2R * (hAng O (θ2 + (mid - φ)) - hAng O θ2) ≤ |c2R| * ((1 / Real.sqrt 3) * t_rad) := by
          calc c2R * (hAng O (θ2 + (mid - φ)) - hAng O θ2)
              ≤ |c2R * (hAng O (θ2 + (mid - φ)) - hAng O θ2)| := le_abs_self _
            _ = |c2R| * |hAng O (θ2 + (mid - φ)) - hAng O θ2| := abs_mul _ _
            _ ≤ |c2R| * ((1 / Real.sqrt 3) * t_rad) :=
                mul_le_mul_of_nonneg_left (h2_dev.trans (mul_le_mul_of_nonneg_left hdist hinv_s3_pos)) (abs_nonneg _)
        linarith only [ht0, ht1, ht2]
      have hL_in : inIv ((1 + (ivAbsHi c1Iv : ℝ) / (ONE : ℝ) + (ivAbsHi c2Iv : ℝ) / (ONE : ℝ)) * (1 / Real.sqrt 3) * t_rad)
          (ivMulPos (ivMulPos (ONE + ivAbsHi c1Iv + ivAbsHi c2Iv, ONE + ivAbsHi c1Iv + ivAbsHi c2Iv) INV_S3_IV) halfRad) := by
        have hsum_in : inIv (1 + (ivAbsHi c1Iv : ℝ) / (ONE : ℝ) + (ivAbsHi c2Iv : ℝ) / (ONE : ℝ))
            (ONE + ivAbsHi c1Iv + ivAbsHi c2Iv, ONE + ivAbsHi c1Iv + ivAbsHi c2Iv) := by
          have heq : 1 + (ivAbsHi c1Iv : ℝ) / (ONE : ℝ) + (ivAbsHi c2Iv : ℝ) / (ONE : ℝ) =
              ((ONE + ivAbsHi c1Iv + ivAbsHi c2Iv : Int) : ℝ) / (ONE : ℝ) := by
            push_cast; field_simp [hO1.ne']
          rw [heq]; exact ⟨le_rfl, le_rfl⟩
        exact inIv_mulPos (inIv_mulPos hsum_in inv_sqrt3_in_INV_S3_IV hinv_s3_nn) ht_in hhR_nn
      have hab1 := abs_le_ivAbsHi hc1_in
      have hab2 := abs_le_ivAbsHi hc2_in
      have ht_nn : 0 ≤ t_rad := le_trans (abs_nonneg _) hdist
      have hlip_le : (1 + |c1R| + |c2R|) * (1 / Real.sqrt 3) * t_rad ≤
          ((ivMulPos (ivMulPos (ONE + ivAbsHi c1Iv + ivAbsHi c2Iv, ONE + ivAbsHi c1Iv + ivAbsHi c2Iv) INV_S3_IV) halfRad).2 : ℝ) / (ONE : ℝ) := by
        have h1 : (1 + |c1R| + |c2R|) * (1 / Real.sqrt 3) * t_rad ≤
            (1 + (ivAbsHi c1Iv : ℝ) / (ONE : ℝ) + (ivAbsHi c2Iv : ℝ) / (ONE : ℝ)) * (1 / Real.sqrt 3) * t_rad := by
          have hfac : 0 ≤ (1 / Real.sqrt 3) * t_rad := mul_nonneg hinv_s3_pos ht_nn
          have hadd : 1 + |c1R| + |c2R| ≤ 1 + (ivAbsHi c1Iv : ℝ) / (ONE : ℝ) + (ivAbsHi c2Iv : ℝ) / (ONE : ℝ) := by
            linarith only [hab1, hab2]
          nlinarith only [hadd, hfac]
        exact h1.trans hL_in.2
      push_cast; rw [add_div]
      linarith only [hmid_le, hdiff_le, hlip_le]
    by_cases hf1 : (bc.1 == 1) = true
    ·
      simp only [hf1, ↓reduceIte] at hok ⊢
      set okCond1 : Bool :=
        !checkLocalAngleCol entries M col0 (gd.1 * Int.ofNat midDen - midNum * Int.ofNat gd.2) (gd.2 * midDen) ||
        !checkLocalAngleCol entries M col1 (-midNum) midDen ||
        !checkLocalAngleCol entries M col2 (60 * Int.ofNat midDen - midNum) midDen
      have hok1_f : okCond1 = false := by
        cases hc1 : okCond1
        · rfl
        · change (if okCond1 = true then (0, false) else _).2 = true at hok
          rw [hc1] at hok; simp at hok
      have hok012 : checkLocalAngleCol entries M col0 (gd.1 * Int.ofNat midDen - midNum * Int.ofNat gd.2) (gd.2 * midDen) = true ∧
          checkLocalAngleCol entries M col1 (-midNum) midDen = true ∧
          checkLocalAngleCol entries M col2 (60 * Int.ofNat midDen - midNum) midDen = true := by
        dsimp only [okCond1] at hok1_f
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hok1_f
        exact ⟨hok1_f.1.1, hok1_f.1.2, hok1_f.2⟩
      change (if okCond1 = true then (0, false) else _).2 = true at hok
      rw [hok1_f] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
      change _ ≤ (((if okCond1 = true then (0, false) else _).1 : Int) : ℝ) / (ONE : ℝ)
      rw [hok1_f]; simp only [Bool.false_eq_true, ↓reduceIte]
      set c1R := -(Real.cos γ - Real.sin γ * (1 / Real.sqrt 3))
      set c2R := -((Real.sin γ * (1 / Real.sqrt 3)) * 2)
      have hc1_in : inIv c1R (ivNeg (ivSub ge.2.1.1 (ivMulPos ge.2.1.2 INV_S3_IV))) :=
        inIv_neg (inIv_sub hcg_in (inIv_mulPos hsg_in inv_sqrt3_in_INV_S3_IV hinv_s3_nn))
      have hc2_in : inIv c2R (ivNeg (ivScaleInt (ivMulPos ge.2.1.2 INV_S3_IV) 2)) :=
        inIv_neg (by simpa using inIv_scaleInt (inIv_mulPos hsg_in inv_sqrt3_in_INV_S3_IV hinv_s3_nn) 2)
      have hc0_in : inIv (-(c1R + c2R) / 2)
          (ivNeg (ivDivNat (ivAdd (ivNeg (ivSub ge.2.1.1 (ivMulPos ge.2.1.2 INV_S3_IV)))
                                  (ivNeg (ivScaleInt (ivMulPos ge.2.1.2 INV_S3_IV) 2))) 2)) := by
        rw [show -(c1R + c2R) / 2 = -((c1R + c2R) / ((2 : Nat) : ℝ)) by push_cast; ring]
        exact inIv_neg (inIv_divNat (inIv_add hc1_in hc2_in) (by decide : 0 < 2))
      obtain ⟨hlt1, hF1⟩ := hcol_val col1 _ _ hok012.2.1; rw [h0m_eq] at hF1
      obtain ⟨hlt2, hF2⟩ := hcol_val col2 _ _ hok012.2.2; rw [h60m_eq] at hF2
      have hres := hlip_bound c1R c2R _ _ (-mid) (Real.pi / 3 - mid) _ true true true
        hok012.1 ⟨hlt1, hF1⟩ ⟨hlt2, hF2⟩ hc1_in hc2_in hc0_in hok
      have hformula : hAng (transIso tr '' (rotIso φ '' O)) γ =
          hAng O (γ - φ) + c1R * (hAng O (-mid + (mid - φ)) - 1 / 2) +
          c2R * (hAng O ((Real.pi / 3 - mid) + (mid - φ)) - 1 / 2) := by
        rw [htr γ, show -mid + (mid - φ) = -φ by ring,
          show (Real.pi / 3 - mid) + (mid - φ) = Real.pi / 3 - φ by ring]
        dsimp only [c1R, c2R]; ring
      rw [hformula]; exact hres
    · have hf1_f : (bc.1 == 1) = false := Bool.eq_false_iff.mpr hf1
      simp only [hf1_f, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      by_cases hf2 : (bc.1 == 2) = true
      ·
        simp only [hf2, ↓reduceIte] at hok ⊢
        set okCond2 : Bool :=
          !checkLocalAngleCol entries M col0 (gd.1 * Int.ofNat midDen - midNum * Int.ofNat gd.2) (gd.2 * midDen) ||
          !checkLocalAngleCol entries M col1 (60 * Int.ofNat midDen - midNum) midDen ||
          !checkLocalAngleCol entries M col2 (120 * Int.ofNat midDen - midNum) midDen
        have hok2_f : okCond2 = false := by
          cases hc2 : okCond2
          · rfl
          · change (if okCond2 = true then (0, false) else _).2 = true at hok
            rw [hc2] at hok; simp at hok
        have hok012 : checkLocalAngleCol entries M col0 (gd.1 * Int.ofNat midDen - midNum * Int.ofNat gd.2) (gd.2 * midDen) = true ∧
            checkLocalAngleCol entries M col1 (60 * Int.ofNat midDen - midNum) midDen = true ∧
            checkLocalAngleCol entries M col2 (120 * Int.ofNat midDen - midNum) midDen = true := by
          dsimp only [okCond2] at hok2_f
          simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hok2_f
          exact ⟨hok2_f.1.1, hok2_f.1.2, hok2_f.2⟩
        change (if okCond2 = true then (0, false) else _).2 = true at hok
        rw [hok2_f] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
        change _ ≤ (((if okCond2 = true then (0, false) else _).1 : Int) : ℝ) / (ONE : ℝ)
        rw [hok2_f]; simp only [Bool.false_eq_true, ↓reduceIte]
        set c1R := -(Real.cos γ + Real.sin γ * (1 / Real.sqrt 3))
        set c2R := -(-Real.cos γ + Real.sin γ * (1 / Real.sqrt 3))
        have hc1_in : inIv c1R (ivNeg (ivAdd ge.2.1.1 (ivMulPos ge.2.1.2 INV_S3_IV))) :=
          inIv_neg (inIv_add hcg_in (inIv_mulPos hsg_in inv_sqrt3_in_INV_S3_IV hinv_s3_nn))
        have hc2_in : inIv c2R (ivNeg (ivAdd (ivNeg ge.2.1.1) (ivMulPos ge.2.1.2 INV_S3_IV))) :=
          inIv_neg (inIv_add (inIv_neg hcg_in) (inIv_mulPos hsg_in inv_sqrt3_in_INV_S3_IV hinv_s3_nn))
        have hc0_in : inIv (-(c1R + c2R) / 2)
            (ivNeg (ivDivNat (ivAdd (ivNeg (ivAdd ge.2.1.1 (ivMulPos ge.2.1.2 INV_S3_IV)))
                                    (ivNeg (ivAdd (ivNeg ge.2.1.1) (ivMulPos ge.2.1.2 INV_S3_IV)))) 2)) := by
          rw [show -(c1R + c2R) / 2 = -((c1R + c2R) / ((2 : Nat) : ℝ)) by push_cast; ring]
          exact inIv_neg (inIv_divNat (inIv_add hc1_in hc2_in) (by decide : 0 < 2))
        obtain ⟨hlt1, hF1⟩ := hcol_val col1 _ _ hok012.2.1; rw [h60m_eq] at hF1
        obtain ⟨hlt2, hF2⟩ := hcol_val col2 _ _ hok012.2.2; rw [h120m_eq] at hF2
        have hres := hlip_bound c1R c2R _ _ (Real.pi / 3 - mid) (2 * Real.pi / 3 - mid) _ true true true
          hok012.1 ⟨hlt1, hF1⟩ ⟨hlt2, hF2⟩ hc1_in hc2_in hc0_in hok
        have hformula : hAng (transIso tr '' (rotIso φ '' O)) γ =
            hAng O (γ - φ) + c1R * (hAng O ((Real.pi / 3 - mid) + (mid - φ)) - 1 / 2) +
            c2R * (hAng O ((2 * Real.pi / 3 - mid) + (mid - φ)) - 1 / 2) := by
          rw [htr2 γ, show (Real.pi / 3 - mid) + (mid - φ) = Real.pi / 3 - φ by ring,
            show (2 * Real.pi / 3 - mid) + (mid - φ) = 2 * Real.pi / 3 - φ by ring]
          dsimp only [c1R, c2R]; ring
        rw [hformula]; exact hres
      · have hf2_f : (bc.1 == 2) = false := Bool.eq_false_iff.mpr hf2
        simp [hf2_f] at hok


private lemma checkStage4Sub_sep_arith {pl : Vec2Iv × Int} {ch : GammaChord} {u qa qb : Plane}
    (hu_in : inVec2 u pl.1) (hqa : inVec2 qa ch.1) (hqb : inVec2 qb ch.2.1)
    (hch_nn : 0 ≤ ch.2.2)
    (hpl_ok : ((if (v2Dot pl.1 ch.1).1 ≤ (v2Dot pl.1 ch.2.1).1 then (v2Dot pl.1 ch.1).1 else (v2Dot pl.1 ch.2.1).1) -
      divCeil (pl.1.2.2 * ch.2.2) - pl.2 > 0)) :
    (pl.2 : ℝ) / (ONE : ℝ) < min (dot2 u qa) (dot2 u qb) - u.im * ((ch.2.2 : ℝ) / (ONE : ℝ)) := by
  have hO1 := one_pos_R
  set da := (v2Dot pl.1 ch.1).1
  set db := (v2Dot pl.1 ch.2.1).1
  set mn := if da ≤ db then da else db
  set pad := divCeil (pl.1.2.2 * ch.2.2)
  have hda_le : (da : ℝ) / (ONE : ℝ) ≤ dot2 u qa := (inIv_v2Dot hu_in hqa).1
  have hdb_le : (db : ℝ) / (ONE : ℝ) ≤ dot2 u qb := (inIv_v2Dot hu_in hqb).1
  have hmn_le : (mn : ℝ) / (ONE : ℝ) ≤ min (dot2 u qa) (dot2 u qb) := by
    refine le_min ?_ ?_
    · have h1 : mn ≤ da := by dsimp only [mn]; split_ifs <;> omega
      exact (div_le_div_of_nonneg_right (by exact_mod_cast h1) hO1.le).trans hda_le
    · have h2 : mn ≤ db := by dsimp only [mn]; split_ifs <;> omega
      exact (div_le_div_of_nonneg_right (by exact_mod_cast h2) hO1.le).trans hdb_le
  have hpad_ge : u.im * ((ch.2.2 : ℝ) / (ONE : ℝ)) ≤ (pad : ℝ) / (ONE : ℝ) := by
    have hO2 : 0 < (ONE : ℝ) * (ONE : ℝ) := mul_pos hO1 hO1
    have hceil := le_divCeil (pl.1.2.2 * ch.2.2)
    have h1 : ((pl.1.2.2 * ch.2.2 : Int) : ℝ) / ((ONE : ℝ) * (ONE : ℝ)) ≤ (pad : ℝ) / (ONE : ℝ) := by
      rw [div_le_div_iff₀ hO2 hO1]; nlinarith only [hceil, hO1]
    have hch_nn_R : (0 : ℝ) ≤ (ch.2.2 : ℝ) / (ONE : ℝ) := div_nonneg (by exact_mod_cast hch_nn) hO1.le
    have hmul := mul_le_mul_of_nonneg_right hu_in.2.2 hch_nn_R
    have heq : ((pl.1.2.2 : ℝ) / (ONE : ℝ)) * ((ch.2.2 : ℝ) / (ONE : ℝ)) =
        ((pl.1.2.2 * ch.2.2 : Int) : ℝ) / ((ONE : ℝ) * (ONE : ℝ)) := by push_cast; ring
    linarith only [hmul, heq, h1]
  have hstrict : (pl.2 : ℝ) / (ONE : ℝ) < (mn : ℝ) / (ONE : ℝ) - (pad : ℝ) / (ONE : ℝ) := by
    rw [← sub_div, div_lt_div_iff_of_pos_right hO1]
    have : pl.2 < mn - pad := by omega
    exact_mod_cast this
  linarith only [hstrict, hmn_le, hpad_ge]

private lemma checkStage4Sub_buildSeps_sound {O : Set Plane} (hO : IsOrbiform O) (hOhex : O ⊆ regHex)
    {angTable entries : List AngEntry}
    (htab2 : ∀ e ∈ angTable, 0 < e.1.2 ∧ inVec2 (unitVec (degToRad e.1.1 e.1.2)) e.2.1)
    {lh : List Int × List Int} {tri : (List Iv × List Iv × List Iv) × Bool}
    (hM2 : 2 ≤ entries.length)
    (hlh1 : lh.1.length = entries.length) (hlh2 : lh.2.length = entries.length)
    (htri1 : tri.1.1.length = entries.length) (htri2 : tri.1.2.1.length = entries.length)
    (htri3 : tri.1.2.2.length = entries.length)
    (hbox : ∀ j : Fin entries.length,
      ((lh.1[j.1]'(by omega) : Int) : ℝ) / (ONE : ℝ) ≤
        supportFn O (unitVec (degToRad (entries[j.1]'j.2).1.1 (entries[j.1]'j.2).1.2)) ∧
      supportFn O (unitVec (degToRad (entries[j.1]'j.2).1.1 (entries[j.1]'j.2).1.2)) ≤
        ((lh.2[j.1]'(by omega) : Int) : ℝ) / (ONE : ℝ))
    (htri_M : ∀ j : Fin entries.length,
      let uR : Fin entries.length → Plane := fun i => unitVec (degToRad (entries[i.1]'i.2).1.1 (entries[i.1]'i.2).1.2)
      let uPrev : Plane := if j.1 = 0 then -uR ⟨entries.length - 1, by omega⟩ else uR ⟨j.1 - 1, by omega⟩
      let uCurr : Plane := uR j
      let uNext : Plane := if h1 : j.1 + 1 < entries.length then uR ⟨j.1 + 1, h1⟩ else -uR ⟨0, by omega⟩
      inIv (cross2 uCurr uNext) (tri.1.1[j.1]'(by omega)) ∧
      inIv (cross2 uPrev uCurr) (tri.1.2.1[j.1]'(by omega)) ∧
      inIv (cross2 uPrev uNext) (tri.1.2.2[j.1]'(by omega)) ∧
      0 < (tri.1.1[j.1]'(by omega)).1 ∧ 0 < (tri.1.2.1[j.1]'(by omega)).1 ∧ 0 < (tri.1.2.2[j.1]'(by omega)).1)
    {mode : Nat} {midN : Int} {midD : Nat} (hmidD_pos : 0 < midD)
    {halfRad : Iv} (hhR_nn : 0 ≤ halfRad.1)
    {φ t_rad : ℝ} {tr : Plane}
    (hT0 : hexDiscrepancy O φ = 0)
    (htr1 : ∀ γ : ℝ, hAng (transIso tr '' (rotIso φ '' O)) γ =
        hAng O (γ - φ)
        - (Real.cos γ - Real.sin γ / Real.sqrt 3) * (hAng O (-φ) - 1 / 2)
        - (2 * Real.sin γ / Real.sqrt 3) * (hAng O (Real.pi / 3 - φ) - 1 / 2))
    (htr2 : ∀ γ : ℝ, hAng (transIso tr '' (rotIso φ '' O)) γ =
        hAng O (γ - φ)
        - (Real.cos γ + Real.sin γ / Real.sqrt 3) * (hAng O (Real.pi / 3 - φ) - 1 / 2)
        - (-Real.cos γ + Real.sin γ / Real.sqrt 3) * (hAng O (2 * Real.pi / 3 - φ) - 1 / 2))
    (hdist : |φ - degToRad midN midD| ≤ t_rad) (ht_in : inIv t_rad halfRad)
    (l : List (Nat × BetaCert)) :
    (checkStage4Sub.buildSeps angTable mode entries entries.length lh tri midN midD halfRad l).2 = true →
    ∀ pl ∈ (checkStage4Sub.buildSeps angTable mode entries entries.length lh tri midN midD halfRad l).1,
      ∃ u : Plane, inVec2 u pl.1 ∧ 0 < u.im ∧
        supportFn (modeIso mode '' (transIso tr '' (rotIso φ '' O))) u ≤ (pl.2 : ℝ) / (ONE : ℝ) := by
  have hO1 := one_pos_R
  induction l with
  | nil => intro _ pl hpl; simp [checkStage4Sub.buildSeps] at hpl
  | cons hd tl ih =>
    rcases hd with ⟨aIdx, bc⟩
    intro hsp pl hpl
    unfold checkStage4Sub.buildSeps at hsp hpl
    cases hae : angTable[aIdx]? with
    | none => simp [hae] at hsp
    | some ae =>
      simp only [hae] at hsp hpl
      split_ifs at hsp hpl with hy_le hrb_bad
      have hy_pos : 0 < ae.2.1.2.1 := by omega
      have hrb_ok : (evalBetaPadded angTable entries entries.length lh.1 lh.2 tri.1.1 tri.1.2.1 tri.1.2.2
          mode midN midD halfRad ae.1.1 ae.1.2 bc).2 = true := by
        cases h : (evalBetaPadded angTable entries entries.length lh.1 lh.2 tri.1.1 tri.1.2.1 tri.1.2.2
          mode midN midD halfRad ae.1.1 ae.1.2 bc).2 <;> simp_all
      rcases List.mem_cons.mp hpl with rfl | htl
      · have hae_t := htab2 ae (List.mem_of_getElem? hae)
        set u := unitVec (degToRad ae.1.1 ae.1.2)
        have hu_im : 0 < u.im := lt_of_lt_of_le (div_pos (by exact_mod_cast hy_pos) hO1) hae_t.2.2.1
        have hsup := evalBetaPadded_sound hO hOhex htab2 hM2 hlh1 hlh2 htri1 htri2 htri3
          hbox htri_M hmidD_pos hhR_nn hae_t.1 hrb_ok hT0 htr1 htr2 hdist ht_in
        exact ⟨u, hae_t.2, hu_im, hsup⟩
      · exact ih hsp pl htl

theorem checkStage4Sub_sound {O : Set Plane} (hO : IsOrbiform O) (hOhex : O ⊆ regHex)
    {sPlanes : List ExactPlane} (hOS : O ⊆ exactPolySet sPlanes)
    {angTable : List AngEntry}
    (htab : ∀ e ∈ angTable, 0 < e.1.2 ∧
      inVec2 (unitVec (degToRad e.1.1 e.1.2)) e.2.1 ∧
      (∀ z ∈ exactPolySet sPlanes,
        dot2 (unitVec (degToRad e.1.1 e.1.2)) z ≤ (e.2.2.1.1 : ℝ) / (ONE : ℝ) ∧
        dot2 (-unitVec (degToRad e.1.1 e.1.2)) z ≤ (e.2.2.1.2 : ℝ) / (ONE : ℝ)))
    (hDp : hAng O (degToRad (-457747) 5000) ≤ 1 / 2)
    (hFp : hAng O (degToRad 742253 5000) ≤ 1 / 2)
    {gammaChords : List GammaChord} {ptSets : List (List Vec2Iv)}
    (hch_nn : ∀ ch ∈ gammaChords, 0 ≤ ch.2.2)
    (hpts : ∀ pts ∈ ptSets, ∃ p ∈ O, InBoxHull p pts)
    {mode : Nat} {sc : SubCert}
    (hok : checkStage4Sub angTable gammaChords ptSets mode sc = true)
    {φ : ℝ} {tr : Plane}
    (hφ_a : degToRad sc.1.1 sc.1.2 ≤ φ) (hφ_b : φ ≤ degToRad sc.2.1.1 sc.2.1.2)
    (hT0 : hexDiscrepancy O φ = 0)
    (htr1 : ∀ γ : ℝ, hAng (transIso tr '' (rotIso φ '' O)) γ =
        hAng O (γ - φ)
        - (Real.cos γ - Real.sin γ / Real.sqrt 3) * (hAng O (-φ) - 1 / 2)
        - (2 * Real.sin γ / Real.sqrt 3) * (hAng O (Real.pi / 3 - φ) - 1 / 2))
    (htr2 : ∀ γ : ℝ, hAng (transIso tr '' (rotIso φ '' O)) γ =
        hAng O (γ - φ)
        - (Real.cos γ + Real.sin γ / Real.sqrt 3) * (hAng O (Real.pi / 3 - φ) - 1 / 2)
        - (-Real.cos γ + Real.sin γ / Real.sqrt 3) * (hAng O (2 * Real.pi / 3 - φ) - 1 / 2)) :
    let O' := modeIso mode '' (transIso tr '' (rotIso φ '' O))
    hAng O' (degToRad (-142253) 5000) < 1 / 2 ∧
    hAng O' (degToRad (-742253) 5000) < 1 / 2 ∧
    hAng O' (degToRad (-757747) 5000) < 1 / 2 ∧
    ∀ ch ∈ gammaChords,
      ∃ (u : Plane) (ub : ℝ), 0 < u.im ∧
        supportFn O' u ≤ ub ∧
        ∀ qa qb : Plane, inVec2 qa ch.1 → inVec2 qb ch.2.1 →
          ub < min (dot2 u qa) (dot2 u qb) - u.im * ((ch.2.2 : ℝ) / (ONE : ℝ)) := by
  have hO1 := one_pos_R
  set aN := sc.1.1; set aD := sc.1.2; set bN := sc.2.1.1; set bD := sc.2.1.2
  set angIdxs := sc.2.2.1
  set colDp := sc.2.2.2.1.1; set colFp := sc.2.2.2.1.2
  set cC := sc.2.2.2.2.1; set cE := sc.2.2.2.2.2.1; set cEp := sc.2.2.2.2.2.2.1
  set seps := sc.2.2.2.2.2.2.2
  unfold checkStage4Sub at hok
  dsimp only at hok
  set abCond : Bool := (aD == 0 || bD == 0 || decide (aN * Int.ofNat bD ≥ bN * Int.ofNat aD))
  have hab_f : abCond = false := by
    cases hc : abCond
    · rfl
    · change (if abCond = true then false else _) = true at hok
      rw [hc] at hok; simp at hok
  have hab_ok : aD ≠ 0 ∧ bD ≠ 0 ∧ aN * Int.ofNat bD < bN * Int.ofNat aD := by
    dsimp only [abCond] at hab_f
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, Int.ofNat_eq_natCast] at hab_f
    exact ⟨hab_f.1.1, hab_f.1.2, by simp only [Int.ofNat_eq_natCast]; omega⟩
  change (if abCond = true then false else _) = true at hok
  rw [hab_f] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
  set ext := extractSorted angTable angIdxs
  have hext_ok : ext.2 = true := by
    by_contra h; have hbf := Bool.eq_false_iff.mpr h; simp [ext, hbf] at hok
  simp only [ext, hext_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  set entries := ext.1; set M := entries.length
  have hsort_ok : checkSortedHalfDeg entries = true := by
    by_contra h; have hbf := Bool.eq_false_iff.mpr h; simp [entries, hbf] at hok
  simp only [entries, hsort_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  have hcolDp_ok : checkLocalAngleCol entries M colDp (-457747) 5000 = true := by
    by_contra h; have hbf := Bool.eq_false_iff.mpr h; simp [entries, M, colDp, hbf] at hok
  simp only [entries, M, colDp, hcolDp_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  have hcolFp_ok : checkLocalAngleCol entries M colFp 742253 5000 = true := by
    by_contra h; have hbf := Bool.eq_false_iff.mpr h; simp [entries, M, colFp, hbf] at hok
  simp only [entries, M, colFp, hcolFp_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  set idxDp := (if colDp < M then colDp else colDp - M, decide (colDp ≥ M))
  set idxFp := (if colFp < M then colFp else colFp - M, decide (colFp ≥ M))
  set lh := buildBoxBounds entries ptSets idxDp idxFp
  set tri := buildTriCoeffs (entries.map fun e => e.2.1)
  have htri_ok : tri.2 = true := by
    by_contra h; have hbf := Bool.eq_false_iff.mpr h; simp [tri, hbf] at hok
  simp only [tri, htri_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  have hent_all : ∀ j : Fin M,
      let e := entries[j.1]'j.2
      let u := unitVec (degToRad e.1.1 e.1.2)
      inVec2 u e.2.1 ∧
      supportFn O u ≤ (e.2.2.1.1 : ℝ) / (ONE : ℝ) ∧
      supportFn O (-u) ≤ (e.2.2.1.2 : ℝ) / (ONE : ℝ) := by
    intro j
    have hmem : entries[j.1]'j.2 ∈ angTable := extractSorted_mem hext_ok _ (List.getElem_mem j.2)
    have h := htab _ hmem
    refine ⟨h.2.1, ?_, ?_⟩
    · rw [hO.supportFn_le_iff]; intro z hz; exact (h.2.2 z (hOS hz)).1
    · rw [hO.supportFn_le_iff]; intro z hz; exact (h.2.2 z (hOS hz)).2
  have hDp_j : ∀ j : Fin M, j.1 = idxDp.1 →
      if idxDp.2 then 1 / 2 ≤ supportFn O (unitVec (degToRad (entries[j.1]'j.2).1.1 (entries[j.1]'j.2).1.2))
      else supportFn O (unitVec (degToRad (entries[j.1]'j.2).1.1 (entries[j.1]'j.2).1.2)) ≤ 1 / 2 := by
    intro j hj
    obtain ⟨hclt, _, hu⟩ := checkLocalAngleCol_sound hcolDp_ok
    dsimp only at hu
    by_cases hlt : colDp < M
    · have hidx : idxDp.1 = colDp ∧ idxDp.2 = false := ⟨by simp [idxDp, hlt], by simp [idxDp, decide_eq_false (by omega : ¬ colDp ≥ M)]⟩
      simp only [hidx.2, Bool.false_eq_true, ↓reduceIte]
      simp only [show colDp < entries.length from hlt, ↓reduceDIte] at hu
      have hjeq : j.1 = colDp := hj.trans hidx.1
      have : unitVec (degToRad (entries[j.1]'j.2).1.1 (entries[j.1]'j.2).1.2) = unitVec (degToRad (-457747) 5000) := by
        simpa [hjeq] using hu.symm
      rw [this]; exact hDp
    · have hidx : idxDp.1 = colDp - M ∧ idxDp.2 = true := ⟨by simp [idxDp, hlt], by simp [idxDp, decide_eq_true (by omega : colDp ≥ M)]⟩
      simp only [hidx.2, ↓reduceIte]
      simp only [show ¬ colDp < entries.length from hlt, ↓reduceDIte] at hu
      have hjeq : j.1 = colDp - M := hj.trans hidx.1
      have hneg : unitVec (degToRad (-457747) 5000) = -unitVec (degToRad (entries[j.1]'j.2).1.1 (entries[j.1]'j.2).1.2) := by
        simpa [hjeq] using hu
      have hcw := hO.constant_width (norm_unitVec (degToRad (entries[j.1]'j.2).1.1 (entries[j.1]'j.2).1.2))
      have hdp' : supportFn O (-unitVec (degToRad (entries[j.1]'j.2).1.1 (entries[j.1]'j.2).1.2)) ≤ 1 / 2 := by
        rw [← hneg]; exact hDp
      linarith only [hcw, hdp']
  have hFp_j : ∀ j : Fin M, j.1 = idxFp.1 →
      if idxFp.2 then 1 / 2 ≤ supportFn O (unitVec (degToRad (entries[j.1]'j.2).1.1 (entries[j.1]'j.2).1.2))
      else supportFn O (unitVec (degToRad (entries[j.1]'j.2).1.1 (entries[j.1]'j.2).1.2)) ≤ 1 / 2 := by
    intro j hj
    obtain ⟨hclt, _, hu⟩ := checkLocalAngleCol_sound hcolFp_ok
    dsimp only at hu
    by_cases hlt : colFp < M
    · have hidx : idxFp.1 = colFp ∧ idxFp.2 = false := ⟨by simp [idxFp, hlt], by simp [idxFp, decide_eq_false (by omega : ¬ colFp ≥ M)]⟩
      simp only [hidx.2, Bool.false_eq_true, ↓reduceIte]
      simp only [show colFp < entries.length from hlt, ↓reduceDIte] at hu
      have hjeq : j.1 = colFp := hj.trans hidx.1
      have : unitVec (degToRad (entries[j.1]'j.2).1.1 (entries[j.1]'j.2).1.2) = unitVec (degToRad 742253 5000) := by
        simpa [hjeq] using hu.symm
      rw [this]; exact hFp
    · have hidx : idxFp.1 = colFp - M ∧ idxFp.2 = true := ⟨by simp [idxFp, hlt], by simp [idxFp, decide_eq_true (by omega : colFp ≥ M)]⟩
      simp only [hidx.2, ↓reduceIte]
      simp only [show ¬ colFp < entries.length from hlt, ↓reduceDIte] at hu
      have hjeq : j.1 = colFp - M := hj.trans hidx.1
      have hneg : unitVec (degToRad 742253 5000) = -unitVec (degToRad (entries[j.1]'j.2).1.1 (entries[j.1]'j.2).1.2) := by
        simpa [hjeq] using hu
      have hcw := hO.constant_width (norm_unitVec (degToRad (entries[j.1]'j.2).1.1 (entries[j.1]'j.2).1.2))
      have hfp' : supportFn O (-unitVec (degToRad (entries[j.1]'j.2).1.1 (entries[j.1]'j.2).1.2)) ≤ 1 / 2 := by
        rw [← hneg]; exact hFp
      linarith only [hcw, hfp']
  have hlh := buildBoxBounds_sound hO hent_all hpts hDp_j hFp_j
  set uHalf := entries.map (fun e => e.2.1)
  have huHalf_len : uHalf.length = M := by simp [uHalf, M]
  obtain ⟨hM2_u, htri1, htri2, htri3⟩ := buildTriCoeffs_length htri_ok
  simp only [List.length_map] at hM2_u htri1 htri2 htri3
  have htri1' : tri.1.1.length = M := htri1
  have htri2' : tri.1.2.1.length = M := htri2
  have htri3' : tri.1.2.2.length = M := htri3
  let uReal : Fin uHalf.length → Plane := fun j =>
    unitVec (degToRad (entries[j.1]'(by omega)).1.1 (entries[j.1]'(by omega)).1.2)
  have htri_s := buildTriCoeffs_sound (uReal := uReal)
    (fun j => by simpa [uHalf, uReal] using (hent_all ⟨j.1, by omega⟩).1) htri_ok
  have hM2 : 2 ≤ M := by omega
  set midN := aN * Int.ofNat bD + bN * Int.ofNat aD
  set midD := 2 * aD * bD
  set diffN := bN * Int.ofNat aD - aN * Int.ofNat bD
  set diffD := aD * bD
  set halfRad := ivDivNat (ivScaleInt PI_IV diffN) (360 * diffD)
  have hmidD_pos : 0 < midD := by dsimp only [midD]; have := hab_ok.1; have := hab_ok.2.1; positivity
  have hdiffD_pos : 0 < diffD := by dsimp only [diffD]; have := hab_ok.1; have := hab_ok.2.1; positivity
  have hdiffN_pos : 0 < diffN := by dsimp only [diffN]; omega
  set t_rad : ℝ := (Real.pi * (diffN : ℝ)) / ((360 * diffD : Nat) : ℝ)
  have ht_in : inIv t_rad halfRad :=
    inIv_divNat (inIv_scaleInt pi_in_PI_IV diffN) (by omega)
  have hhR_nn : 0 ≤ halfRad.1 := by
    have hpi_nn : 0 ≤ PI_IV.1 := by unfold PI_IV; decide
    have hs_nn : 0 ≤ (ivScaleInt PI_IV diffN).1 := by
      unfold ivScaleInt
      have hge : diffN ≥ 0 := by omega
      simp only [hge, ↓reduceIte]
      exact Int.mul_nonneg hpi_nn hge
    unfold halfRad ivDivNat divFloorNat
    cases h : (ivScaleInt PI_IV diffN).1 with
    | ofNat n => exact Int.natCast_nonneg _
    | negSucc n => omega
  have haD_R : (aD : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hab_ok.1
  have hbD_R : (bD : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hab_ok.2.1
  have hdist : |φ - degToRad midN midD| ≤ t_rad := by
    have hmid_eq : degToRad midN midD = (degToRad aN aD + degToRad bN bD) / 2 := by
      unfold degToRad midN midD; simp only [Int.ofNat_eq_natCast]; push_cast; field_simp [haD_R, hbD_R]
    have htr_eq : t_rad = (degToRad bN bD - degToRad aN aD) / 2 := by
      unfold t_rad degToRad diffN diffD; simp only [Int.ofNat_eq_natCast]; push_cast; field_simp [haD_R, hbD_R]; ring
    rw [hmid_eq, htr_eq, abs_le]; constructor <;> linarith only [hφ_a, hφ_b]
  set rC := evalBetaPadded angTable entries M lh.1 lh.2 tri.1.1 tri.1.2.1 tri.1.2.2 mode midN midD halfRad (-142253) 5000 cC
  set rE := evalBetaPadded angTable entries M lh.1 lh.2 tri.1.1 tri.1.2.1 tri.1.2.2 mode midN midD halfRad (-742253) 5000 cE
  set rEp := evalBetaPadded angTable entries M lh.1 lh.2 tri.1.1 tri.1.2.1 tri.1.2.2 mode midN midD halfRad (-757747) 5000 cEp
  have hr_ok : rC.2 = true ∧ rE.2 = true ∧ rEp.2 = true := by
    by_contra h
    have hbad : (!rC.2 || !rE.2 || !rEp.2) = true := by simp only [Bool.or_eq_true, Bool.not_eq_true']; grind
    simp [rC, rE, rEp, hbad] at hok
  have hr_f : (!rC.2 || !rE.2 || !rEp.2) = false := by simp [hr_ok.1, hr_ok.2.1, hr_ok.2.2]
  simp only [rC, rE, rEp, hr_f, Bool.false_eq_true, ↓reduceIte] at hok
  set ltCond : Bool := (decide (rC.1 ≥ HALF_IV.1) || decide (rE.1 ≥ HALF_IV.1) || decide (rEp.1 ≥ HALF_IV.1))
  have hr_lt_f : ltCond = false := by
    cases hc : ltCond
    · rfl
    · change (if ltCond = true then false else _) = true at hok
      rw [hc] at hok; simp at hok
  have hr_lt : rC.1 < HALF_IV.1 ∧ rE.1 < HALF_IV.1 ∧ rEp.1 < HALF_IV.1 := by
    dsimp only [ltCond] at hr_lt_f
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le] at hr_lt_f
    exact ⟨hr_lt_f.1.1, hr_lt_f.1.2, hr_lt_f.2⟩
  change (if ltCond = true then false else _) = true at hok
  rw [hr_lt_f] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
  have htab2 : ∀ e ∈ angTable, 0 < e.1.2 ∧ inVec2 (unitVec (degToRad e.1.1 e.1.2)) e.2.1 :=
    fun e he => ⟨(htab e he).1, (htab e he).2.1⟩
  have htri_M : ∀ j : Fin M,
      let uR : Fin M → Plane := fun i => unitVec (degToRad (entries[i.1]'i.2).1.1 (entries[i.1]'i.2).1.2)
      let uPrev : Plane := if j.1 = 0 then -uR ⟨M - 1, by omega⟩ else uR ⟨j.1 - 1, by omega⟩
      let uCurr : Plane := uR j
      let uNext : Plane := if h1 : j.1 + 1 < M then uR ⟨j.1 + 1, h1⟩ else -uR ⟨0, by omega⟩
      inIv (cross2 uCurr uNext) (tri.1.1[j.1]'(by omega)) ∧
      inIv (cross2 uPrev uCurr) (tri.1.2.1[j.1]'(by omega)) ∧
      inIv (cross2 uPrev uNext) (tri.1.2.2[j.1]'(by omega)) ∧
      0 < (tri.1.1[j.1]'(by omega)).1 ∧ 0 < (tri.1.2.1[j.1]'(by omega)).1 ∧ 0 < (tri.1.2.2[j.1]'(by omega)).1 := by
    intro j
    simpa [uReal, huHalf_len] using htri_s ⟨j.1, by omega⟩
  have hhalf_R : (HALF_IV.1 : ℝ) / (ONE : ℝ) = 1 / 2 := by unfold HALF_IV ONE; norm_num
  have hlt_half : ∀ z : Int, z < HALF_IV.1 → (z : ℝ) / (ONE : ℝ) < 1 / 2 := fun z hz => by
    rw [← hhalf_R, div_lt_div_iff_of_pos_right hO1]; exact_mod_cast hz
  have hC := (evalBetaPadded_sound hO hOhex htab2 hM2 hlh.1 hlh.2.1 (by omega) (by omega) (by omega)
    hlh.2.2 htri_M hmidD_pos hhR_nn (by decide : 0 < 5000) hr_ok.1 hT0 htr1 htr2 hdist ht_in).trans_lt (hlt_half _ hr_lt.1)
  have hE := (evalBetaPadded_sound hO hOhex htab2 hM2 hlh.1 hlh.2.1 (by omega) (by omega) (by omega)
    hlh.2.2 htri_M hmidD_pos hhR_nn (by decide : 0 < 5000) hr_ok.2.1 hT0 htr1 htr2 hdist ht_in).trans_lt (hlt_half _ hr_lt.2.1)
  have hEp := (evalBetaPadded_sound hO hOhex htab2 hM2 hlh.1 hlh.2.1 (by omega) (by omega) (by omega)
    hlh.2.2 htri_M hmidD_pos hhR_nn (by decide : 0 < 5000) hr_ok.2.2 hT0 htr1 htr2 hdist ht_in).trans_lt (hlt_half _ hr_lt.2.2)
  refine ⟨hC, hE, hEp, ?_⟩
  set sp := checkStage4Sub.buildSeps angTable mode entries M lh tri midN midD halfRad seps
  have hsp_ok : sp.2 = true ∧ sp.1.isEmpty = false := by
    by_contra h
    have hbad : (!sp.2 || sp.1.isEmpty) = true := by simp only [Bool.or_eq_true, Bool.not_eq_true']; grind
    simp [sp, hbad] at hok
  have hsp_f : (!sp.2 || sp.1.isEmpty) = false := by simp [hsp_ok.1, hsp_ok.2]
  simp only [sp, hsp_f, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hok
  intro ch hch
  have hch_any := hok ch hch
  rw [List.any_eq_true] at hch_any
  obtain ⟨pl, hpl_mem, hpl_ok⟩ := hch_any
  obtain ⟨u, hu_in, hu_im, hsup⟩ := checkStage4Sub_buildSeps_sound hO hOhex htab2 hM2 hlh.1 hlh.2.1
    htri1' htri2' htri3' hlh.2.2 htri_M hmidD_pos hhR_nn hT0 htr1 htr2 hdist ht_in seps hsp_ok.1 pl hpl_mem
  refine ⟨u, (pl.2 : ℝ) / (ONE : ℝ), hu_im, hsup, ?_⟩
  intro qa qb hqa hqb
  exact checkStage4Sub_sep_arith hu_in hqa hqb (hch_nn ch hch) (by simpa [decide_eq_true_eq] using hpl_ok)

lemma checkRatEq_sound {a b : RatPair} (h : checkRatEq a b = true) :
    0 < a.2 ∧ 0 < b.2 ∧ degToRad a.1 a.2 = degToRad b.1 b.2 := by
  unfold checkRatEq at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, beq_iff_eq, Int.ofNat_eq_natCast] at h
  have ha : 0 < a.2 := Nat.pos_of_ne_zero h.1.1
  have hb : 0 < b.2 := Nat.pos_of_ne_zero h.1.2
  have haR : (a.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.1.1
  have hbR : (b.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.1.2
  refine ⟨ha, hb, ?_⟩
  have heq : (a.1 : ℝ) * (b.2 : ℝ) = (b.1 : ℝ) * (a.2 : ℝ) := by exact_mod_cast h.2
  unfold degToRad; field_simp [haR, hbR]; linarith only [heq]

lemma checkSubsTile_cover {phiL phiR : RatPair} {subs : List SubCert}
    (htile : checkSubsTile phiL phiR subs = true) {φ : ℝ}
    (hL : degToRad phiL.1 phiL.2 ≤ φ) (hR : φ ≤ degToRad phiR.1 phiR.2) :
    ∃ sc ∈ subs, degToRad sc.1.1 sc.1.2 ≤ φ ∧ φ ≤ degToRad sc.2.1.1 sc.2.1.2 := by
  have hgo : ∀ (prevB : RatPair) (l : List SubCert),
      checkSubsTile.go phiR prevB l = true →
      φ ≤ degToRad phiR.1 phiR.2 →
      φ ≤ degToRad prevB.1 prevB.2 ∨
      ∃ sc ∈ l, degToRad sc.1.1 sc.1.2 ≤ φ ∧ φ ≤ degToRad sc.2.1.1 sc.2.1.2 := by
    intro prevB l
    induction l generalizing prevB with
    | nil =>
      intro hg hφR
      left
      have heq := (checkRatEq_sound hg).2.2
      linarith only [hφR, heq]
    | cons sc tl ih =>
      intro hg hφR
      unfold checkSubsTile.go at hg
      simp only [Bool.and_eq_true] at hg
      have heq := (checkRatEq_sound hg.1).2.2
      rcases le_total φ (degToRad prevB.1 prevB.2) with hle | hge
      · exact Or.inl hle
      · rcases ih sc.2.1 hg.2 hφR with hsc | htl
        · exact Or.inr ⟨sc, List.mem_cons_self, by linarith only [hge, heq], hsc⟩
        · obtain ⟨s, hs, h1, h2⟩ := htl
          exact Or.inr ⟨s, List.mem_cons_of_mem sc hs, h1, h2⟩
  cases subs with
  | nil => simp [checkSubsTile] at htile
  | cons s0 rest =>
    unfold checkSubsTile at htile
    dsimp only at htile
    have h0 : checkRatEq s0.1 phiL = true := by
      by_contra h; have hbf := Bool.eq_false_iff.mpr h; simp [hbf] at htile
    simp only [h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.tail_cons] at htile
    have heq0 := (checkRatEq_sound h0).2.2
    rcases hgo s0.2.1 rest htile hR with hfirst | hrest
    · exact ⟨s0, List.mem_cons_self, by linarith only [hL, heq0], hfirst⟩
    · obtain ⟨s, hs, h1, h2⟩ := hrest
      exact ⟨s, List.mem_cons_of_mem s0 hs, h1, h2⟩

theorem checkStage4Pair_sound {O : Set Plane} (hO : IsOrbiform O) (hOhex : O ⊆ regHex)
    {sPlanes : List ExactPlane} (hOS : O ⊆ exactPolySet sPlanes)
    {angTable : List AngEntry}
    (htab : ∀ e ∈ angTable, 0 < e.1.2 ∧
      inVec2 (unitVec (degToRad e.1.1 e.1.2)) e.2.1 ∧
      (∀ z ∈ exactPolySet sPlanes,
        dot2 (unitVec (degToRad e.1.1 e.1.2)) z ≤ (e.2.2.1.1 : ℝ) / (ONE : ℝ) ∧
        dot2 (-unitVec (degToRad e.1.1 e.1.2)) z ≤ (e.2.2.1.2 : ℝ) / (ONE : ℝ)))
    (hDp : hAng O (degToRad (-457747) 5000) ≤ 1 / 2)
    (hFp : hAng O (degToRad 742253 5000) ≤ 1 / 2)
    {gammaChords : List GammaChord} (hch_nn : ∀ ch ∈ gammaChords, 0 ≤ ch.2.2)
    {strips : List StripBox} {pc : PairCert}
    (hok : checkStage4Pair angTable gammaChords strips pc = true)
    (hpts_of_segs : ∀ (st1 st2 : StripBox),
      strips[pc.1]? = some st1 → strips[pc.2.1]? = some st2 →
      let segs := pc.2.2.2.2.1
      let sa := segs.1; let sb := segs.2.1; let ta := segs.2.2.1; let tb := segs.2.2.2.1
      let ka := segs.2.2.2.2.1; let kb := segs.2.2.2.2.2
      0 < sa.2 → 0 < sb.2 → 0 < ta.2 → 0 < tb.2 → 0 < ka.2 → 0 < kb.2 →
      let saIv := ivRat sa.1 sa.2; let sbIv := ivRat sb.1 sb.2
      let taIv := ivRat ta.1 ta.2; let tbIv := ivRat tb.1 tb.2
      let kaIv := ivRat ka.1 ka.2; let kbIv := ivRat kb.1 kb.2
      (saIv.2 ≤ -st2.1.2 ∨ saIv.2 ≤ -thIv.2) → (sbIv.1 ≥ st1.1.2 ∨ sbIv.1 ≥ thIv.2) →
      (taIv.2 ≤ st1.2.1.1 ∨ taIv.2 ≤ -tauIv.2) → (tbIv.1 ≥ -st2.2.1.1 ∨ tbIv.1 ≥ tauIv.2) →
      (kaIv.2 ≤ -st1.1.2 ∨ kaIv.2 ≤ -thIv.2) → (kbIv.1 ≥ st2.1.2 ∨ kbIv.1 ≥ thIv.2) →
      (L_iv saIv).2 = true → (L_iv sbIv).2 = true → (L_iv kaIv).2 = true → (L_iv kbIv).2 = true →
      ∀ pts ∈ [stripCorners st1, (stripCorners st2).map v2Refl60,
               [(L_iv saIv).1, (L_iv sbIv).1], [N_iv taIv, N_iv tbIv],
               [v2Refl60 (L_iv kaIv).1, v2Refl60 (L_iv kbIv).1]],
        ∃ p ∈ O, InBoxHull p pts) :
    ∃ g : Plane ≃ᵢ Plane,
      g '' O ⊆ regHex ∧
      hAng (g '' O) (degToRad (-142253) 5000) < 1 / 2 ∧
      hAng (g '' O) (degToRad (-742253) 5000) < 1 / 2 ∧
      hAng (g '' O) (degToRad (-757747) 5000) < 1 / 2 ∧
      ∀ ch ∈ gammaChords,
        ∃ (u : Plane) (ub : ℝ), 0 < u.im ∧
          supportFn (g '' O) u ≤ ub ∧
          ∀ qa qb : Plane, inVec2 qa ch.1 → inVec2 qb ch.2.1 →
            ub < min (dot2 u qa) (dot2 u qb) - u.im * ((ch.2.2 : ℝ) / (ONE : ℝ)) := by
  have hO1 := one_pos_R
  set k1Idx := pc.1; set k2Idx := pc.2.1; set mode := pc.2.2.1; set signNeg := pc.2.2.2.1
  set segs := pc.2.2.2.2.1
  set sa := segs.1; set sb := segs.2.1; set ta := segs.2.2.1; set tb := segs.2.2.2.1
  set ka := segs.2.2.2.2.1; set kb := segs.2.2.2.2.2
  set phiL := pc.2.2.2.2.2.1.1; set phiR := pc.2.2.2.2.2.1.2
  set ivtIdxs := pc.2.2.2.2.2.2.1
  set ivtDp := pc.2.2.2.2.2.2.2.1.1; set ivtFp := pc.2.2.2.2.2.2.2.1.2
  set ivtL := pc.2.2.2.2.2.2.2.2.1; set ivtR := pc.2.2.2.2.2.2.2.2.2.1
  set subs := pc.2.2.2.2.2.2.2.2.2.2
  unfold checkStage4Pair at hok
  dsimp only at hok
  cases hst1 : strips[k1Idx]? with
  | none => simp [k1Idx, hst1] at hok
  | some st1 =>
    cases hst2 : strips[k2Idx]? with
    | none => simp [k1Idx, k2Idx, hst1, hst2] at hok
    | some st2 =>
      simp only [k1Idx, k2Idx, hst1, hst2] at hok
      have hden_nz : sa.2 ≠ 0 ∧ sb.2 ≠ 0 ∧ ta.2 ≠ 0 ∧ tb.2 ≠ 0 ∧ ka.2 ≠ 0 ∧ kb.2 ≠ 0 := by
        by_contra h
        have hbad : (sa.2 == 0 || sb.2 == 0 || ta.2 == 0 || tb.2 == 0 || ka.2 == 0 || kb.2 == 0) = true := by
          simp only [Bool.or_eq_true, beq_iff_eq]; grind
        simp [sa, sb, ta, tb, ka, kb, segs, hbad] at hok
      have hden_f : (sa.2 == 0 || sb.2 == 0 || ta.2 == 0 || tb.2 == 0 || ka.2 == 0 || kb.2 == 0) = false := by
        simp [beq_false_of_ne hden_nz.1, beq_false_of_ne hden_nz.2.1, beq_false_of_ne hden_nz.2.2.1,
              beq_false_of_ne hden_nz.2.2.2.1, beq_false_of_ne hden_nz.2.2.2.2.1, beq_false_of_ne hden_nz.2.2.2.2.2]
      simp only [sa, sb, ta, tb, ka, kb, segs, hden_f, Bool.false_eq_true, ↓reduceIte] at hok
      set phiCond : Bool := (phiL.2 == 0 || phiR.2 == 0 || decide (phiL.1 * Int.ofNat phiR.2 ≥ phiR.1 * Int.ofNat phiL.2))
      have hphi_f : phiCond = false := by
        cases hc : phiCond
        · rfl
        · change (if phiCond = true then false else _) = true at hok
          rw [hc] at hok; simp at hok
      have hphi_ok : phiL.2 ≠ 0 ∧ phiR.2 ≠ 0 ∧ phiL.1 * Int.ofNat phiR.2 < phiR.1 * Int.ofNat phiL.2 := by
        dsimp only [phiCond] at hphi_f
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, Int.ofNat_eq_natCast] at hphi_f
        exact ⟨hphi_f.1.1, hphi_f.1.2, by simp only [Int.ofNat_eq_natCast]; omega⟩
      change (if phiCond = true then false else _) = true at hok
      rw [hphi_f] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
      set saIv := ivRat sa.1 sa.2; set sbIv := ivRat sb.1 sb.2
      set taIv := ivRat ta.1 ta.2; set tbIv := ivRat tb.1 tb.2
      set kaIv := ivRat ka.1 ka.2; set kbIv := ivRat kb.1 kb.2
      set okSegs :=
        decide ((saIv.2 ≤ -st2.1.2 || saIv.2 ≤ -thIv.2) && (sbIv.1 ≥ st1.1.2 || sbIv.1 ≥ thIv.2) &&
                (taIv.2 ≤ st1.2.1.1 || taIv.2 ≤ -tauIv.2) && (tbIv.1 ≥ -st2.2.1.1 || tbIv.1 ≥ tauIv.2) &&
                (kaIv.2 ≤ -st1.1.2 || kaIv.2 ≤ -thIv.2) && (kbIv.1 ≥ st2.1.2 || kbIv.1 ≥ thIv.2))
      set lSa := L_iv saIv; set lSb := L_iv sbIv; set lKa := L_iv kaIv; set lKb := L_iv kbIv
      have hsegs_ok : okSegs = true ∧ lSa.2 = true ∧ lSb.2 = true ∧ lKa.2 = true ∧ lKb.2 = true := by
        by_contra h
        have hbad : (!okSegs || !lSa.2 || !lSb.2 || !lKa.2 || !lKb.2) = true := by
          simp only [Bool.or_eq_true, Bool.not_eq_true']; grind
        have hok' : (if (!okSegs || !lSa.2 || !lSb.2 || !lKa.2 || !lKb.2) = true then false else _) = true := hok
        simp [hbad] at hok'
      have hsegs_f : (!okSegs || !lSa.2 || !lSb.2 || !lKa.2 || !lKb.2) = false := by
        simp [hsegs_ok.1, hsegs_ok.2.1, hsegs_ok.2.2.1, hsegs_ok.2.2.2.1, hsegs_ok.2.2.2.2]
      change (if (!okSegs || !lSa.2 || !lSb.2 || !lKa.2 || !lKb.2) = true then false else _) = true at hok
      simp only [hsegs_f, Bool.false_eq_true, ↓reduceIte] at hok
      have hokSegs_p : (saIv.2 ≤ -st2.1.2 ∨ saIv.2 ≤ -thIv.2) ∧ (sbIv.1 ≥ st1.1.2 ∨ sbIv.1 ≥ thIv.2) ∧
          (taIv.2 ≤ st1.2.1.1 ∨ taIv.2 ≤ -tauIv.2) ∧ (tbIv.1 ≥ -st2.2.1.1 ∨ tbIv.1 ≥ tauIv.2) ∧
          (kaIv.2 ≤ -st1.1.2 ∨ kaIv.2 ≤ -thIv.2) ∧ (kbIv.1 ≥ st2.1.2 ∨ kbIv.1 ≥ thIv.2) := by
        have h := hsegs_ok.1
        dsimp only [okSegs] at h
        simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true] at h
        exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
      set ptSets : List (List Vec2Iv) :=
        [stripCorners st1, (stripCorners st2).map v2Refl60, [lSa.1, lSb.1], [N_iv taIv, N_iv tbIv], [v2Refl60 lKa.1, v2Refl60 lKb.1]]
      have hpts : ∀ pts ∈ ptSets, ∃ p ∈ O, InBoxHull p pts :=
        hpts_of_segs st1 st2 hst1 hst2
          (Nat.pos_of_ne_zero hden_nz.1) (Nat.pos_of_ne_zero hden_nz.2.1) (Nat.pos_of_ne_zero hden_nz.2.2.1)
          (Nat.pos_of_ne_zero hden_nz.2.2.2.1) (Nat.pos_of_ne_zero hden_nz.2.2.2.2.1) (Nat.pos_of_ne_zero hden_nz.2.2.2.2.2)
          hokSegs_p.1 hokSegs_p.2.1 hokSegs_p.2.2.1 hokSegs_p.2.2.2.1 hokSegs_p.2.2.2.2.1 hokSegs_p.2.2.2.2.2
          hsegs_ok.2.1 hsegs_ok.2.2.1 hsegs_ok.2.2.2.1 hsegs_ok.2.2.2.2
      set ext := extractSorted angTable ivtIdxs
      have hext_ok : ext.2 = true := by
        by_contra h; have hbf := Bool.eq_false_iff.mpr h; simp [ext, ivtIdxs, hbf] at hok
      simp only [ext, ivtIdxs, hext_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      set entries := ext.1; set M := entries.length
      have hsort_ok : checkSortedHalfDeg entries = true := by
        by_contra h; have hbf := Bool.eq_false_iff.mpr h; simp [entries, hbf] at hok
      simp only [entries, hsort_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      have hcolDp_ok : checkLocalAngleCol entries M ivtDp (-457747) 5000 = true := by
        by_contra h; have hbf := Bool.eq_false_iff.mpr h; simp [entries, M, ivtDp, hbf] at hok
      simp only [entries, M, ivtDp, hcolDp_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      have hcolFp_ok : checkLocalAngleCol entries M ivtFp 742253 5000 = true := by
        by_contra h; have hbf := Bool.eq_false_iff.mpr h; simp [entries, M, ivtFp, hbf] at hok
      simp only [entries, M, ivtFp, hcolFp_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      set idxDp := (if ivtDp < M then ivtDp else ivtDp - M, decide (ivtDp ≥ M))
      set idxFp := (if ivtFp < M then ivtFp else ivtFp - M, decide (ivtFp ≥ M))
      set lh := buildBoxBounds entries ptSets idxDp idxFp
      set tri := buildTriCoeffs (entries.map fun e => e.2.1)
      have htri_ok : tri.2 = true := by
        by_contra h; have hbf := Bool.eq_false_iff.mpr h; simp [tri, hbf] at hok
      simp only [tri, htri_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
      obtain ⟨⟨⟨hokIvtL, hokIvtR⟩, htile⟩, hsubs_all⟩ := hok
      have hent_all : ∀ j : Fin M,
          let e := entries[j.1]'j.2
          let u := unitVec (degToRad e.1.1 e.1.2)
          inVec2 u e.2.1 ∧
          supportFn O u ≤ (e.2.2.1.1 : ℝ) / (ONE : ℝ) ∧
          supportFn O (-u) ≤ (e.2.2.1.2 : ℝ) / (ONE : ℝ) := by
        intro j
        have hmem : entries[j.1]'j.2 ∈ angTable := extractSorted_mem hext_ok _ (List.getElem_mem j.2)
        have h := htab _ hmem
        exact ⟨h.2.1, (hO.supportFn_le_iff _ _).mpr fun z hz => (h.2.2 z (hOS hz)).1,
                      (hO.supportFn_le_iff _ _).mpr fun z hz => (h.2.2 z (hOS hz)).2⟩
      have hDp_j : ∀ j : Fin M, j.1 = idxDp.1 →
          if idxDp.2 then 1 / 2 ≤ supportFn O (unitVec (degToRad (entries[j.1]'j.2).1.1 (entries[j.1]'j.2).1.2))
          else supportFn O (unitVec (degToRad (entries[j.1]'j.2).1.1 (entries[j.1]'j.2).1.2)) ≤ 1 / 2 := by
        intro j hj
        obtain ⟨hclt, _, hu⟩ := checkLocalAngleCol_sound hcolDp_ok
        dsimp only at hu
        by_cases hlt : ivtDp < M
        · have hidx : idxDp.1 = ivtDp ∧ idxDp.2 = false := ⟨by simp [idxDp, hlt], by simp [idxDp, decide_eq_false (by omega : ¬ ivtDp ≥ M)]⟩
          simp only [hidx.2, Bool.false_eq_true, ↓reduceIte]
          simp only [show ivtDp < entries.length from hlt, ↓reduceDIte] at hu
          have hjeq : j.1 = ivtDp := hj.trans hidx.1
          have : unitVec (degToRad (entries[j.1]'j.2).1.1 (entries[j.1]'j.2).1.2) = unitVec (degToRad (-457747) 5000) := by
            simpa [hjeq] using hu.symm
          rw [this]; exact hDp
        · have hidx : idxDp.1 = ivtDp - M ∧ idxDp.2 = true := ⟨by simp [idxDp, hlt], by simp [idxDp, decide_eq_true (by omega : ivtDp ≥ M)]⟩
          simp only [hidx.2, ↓reduceIte]
          simp only [show ¬ ivtDp < entries.length from hlt, ↓reduceDIte] at hu
          have hjeq : j.1 = ivtDp - M := hj.trans hidx.1
          have hneg : unitVec (degToRad (-457747) 5000) = -unitVec (degToRad (entries[j.1]'j.2).1.1 (entries[j.1]'j.2).1.2) := by
            simpa [hjeq] using hu
          have hcw := hO.constant_width (norm_unitVec (degToRad (entries[j.1]'j.2).1.1 (entries[j.1]'j.2).1.2))
          have hdp' : supportFn O (-unitVec (degToRad (entries[j.1]'j.2).1.1 (entries[j.1]'j.2).1.2)) ≤ 1 / 2 := by
            rw [← hneg]; exact hDp
          linarith only [hcw, hdp']
      have hFp_j : ∀ j : Fin M, j.1 = idxFp.1 →
          if idxFp.2 then 1 / 2 ≤ supportFn O (unitVec (degToRad (entries[j.1]'j.2).1.1 (entries[j.1]'j.2).1.2))
          else supportFn O (unitVec (degToRad (entries[j.1]'j.2).1.1 (entries[j.1]'j.2).1.2)) ≤ 1 / 2 := by
        intro j hj
        obtain ⟨hclt, _, hu⟩ := checkLocalAngleCol_sound hcolFp_ok
        dsimp only at hu
        by_cases hlt : ivtFp < M
        · have hidx : idxFp.1 = ivtFp ∧ idxFp.2 = false := ⟨by simp [idxFp, hlt], by simp [idxFp, decide_eq_false (by omega : ¬ ivtFp ≥ M)]⟩
          simp only [hidx.2, Bool.false_eq_true, ↓reduceIte]
          simp only [show ivtFp < entries.length from hlt, ↓reduceDIte] at hu
          have hjeq : j.1 = ivtFp := hj.trans hidx.1
          have : unitVec (degToRad (entries[j.1]'j.2).1.1 (entries[j.1]'j.2).1.2) = unitVec (degToRad 742253 5000) := by
            simpa [hjeq] using hu.symm
          rw [this]; exact hFp
        · have hidx : idxFp.1 = ivtFp - M ∧ idxFp.2 = true := ⟨by simp [idxFp, hlt], by simp [idxFp, decide_eq_true (by omega : ivtFp ≥ M)]⟩
          simp only [hidx.2, ↓reduceIte]
          simp only [show ¬ ivtFp < entries.length from hlt, ↓reduceDIte] at hu
          have hjeq : j.1 = ivtFp - M := hj.trans hidx.1
          have hneg : unitVec (degToRad 742253 5000) = -unitVec (degToRad (entries[j.1]'j.2).1.1 (entries[j.1]'j.2).1.2) := by
            simpa [hjeq] using hu
          have hcw := hO.constant_width (norm_unitVec (degToRad (entries[j.1]'j.2).1.1 (entries[j.1]'j.2).1.2))
          have hfp' : supportFn O (-unitVec (degToRad (entries[j.1]'j.2).1.1 (entries[j.1]'j.2).1.2)) ≤ 1 / 2 := by
            rw [← hneg]; exact hFp
          linarith only [hcw, hfp']
      have hlh := buildBoxBounds_sound hO hent_all hpts hDp_j hFp_j
      set uHalf := entries.map (fun e => e.2.1)
      have huHalf_len : uHalf.length = M := by simp [uHalf, M]
      obtain ⟨hM2_u, htri1, htri2, htri3⟩ := buildTriCoeffs_length htri_ok
      simp only [List.length_map] at hM2_u htri1 htri2 htri3
      have htri1' : tri.1.1.length = M := htri1
      have htri2' : tri.1.2.1.length = M := htri2
      have htri3' : tri.1.2.2.length = M := htri3
      have hM2 : 2 ≤ M := by omega
      let uReal : Fin M → Plane := fun i => unitVec (degToRad (entries[i.1]'i.2).1.1 (entries[i.1]'i.2).1.2)
      have htri_s := buildTriCoeffs_sound (uReal := fun j : Fin uHalf.length => uReal ⟨j.1, by omega⟩)
        (fun j => by simpa [uHalf, uReal] using (hent_all ⟨j.1, by omega⟩).1) htri_ok
      have htri_M : ∀ j : Fin M,
          let uPrev : Plane := if h0 : j.1 = 0 then -uReal ⟨M - 1, by omega⟩ else uReal ⟨j.1 - 1, by omega⟩
          let uCurr : Plane := uReal j
          let uNext : Plane := if h1 : j.1 + 1 < M then uReal ⟨j.1 + 1, h1⟩ else -uReal ⟨0, by omega⟩
          inIv (cross2 uCurr uNext) (tri.1.1[j.1]'(by omega)) ∧
          inIv (cross2 uPrev uCurr) (tri.1.2.1[j.1]'(by omega)) ∧
          inIv (cross2 uPrev uNext) (tri.1.2.2[j.1]'(by omega)) ∧
          0 < (tri.1.1[j.1]'(by omega)).1 ∧ 0 < (tri.1.2.1[j.1]'(by omega)).1 ∧ 0 < (tri.1.2.2[j.1]'(by omega)).1 := by
        intro j; simpa [uReal, huHalf_len] using htri_s ⟨j.1, by omega⟩
      have hivt_sound : ∀ (ph : RatPair) (wantNeg : Bool) (cSpec : (Nat × Nat × Nat) × List (Nat × Nat)),
          ph.2 ≠ 0 →
          (let c0 := cSpec.1.1; let c1 := cSpec.1.2.1; let c2 := cSpec.1.2.2
           let ok0 := checkLocalAngleCol entries M c0 (-ph.1) ph.2
           let ok1 := checkLocalAngleCol entries M c1 (60 * Int.ofNat ph.2 - ph.1) ph.2
           let ok2 := checkLocalAngleCol entries M c2 (120 * Int.ofNat ph.2 - ph.1) ph.2
           if !ok0 || !ok1 || !ok2 then false
           else
             let sgn : Int := if wantNeg then 1 else -1
             let pOne : Iv := (sgn * ONE, sgn * ONE)
             let mOne : Iv := (-sgn * ONE, -sgn * ONE)
             let c0t : Iv := (-sgn * HALF_IV.1, -sgn * HALF_IV.1)
             let dr := evalDualCyclic M lh.1 lh.2 tri.1.1 tri.1.2.1 tri.1.2.2
               [(c0, pOne), (c1, mOne), (c2, pOne)] c0t cSpec.2
             dr.2 && decide (dr.1 < 0)) = true →
          if wantNeg then hexDiscrepancy O (degToRad ph.1 ph.2) < 0
          else 0 < hexDiscrepancy O (degToRad ph.1 ph.2) := by
        intro ph wantNeg cSpec hph_ne hc
        set c0 := cSpec.1.1; set c1 := cSpec.1.2.1; set c2 := cSpec.1.2.2
        set ivtCond : Bool :=
          !checkLocalAngleCol entries M c0 (-ph.1) ph.2 ||
          !checkLocalAngleCol entries M c1 (60 * Int.ofNat ph.2 - ph.1) ph.2 ||
          !checkLocalAngleCol entries M c2 (120 * Int.ofNat ph.2 - ph.1) ph.2
        have hivt_f : ivtCond = false := by
          cases hcc : ivtCond
          · rfl
          · change (if ivtCond = true then false else _) = true at hc
            rw [hcc] at hc; simp at hc
        have hok012 : checkLocalAngleCol entries M c0 (-ph.1) ph.2 = true ∧
            checkLocalAngleCol entries M c1 (60 * Int.ofNat ph.2 - ph.1) ph.2 = true ∧
            checkLocalAngleCol entries M c2 (120 * Int.ofNat ph.2 - ph.1) ph.2 = true := by
          dsimp only [ivtCond] at hivt_f
          simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hivt_f
          exact ⟨hivt_f.1.1, hivt_f.1.2, hivt_f.2⟩
        change (if ivtCond = true then false else _) = true at hc
        rw [hivt_f] at hc
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hc
        set sgn : Int := if wantNeg then 1 else -1
        set sgnR : ℝ := (sgn : ℝ)
        have hphR : (ph.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hph_ne
        let hFull : Fin (2 * M) → ℝ := fun k =>
          if hk : k.1 < M then supportFn O (uReal ⟨k.1, hk⟩) else supportFn O (-uReal ⟨k.1 - M, by omega⟩)
        have hcol_v : ∀ (col : Nat) (dN : Int), checkLocalAngleCol entries M col dN ph.2 = true →
            ∃ hlt : col < 2 * M, hFull ⟨col, hlt⟩ = hAng O (degToRad dN ph.2) := by
          intro col dN hcc
          obtain ⟨hlt, _, hu⟩ := checkLocalAngleCol_sound hcc
          refine ⟨hlt, ?_⟩
          dsimp only [hFull, hAng]; dsimp only at hu
          by_cases h1 : col < M
          · simp only [show col < entries.length from h1, ↓reduceDIte] at hu
            simp only [h1, ↓reduceDIte]; rw [hu]
          · simp only [show ¬ col < entries.length from h1, ↓reduceDIte] at hu
            simp only [h1, ↓reduceDIte]; rw [hu]
        obtain ⟨hlt0, hF0⟩ := hcol_v c0 _ hok012.1
        obtain ⟨hlt1, hF1⟩ := hcol_v c1 _ hok012.2.1
        obtain ⟨hlt2, hF2⟩ := hcol_v c2 _ hok012.2.2
        have ha0 : degToRad (-ph.1) ph.2 = -degToRad ph.1 ph.2 := by unfold degToRad; push_cast; ring
        have ha1 : degToRad (60 * Int.ofNat ph.2 - ph.1) ph.2 = Real.pi / 3 - degToRad ph.1 ph.2 := by
          unfold degToRad; simp only [Int.ofNat_eq_natCast]; push_cast; field_simp [hphR]; ring
        have ha2 : degToRad (120 * Int.ofNat ph.2 - ph.1) ph.2 = 2 * Real.pi / 3 - degToRad ph.1 ph.2 := by
          unfold degToRad; simp only [Int.ofNat_eq_natCast]; push_cast; field_simp [hphR]; ring
        rw [ha0] at hF0; rw [ha1] at hF1; rw [ha2] at hF2
        have hpOne : inIv sgnR (sgn * ONE, sgn * ONE) := by
          have : sgnR = ((sgn * ONE : Int) : ℝ) / (ONE : ℝ) := by dsimp only [sgnR]; push_cast; field_simp [hO1.ne']
          rw [this]; exact ⟨le_rfl, le_rfl⟩
        have hmOne : inIv (-sgnR) (-sgn * ONE, -sgn * ONE) := by
          have : -sgnR = ((-sgn * ONE : Int) : ℝ) / (ONE : ℝ) := by dsimp only [sgnR]; push_cast; field_simp [hO1.ne']
          rw [this]; exact ⟨le_rfl, le_rfl⟩
        have hc0t : inIv (-sgnR / 2) (-sgn * HALF_IV.1, -sgn * HALF_IV.1) := by
          have hhalf : (HALF_IV.1 : ℝ) / (ONE : ℝ) = 1 / 2 := by unfold HALF_IV ONE; norm_num
          have : -sgnR / 2 = ((-sgn * HALF_IV.1 : Int) : ℝ) / (ONE : ℝ) := by
            dsimp only [sgnR]; rw [Int.cast_mul, Int.cast_neg, mul_div_assoc, hhalf]; ring
          rw [this]; exact ⟨le_rfl, le_rfl⟩
        set cVals : List (Nat × ℝ) := [(c0, sgnR), (c1, -sgnR), (c2, sgnR)]
        have hdual := evalDualCyclic_sound hO hM2 uReal (fun j => norm_unitVec _)
          hlh.1 hlh.2.1 (by omega) (by omega) (by omega) hc0t (by rfl : [(c0, (sgn * ONE, sgn * ONE)), (c1, (-sgn * ONE, -sgn * ONE)), (c2, (sgn * ONE, sgn * ONE))].length = cVals.length)
          (by
            intro i hi
            have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
            rcases hi3 with rfl | rfl | rfl
            · exact ⟨rfl, hlt0, hpOne⟩
            · exact ⟨rfl, hlt1, hmOne⟩
            · exact ⟨rfl, hlt2, hpOne⟩)
          hlh.2.2 htri_M hc.1
        have hsum_eq : -sgnR / 2 + ∑ i ∈ Finset.range cVals.length,
            (if hi_i : i < cVals.length then
              (cVals[i]'hi_i).2 * hFull ⟨(cVals[i]'hi_i).1, by
                have : i = 0 ∨ i = 1 ∨ i = 2 := by simp [cVals] at hi_i; omega
                rcases this with rfl | rfl | rfl <;> assumption⟩
            else 0) = sgnR * hexDiscrepancy O (degToRad ph.1 ph.2) := by
          simp only [cVals, List.length_cons, List.length_nil, Nat.reduceAdd,
            Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
          simp only [Nat.lt_succ_self, Nat.zero_lt_succ, (by decide : 1 < 3), ↓reduceDIte,
            List.getElem_cons_zero, List.getElem_cons_succ, hF0, hF1, hF2]
          unfold hexDiscrepancy; ring
        have hlt0 : ((evalDualCyclic M lh.1 lh.2 tri.1.1 tri.1.2.1 tri.1.2.2
            [(c0, (sgn * ONE, sgn * ONE)), (c1, (-sgn * ONE, -sgn * ONE)), (c2, (sgn * ONE, sgn * ONE))]
            (-sgn * HALF_IV.1, -sgn * HALF_IV.1) cSpec.2).1 : ℝ) / (ONE : ℝ) < 0 :=
          div_neg_of_neg_of_pos (by exact_mod_cast hc.2) hO1
        have hprod_neg : sgnR * hexDiscrepancy O (degToRad ph.1 ph.2) < 0 := by
          rw [← hsum_eq]; exact lt_of_le_of_lt hdual hlt0
        cases wantNeg
        · simp only [Bool.false_eq_true, ↓reduceIte] at hprod_neg ⊢
          have hs : sgnR = -1 := by simp [sgnR, sgn]
          rw [hs] at hprod_neg; linarith only [hprod_neg]
        · simp only [↓reduceIte] at hprod_neg ⊢
          have hs : sgnR = 1 := by simp [sgnR, sgn]
          rw [hs] at hprod_neg; linarith only [hprod_neg]
      have hL_sgn := hivt_sound phiL signNeg ivtL hphi_ok.1 (by simpa using hokIvtL)
      have hR_sgn := hivt_sound phiR (!signNeg) ivtR hphi_ok.2.1 (by simpa using hokIvtR)
      have hphi_le : degToRad phiL.1 phiL.2 ≤ degToRad phiR.1 phiR.2 := by
        have hLR : (phiL.1 : ℝ) * (phiR.2 : ℝ) < (phiR.1 : ℝ) * (phiL.2 : ℝ) := by exact_mod_cast hphi_ok.2.2
        have hLp : (0 : ℝ) < (phiL.2 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hphi_ok.1)
        have hRp : (0 : ℝ) < (phiR.2 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hphi_ok.2.1)
        unfold degToRad
        have hdiv : (phiL.1 : ℝ) / (phiL.2 : ℝ) < (phiR.1 : ℝ) / (phiR.2 : ℝ) := by
          rw [div_lt_div_iff₀ hLp hRp]; exact hLR
        exact mul_le_mul_of_nonneg_right hdiv.le (by positivity)
      have hcont : Continuous (hexDiscrepancy O) := by
        unfold hexDiscrepancy; have := hO.continuous_hAng; fun_prop
      have hex_phi : ∃ φ ∈ Icc (degToRad phiL.1 phiL.2) (degToRad phiR.1 phiR.2), hexDiscrepancy O φ = 0 := by
        cases hsgn : signNeg
        · rw [hsgn] at hL_sgn hR_sgn
          simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte] at hL_sgn hR_sgn
          exact intermediate_value_Icc' hphi_le hcont.continuousOn ⟨hR_sgn.le, hL_sgn.le⟩
        · rw [hsgn] at hL_sgn hR_sgn
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hL_sgn hR_sgn
          exact intermediate_value_Icc hphi_le hcont.continuousOn ⟨hL_sgn.le, hR_sgn.le⟩
      obtain ⟨φ, ⟨hφL, hφR⟩, hT0⟩ := hex_phi
      obtain ⟨tr, htr_hex, htr1, htr2⟩ := hO.inscribed_regHex_of_discrepancy_zero hT0
      obtain ⟨sc, hsc_mem, hφ_a, hφ_b⟩ := checkSubsTile_cover htile hφL hφR
      have hsc_ok : checkStage4Sub angTable gammaChords ptSets mode sc = true :=
        (List.all_eq_true.mp hsubs_all) sc hsc_mem
      have hsub_res := checkStage4Sub_sound hO hOhex hOS htab hDp hFp hch_nn hpts hsc_ok hφ_a hφ_b hT0 htr1 htr2
      have himg : (((rotIso φ).trans (transIso tr)).trans (modeIso mode)) '' O =
          modeIso mode '' (transIso tr '' (rotIso φ '' O)) := by
        ext z; simp [Set.mem_image, IsometryEquiv.trans_apply]
      refine ⟨((rotIso φ).trans (transIso tr)).trans (modeIso mode), ?_, ?_, ?_, ?_, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact modeIso_regHex mode (htr_hex ⟨rotIso φ x, ⟨x, hx, rfl⟩, rfl⟩)
      · rw [himg]; exact hsub_res.1
      · rw [himg]; exact hsub_res.2.1
      · rw [himg]; exact hsub_res.2.2.1
      · rw [himg]; exact hsub_res.2.2.2

end C13b
