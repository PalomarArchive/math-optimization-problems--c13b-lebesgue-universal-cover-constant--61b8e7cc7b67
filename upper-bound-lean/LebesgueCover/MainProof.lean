module

public import LebesgueCover.Stage5Sound
public import LebesgueCover.Shards.Ang01
public import LebesgueCover.Shards.Ang02
public import LebesgueCover.Shards.Ang03
public import LebesgueCover.Shards.Ang04
public import LebesgueCover.Shards.Stage3_01
public import LebesgueCover.Shards.Stage3_02
public import LebesgueCover.Shards.Stage3_03
public import LebesgueCover.Shards.Stage3_04
public import LebesgueCover.Shards.Stage4_01
public import LebesgueCover.Shards.Stage4_02
public import LebesgueCover.Shards.Stage4_03
public import LebesgueCover.Shards.Stage4_04
public import LebesgueCover.Shards.Stage4_05
public import LebesgueCover.Shards.Stage4_06
public import LebesgueCover.Shards.Stage4_07
public import LebesgueCover.Shards.Stage4_08
public import LebesgueCover.Shards.Stage4_09
public import LebesgueCover.Shards.Stage4_10
public import LebesgueCover.Shards.Stage4_11
public import LebesgueCover.Shards.Stage4_12
public import LebesgueCover.Shards.Stage5_01
public import LebesgueCover.Shards.Stage5_02
public import LebesgueCover.Shards.Stage5_03
public import LebesgueCover.Shards.Stage5_04


@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace C13b


private lemma forall_of_shards4 {α : Type} {p : α → Bool} {l : List α} {k1 k2 k3 k4 : Nat}
    (hlen : l.length = k1 + k2 + k3 + k4)
    (h1 : ((l.drop 0).take k1).all p = true)
    (h2 : ((l.drop k1).take k2).all p = true)
    (h3 : ((l.drop (k1 + k2)).take k3).all p = true)
    (h4 : ((l.drop (k1 + k2 + k3)).take k4).all p = true) :
    ∀ x ∈ l, p x = true := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have hslice : ∀ (a n : Nat), ((l.drop a).take n).all p = true →
      a ≤ i → i < a + n → p (l[i]'hi) = true := by
    intro a n hall hlo hhi
    have hj : i - a < ((l.drop a).take n).length := by
      simp [List.length_take, List.length_drop]; omega
    have hget : ((l.drop a).take n)[i - a]'hj = l[i]'hi := by
      simp only [List.getElem_take, List.getElem_drop]
      congr 1; omega
    rw [← hget]
    exact List.all_eq_true.mp hall _ (List.getElem_mem hj)
  by_cases h1i : i < k1
  · exact hslice 0 k1 h1 (Nat.zero_le i) (by omega)
  · by_cases h2i : i < k1 + k2
    · exact hslice k1 k2 h2 (by omega) h2i
    · by_cases h3i : i < k1 + k2 + k3
      · exact hslice (k1 + k2) k3 h3 (by omega) h3i
      · exact hslice (k1 + k2 + k3) k4 h4 (by omega) (by omega)

private lemma forall_zip_of_shards4 {α β : Type} {p : α × β → Bool}
    {l1 : List α} {l2 : List β} {k1 k2 k3 k4 : Nat}
    (h1len : l1.length = k1 + k2 + k3 + k4) (h2len : l2.length = k1 + k2 + k3 + k4)
    (h1 : (((l1.drop 0).take k1).zip ((l2.drop 0).take k1)).all p = true)
    (h2 : (((l1.drop k1).take k2).zip ((l2.drop k1).take k2)).all p = true)
    (h3 : (((l1.drop (k1 + k2)).take k3).zip ((l2.drop (k1 + k2)).take k3)).all p = true)
    (h4 : (((l1.drop (k1 + k2 + k3)).take k4).zip ((l2.drop (k1 + k2 + k3)).take k4)).all p = true) :
    (l1.zip l2).all p = true := by
  rw [List.all_eq_true]
  intro pr hpr
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hpr
  have hi1 : i < l1.length := by rw [List.length_zip] at hi; omega
  have hi2 : i < l2.length := by rw [List.length_zip] at hi; omega
  have hslice : ∀ (a n : Nat), (((l1.drop a).take n).zip ((l2.drop a).take n)).all p = true →
      a ≤ i → i < a + n → p ((l1.zip l2)[i]'hi) = true := by
    intro a n hall hlo hhi
    have hj : i - a < (((l1.drop a).take n).zip ((l2.drop a).take n)).length := by
      simp [List.length_zip, List.length_take, List.length_drop]; omega
    have hget : (((l1.drop a).take n).zip ((l2.drop a).take n))[i - a]'hj = (l1.zip l2)[i]'hi := by
      simp only [List.getElem_zip, List.getElem_take, List.getElem_drop, Nat.add_sub_of_le hlo]
    rw [← hget]
    exact List.all_eq_true.mp hall _ (List.getElem_mem hj)
  by_cases h1i : i < k1
  · exact hslice 0 k1 h1 (Nat.zero_le i) (by omega)
  · by_cases h2i : i < k1 + k2
    · exact hslice k1 k2 h2 (by omega) h2i
    · by_cases h3i : i < k1 + k2 + k3
      · exact hslice (k1 + k2) k3 h3 (by omega) h3i
      · exact hslice (k1 + k2 + k3) k4 h4 (by omega) (by omega)


private def stage3OpInRange (op : Nat) : Bool :=
  decide (op < 100 ∨ ((op - 100) / 32 < 11 ∧ 11 ≤ (op - 100) % 32 ∧ (op - 100) % 32 < 22))

private theorem stage3_ops_00_rng : STAGE3_OPS_00.all stage3OpInRange = true := by decide +kernel
private theorem stage3_ops_01_rng : STAGE3_OPS_01.all stage3OpInRange = true := by decide +kernel
private theorem stage3_ops_02_rng : STAGE3_OPS_02.all stage3OpInRange = true := by decide +kernel
private theorem stage3_ops_03_rng : STAGE3_OPS_03.all stage3OpInRange = true := by decide +kernel
private theorem stage3_ops_04_rng : STAGE3_OPS_04.all stage3OpInRange = true := by decide +kernel
private theorem stage3_ops_05_rng : STAGE3_OPS_05.all stage3OpInRange = true := by decide +kernel
private theorem stage3_ops_06_rng : STAGE3_OPS_06.all stage3OpInRange = true := by decide +kernel
private theorem stage3_ops_07_rng : STAGE3_OPS_07.all stage3OpInRange = true := by decide +kernel
private theorem stage3_ops_08_rng : STAGE3_OPS_08.all stage3OpInRange = true := by decide +kernel
private theorem stage3_ops_09_rng : STAGE3_OPS_09.all stage3OpInRange = true := by decide +kernel
private theorem stage3_ops_10_rng : STAGE3_OPS_10.all stage3OpInRange = true := by decide +kernel
private theorem stage3_ops_11_rng : STAGE3_OPS_11.all stage3OpInRange = true := by decide +kernel
private theorem stage3_ops_12_rng : STAGE3_OPS_12.all stage3OpInRange = true := by decide +kernel
private theorem stage3_ops_13_rng : STAGE3_OPS_13.all stage3OpInRange = true := by decide +kernel
private theorem stage3_ops_14_rng : STAGE3_OPS_14.all stage3OpInRange = true := by decide +kernel
private theorem stage3_ops_15_rng : STAGE3_OPS_15.all stage3OpInRange = true := by decide +kernel
private theorem stage3_ops_16_rng : STAGE3_OPS_16.all stage3OpInRange = true := by decide +kernel

private def ALL_PAIR_CERTS : List PairCert := [
  PAIR_CERT_00,
  PAIR_CERT_01,
  PAIR_CERT_02,
  PAIR_CERT_03,
  PAIR_CERT_04,
  PAIR_CERT_05,
  PAIR_CERT_06,
  PAIR_CERT_07,
  PAIR_CERT_08,
  PAIR_CERT_09,
  PAIR_CERT_10,
  PAIR_CERT_11,
  PAIR_CERT_12,
  PAIR_CERT_13,
  PAIR_CERT_14,
  PAIR_CERT_15,
  PAIR_CERT_16,
  PAIR_CERT_17,
  PAIR_CERT_18,
  PAIR_CERT_19,
  PAIR_CERT_20,
  PAIR_CERT_21,
  PAIR_CERT_22,
  PAIR_CERT_23,
  PAIR_CERT_24,
  PAIR_CERT_25,
  PAIR_CERT_26,
  PAIR_CERT_27,
  PAIR_CERT_28,
  PAIR_CERT_29,
  PAIR_CERT_30,
  PAIR_CERT_31,
  PAIR_CERT_32,
  PAIR_CERT_33,
  PAIR_CERT_34,
  PAIR_CERT_35,
  PAIR_CERT_36,
  PAIR_CERT_37,
  PAIR_CERT_38,
  PAIR_CERT_39,
  PAIR_CERT_40,
  PAIR_CERT_41,
  PAIR_CERT_42,
  PAIR_CERT_43,
  PAIR_CERT_44,
  PAIR_CERT_45,
  PAIR_CERT_46,
  PAIR_CERT_47,
  PAIR_CERT_48,
  PAIR_CERT_49,
  PAIR_CERT_50,
  PAIR_CERT_51,
  PAIR_CERT_52,
  PAIR_CERT_53,
  PAIR_CERT_54,
  PAIR_CERT_55,
  PAIR_CERT_56,
  PAIR_CERT_57,
  PAIR_CERT_58,
  PAIR_CERT_59,
  PAIR_CERT_60,
  PAIR_CERT_61,
  PAIR_CERT_62
]

private def pairMetaOk (pr : Nat × Nat) (pc : PairCert) : Bool :=
  let segs := pc.2.2.2.2.1
  decide (pc.1 = pr.1 ∧ pc.2.1 = pr.2 ∧
    -(Int.ofNat segs.1.2) ≤ 2 * segs.1.1 ∧ 2 * segs.2.1.1 ≤ Int.ofNat segs.2.1.2 ∧
    -(Int.ofNat segs.2.2.2.2.1.2) ≤ 2 * segs.2.2.2.2.1.1 ∧
    2 * segs.2.2.2.2.2.1 ≤ Int.ofNat segs.2.2.2.2.2.2)

private theorem main_meta_checks :
    thIv.2 ≤ 217676519288 ∧
    tauIv.2 ≤ 2229886941341 ∧
    ANG_TABLE.length = 504 + 504 + 504 + 504 ∧
    K_POLY_TAGGED.length = 303 + 303 + 303 + 300 ∧
    GAMMA_L_PANELS_320.length = 80 + 80 + 80 + 80 ∧
    GAMMA_L_EVALS_320.length = 80 + 80 + 80 + 80 ∧
    COVERED_PAIRS_63.length = ALL_PAIR_CERTS.length ∧
    (COVERED_PAIRS_63.zip ALL_PAIR_CERTS).all (fun p => pairMetaOk p.1 p.2) = true ∧
    GAMMA_L_PANELS_20.all panelInDomain = true ∧
    GAMMA_L_PANELS_320.all panelInDomain = true ∧
    GAMMA_L_EVALS_320.all (fun ev => decide (ev.1.1 > s5_mStarHi)) = true := by
  decide +kernel

private theorem gamma_l_panels_20_slope_ok :
    GAMMA_L_PANELS_20.all (fun ps => decide ((evalGammaLPanel ps).1.1.1 > s5_mStarHi)) = true := by
  decide +kernel


private lemma stage3_ops_box_sound {ops : List Nat} {s0 s1 t0 t1 : Int}
    (hok : checkQuadLoop STRIPS_DATA ops [(s0, s1, t0, t1)] = true)
    (hrng : ops.all stage3OpInRange = true)
    {s t : ℝ} (hs0 : 0 ≤ s) (ht_real : t ∈ Icc (-tau_R) tau_R)
    (hOv : inAHstar_st s t ∧ inAHstar_st (-s) (-t))
    (hs_in : inIv s (s0, s1)) (ht_in : inIv t (t0, t1)) :
    ∃ iP iN : Nat, iP < 11 ∧ 11 ≤ iN ∧ iN < 22 ∧
      ∃ stP stN : StripBox, STRIPS_DATA[iP]? = some stP ∧ STRIPS_DATA[iN]? = some stN ∧
        inStripReal stP s t ∧ inStripReal stN (-s) (-t) := by
  obtain ⟨op, hop_mem, hop100, stP, stN, hP, hN, hstP, hstN⟩ :=
    checkQuadLoop_sound hok hs0 ht_real hOv ⟨(s0, s1, t0, t1), List.mem_cons_self, hs_in, ht_in⟩
  have hchk := List.all_eq_true.mp hrng op hop_mem
  unfold stage3OpInRange at hchk
  simp only [decide_eq_true_eq] at hchk
  have hbd : (op - 100) / 32 < 11 ∧ 11 ≤ (op - 100) % 32 ∧ (op - 100) % 32 < 22 :=
    hchk.resolve_left (by omega)
  exact ⟨(op - 100) / 32, (op - 100) % 32, hbd.1, hbd.2.1, hbd.2.2, stP, stN, hP, hN, hstP, hstN⟩

private lemma stage3_all_boxes_sound :
    ∀ s t : ℝ, 0 ≤ s → s ≤ th_R → t ∈ Icc (-tau_R) tau_R →
      inAHstar_st s t → inAHstar_st (-s) (-t) →
      ∃ iP iN : Nat, iP < 11 ∧ 11 ≤ iN ∧ iN < 22 ∧
        ∃ stP stN : StripBox, STRIPS_DATA[iP]? = some stP ∧ STRIPS_DATA[iN]? = some stN ∧
          inStripReal stP s t ∧ inStripReal stN (-s) (-t) := by
  intro s t hs0 hsth ht hA1 hA2
  have hO := one_pos_R
  have hOv : inAHstar_st s t ∧ inAHstar_st (-s) (-t) := ⟨hA1, hA2⟩
  have hs_full : inIv s (0, 217676519288) := by
    have hR : (thIv.2 : ℝ) / (ONE : ℝ) ≤ (217676519288 : Int) / (ONE : ℝ) := by
      rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast main_meta_checks.1
    exact ⟨by simp [hs0], le_trans hsth (le_trans inIv_th.2 hR)⟩
  have ht_full : inIv t (-2229886941341, 2229886941341) := by
    have hR : (tauIv.2 : ℝ) / (ONE : ℝ) ≤ (2229886941341 : Int) / (ONE : ℝ) := by
      rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast main_meta_checks.2.1
    have htau_le : tau_R ≤ ((2229886941341 : Int) : ℝ) / (ONE : ℝ) := le_trans inIv_tau.2 hR
    exact ⟨by push_cast; rw [neg_div]; linarith only [ht.1, htau_le], le_trans ht.2 htau_le⟩
  rcases le_or_gt t 0 with ht_le0 | ht_gt0
  · exact stage3_ops_box_sound stage3_box_00_ok stage3_ops_00_rng hs0 ht hOv hs_full
      ⟨ht_full.1, by simp [ht_le0]⟩
  · have ht_nn : inIv t (0, 2229886941341) := ⟨by simp [ht_gt0.le], ht_full.2⟩
    rcases le_or_gt (((1114943470670 : Int) : ℝ) / (ONE : ℝ)) t with ht_hi | ht_lo1
    · exact stage3_ops_box_sound stage3_box_16_ok stage3_ops_16_rng hs0 ht hOv hs_full ⟨ht_hi, ht_nn.2⟩
    · rcases le_or_gt (((108838259644 : Int) : ℝ) / (ONE : ℝ)) s with hs_hi | hs_lo1
      · exact stage3_ops_box_sound stage3_box_15_ok stage3_ops_15_rng hs0 ht hOv
          ⟨hs_hi, hs_full.2⟩ ⟨ht_nn.1, ht_lo1.le⟩
      · rcases le_or_gt (((557471735335 : Int) : ℝ) / (ONE : ℝ)) t with ht_m2 | ht_lo2
        · rcases le_or_gt s (((54419129822 : Int) : ℝ) / (ONE : ℝ)) with hs_l2 | hs_r2
          · exact stage3_ops_box_sound stage3_box_09_ok stage3_ops_09_rng hs0 ht hOv
              ⟨hs_full.1, hs_l2⟩ ⟨ht_m2, ht_lo1.le⟩
          · exact stage3_ops_box_sound stage3_box_14_ok stage3_ops_14_rng hs0 ht hOv
              ⟨hs_r2.le, hs_lo1.le⟩ ⟨ht_m2, ht_lo1.le⟩
        · rcases le_or_gt (((81628694733 : Int) : ℝ) / (ONE : ℝ)) s with hs_r3 | hs_l3
          · exact stage3_ops_box_sound stage3_box_13_ok stage3_ops_13_rng hs0 ht hOv
              ⟨hs_r3, hs_lo1.le⟩ ⟨ht_nn.1, ht_lo2.le⟩
          · rcases le_or_gt (((54419129822 : Int) : ℝ) / (ONE : ℝ)) s with hs_m3 | hs_ll3
            · rcases le_or_gt (((278735867667 : Int) : ℝ) / (ONE : ℝ)) t with ht_u3 | ht_d3
              · exact stage3_ops_box_sound stage3_box_12_ok stage3_ops_12_rng hs0 ht hOv
                  ⟨hs_m3, hs_l3.le⟩ ⟨ht_u3, ht_lo2.le⟩
              · rcases le_or_gt s (((68023912277 : Int) : ℝ) / (ONE : ℝ)) with hs_10 | hs_11
                · exact stage3_ops_box_sound stage3_box_10_ok stage3_ops_10_rng hs0 ht hOv
                    ⟨hs_m3, hs_10⟩ ⟨ht_nn.1, ht_d3.le⟩
                · exact stage3_ops_box_sound stage3_box_11_ok stage3_ops_11_rng hs0 ht hOv
                    ⟨hs_11.le, hs_l3.le⟩ ⟨ht_nn.1, ht_d3.le⟩
            · rcases le_or_gt (((27209564911 : Int) : ℝ) / (ONE : ℝ)) s with hs_m4 | hs_l4
              · rcases le_or_gt (((278735867667 : Int) : ℝ) / (ONE : ℝ)) t with ht_u4 | ht_d4
                · exact stage3_ops_box_sound stage3_box_08_ok stage3_ops_08_rng hs0 ht hOv
                    ⟨hs_m4, hs_ll3.le⟩ ⟨ht_u4, ht_lo2.le⟩
                · rcases le_or_gt (((40814347366 : Int) : ℝ) / (ONE : ℝ)) s with hs_7 | hs_456
                  · exact stage3_ops_box_sound stage3_box_07_ok stage3_ops_07_rng hs0 ht hOv
                      ⟨hs_7, hs_ll3.le⟩ ⟨ht_nn.1, ht_d4.le⟩
                  · rcases le_or_gt (((139367933833 : Int) : ℝ) / (ONE : ℝ)) t with ht_6 | ht_45
                    · exact stage3_ops_box_sound stage3_box_06_ok stage3_ops_06_rng hs0 ht hOv
                        ⟨hs_m4, hs_456.le⟩ ⟨ht_6, ht_d4.le⟩
                    · rcases le_or_gt (((69683966916 : Int) : ℝ) / (ONE : ℝ)) t with ht_5 | ht_4
                      · exact stage3_ops_box_sound stage3_box_05_ok stage3_ops_05_rng hs0 ht hOv
                          ⟨hs_m4, hs_456.le⟩ ⟨ht_5, ht_45.le⟩
                      · exact stage3_ops_box_sound stage3_box_04_ok stage3_ops_04_rng hs0 ht hOv
                          ⟨hs_m4, hs_456.le⟩ ⟨ht_nn.1, ht_4.le⟩
              · rcases le_or_gt (((278735867667 : Int) : ℝ) / (ONE : ℝ)) t with ht_3 | ht_12
                · exact stage3_ops_box_sound stage3_box_03_ok stage3_ops_03_rng hs0 ht hOv
                    ⟨hs_full.1, hs_l4.le⟩ ⟨ht_3, ht_lo2.le⟩
                · rcases le_or_gt s (((13604782455 : Int) : ℝ) / (ONE : ℝ)) with hs_1 | hs_2
                  · exact stage3_ops_box_sound stage3_box_01_ok stage3_ops_01_rng hs0 ht hOv
                      ⟨hs_full.1, hs_1⟩ ⟨ht_nn.1, ht_12.le⟩
                  · exact stage3_ops_box_sound stage3_box_02_ok stage3_ops_02_rng hs0 ht hOv
                      ⟨hs_2.le, hs_l4.le⟩ ⟨ht_nn.1, ht_12.le⟩

private lemma all_pair_certs_ok :
    ∀ pc ∈ ALL_PAIR_CERTS, checkStage4Pair ANG_TABLE GAMMA_STAR_CHORDS STRIPS_DATA pc = true := by
  dsimp only [ALL_PAIR_CERTS]
  refine List.forall_mem_cons.mpr ⟨pair_00_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_01_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_02_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_03_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_04_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_05_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_06_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_07_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_08_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_09_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_10_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_11_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_12_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_13_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_14_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_15_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_16_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_17_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_18_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_19_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_20_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_21_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_22_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_23_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_24_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_25_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_26_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_27_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_28_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_29_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_30_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_31_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_32_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_33_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_34_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_35_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_36_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_37_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_38_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_39_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_40_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_41_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_42_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_43_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_44_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_45_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_46_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_47_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_48_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_49_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_50_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_51_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_52_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_53_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_54_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_55_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_56_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_57_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_58_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_59_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_60_ok, ?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_61_ok, ?_⟩
  exact List.forall_mem_singleton.mpr pair_62_ok


theorem c13b_lebesgue_universal_cover_ub_proof :
    lebesgueUniversalCoverConst < ENNReal.ofReal (211023203 / 250000000 : ℝ) ∧
    ∃ K : Set Plane, IsConvexUniversalCover K ∧
      volume K < ENNReal.ofReal (211023203 / 250000000 : ℝ) := by
  have hm := main_meta_checks
  have hAng : ∀ e ∈ ANG_TABLE, checkAngEntry S_POLY_PLANES S_POLY_VERTS e = true :=
    forall_of_shards4 hm.2.2.1 ang_table_shard_01_ok ang_table_shard_02_ok ang_table_shard_03_ok ang_table_shard_04_ok
  have hTab : ∀ e ∈ ANG_TABLE,
      0 < e.1.2 ∧ inVec2 (unitVec (degToRad e.1.1 e.1.2)) e.2.1 ∧
      (∀ z ∈ exactPolySet S_POLY_PLANES,
        dot2 (unitVec (degToRad e.1.1 e.1.2)) z ≤ (e.2.2.1.1 : ℝ) / (ONE : ℝ) ∧
        dot2 (-unitVec (degToRad e.1.1 e.1.2)) z ≤ (e.2.2.1.2 : ℝ) / (ONE : ℝ)) :=
    fun e he => checkAngEntry_sound s_poly_verts_ok.1 s_poly_verts_ok.2 (hAng e he)
  have hS4 : ∀ pr ∈ COVERED_PAIRS_63, ∃ pc : PairCert,
      pc.1 = pr.1 ∧ pc.2.1 = pr.2 ∧
      let segs := pc.2.2.2.2.1;
      -(Int.ofNat segs.1.2) ≤ 2 * segs.1.1 ∧ 2 * segs.2.1.1 ≤ Int.ofNat segs.2.1.2 ∧
      -(Int.ofNat segs.2.2.2.2.1.2) ≤ 2 * segs.2.2.2.2.1.1 ∧
      2 * segs.2.2.2.2.2.1 ≤ Int.ofNat segs.2.2.2.2.2.2 ∧
      checkStage4Pair ANG_TABLE GAMMA_STAR_CHORDS STRIPS_DATA pc = true := by
    intro pr hpr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hpr
    have hlen_eq : COVERED_PAIRS_63.length = ALL_PAIR_CERTS.length := hm.2.2.2.2.2.2.1
    have hi_pc : i < ALL_PAIR_CERTS.length := by omega
    have hi_zip : i < (COVERED_PAIRS_63.zip ALL_PAIR_CERTS).length := by
      rw [List.length_zip]; omega
    have hmeta := List.all_eq_true.mp hm.2.2.2.2.2.2.2.1 _ (List.getElem_mem hi_zip)
    simp only [List.getElem_zip, pairMetaOk, decide_eq_true_eq] at hmeta
    exact ⟨ALL_PAIR_CERTS[i]'hi_pc, hmeta.1, hmeta.2.1, hmeta.2.2.1, hmeta.2.2.2.1,
      hmeta.2.2.2.2.1, hmeta.2.2.2.2.2, all_pair_certs_ok _ (List.getElem_mem hi_pc)⟩
  have hdom20 : ∀ ps ∈ GAMMA_L_PANELS_20, panelInDomain ps = true :=
    List.all_eq_true.mp hm.2.2.2.2.2.2.2.2.1
  have hsl20 : ∀ ps ∈ GAMMA_L_PANELS_20, (evalGammaLPanel ps).1.1.1 > s5_mStarHi := fun ps hps =>
    of_decide_eq_true (List.all_eq_true.mp gamma_l_panels_20_slope_ok ps hps)
  have hdom320 : ∀ ps ∈ GAMMA_L_PANELS_320, panelInDomain ps = true :=
    List.all_eq_true.mp hm.2.2.2.2.2.2.2.2.2.1
  have hzip320_all : (GAMMA_L_PANELS_320.zip GAMMA_L_EVALS_320).all
      (fun pr => let r := evalGammaLPanel pr.1; r.2 && decide (r.1 == pr.2)) = true :=
    forall_zip_of_shards4 hm.2.2.2.2.1 hm.2.2.2.2.2.1
      gamma_l_panels_shard_01_ok gamma_l_panels_shard_02_ok
      gamma_l_panels_shard_03_ok gamma_l_panels_shard_04_ok
  have hzip320 : GAMMA_L_PANELS_320.length = GAMMA_L_EVALS_320.length ∧
      (GAMMA_L_PANELS_320.zip GAMMA_L_EVALS_320).all
        (fun pr => let r := evalGammaLPanel pr.1; r.2 && decide (r.1 == pr.2)) = true :=
    ⟨by rw [hm.2.2.2.2.1, hm.2.2.2.2.2.1], hzip320_all⟩
  have hsl320 : ∀ ps ∈ GAMMA_L_PANELS_320, (evalGammaLPanel ps).1.1.1 > s5_mStarHi := by
    intro ps hps
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hps
    have hi_ev : i < GAMMA_L_EVALS_320.length := by omega
    have hi_zip : i < (GAMMA_L_PANELS_320.zip GAMMA_L_EVALS_320).length := by
      rw [List.length_zip]; omega
    have hpr := List.all_eq_true.mp hzip320_all _ (List.getElem_mem hi_zip)
    simp only [List.getElem_zip, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpr
    have hev := of_decide_eq_true (List.all_eq_true.mp hm.2.2.2.2.2.2.2.2.2.2 _ (List.getElem_mem hi_ev))
    rw [hpr.2]
    exact hev
  have hKTagged : ∀ tp ∈ K_POLY_TAGGED, checkKPolyTaggedPlane GAMMA_L_EVALS_320 tp.1 tp.2 = true :=
    forall_of_shards4 hm.2.2.2.1 k_poly_planes_shard_01_ok k_poly_planes_shard_02_ok
      k_poly_planes_shard_03_ok k_poly_planes_shard_04_ok
  exact universal_cover_K_poly
    (kTagged := K_POLY_TAGGED) (kPlanes := K_POLY_PLANES)
    (panels320 := GAMMA_L_PANELS_320) (evals320 := GAMMA_L_EVALS_320)
    rfl k_poly_area_ok hTab stage3_all_boxes_sound stage3_feasible_pairs_ok hS4
    gamma_star_chords_ok hdom20 hsl20 gamma_l_tiling_320_ok hdom320 hzip320 hsl320 hKTagged

end C13b
