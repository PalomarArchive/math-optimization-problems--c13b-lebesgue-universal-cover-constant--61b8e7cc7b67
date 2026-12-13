module

public import LebesgueCover.CertCore
public import LebesgueCover.Data.CoreData
public import LebesgueCover.Data.KPoly

@[expose] public section

namespace C13b

theorem k_poly_area_ok : checkKPolyArea 1 1108 1166 K_POLY_PLANES = true := by decide +kernel
theorem gamma_l_tiling_320_ok : checkGammaLPanelsTiling GAMMA_L_PANELS_320 = true := by decide +kernel
theorem gamma_star_chords_ok : checkGammaStarChords GAMMA_STAR_CHORDS GAMMA_L_PANELS_20 P1_ARC_DEGS P4_ARC_DEGS = true := by decide +kernel
theorem gamma_l_panels_shard_01_ok :
    (((GAMMA_L_PANELS_320.drop 0).take 80).zip
     ((GAMMA_L_EVALS_320.drop 0).take 80)).all
      (fun pr => let r := evalGammaLPanel pr.1; r.2 && decide (r.1 == pr.2)) = true := by decide +kernel
theorem k_poly_planes_shard_01_ok :
    ((K_POLY_TAGGED.drop 0).take 303).all
      (fun p => checkKPolyTaggedPlane GAMMA_L_EVALS_320 p.1 p.2) = true := by decide +kernel

end C13b
