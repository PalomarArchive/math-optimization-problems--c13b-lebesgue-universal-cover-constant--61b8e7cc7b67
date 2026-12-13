module

public import LebesgueCover.CertCore
public import LebesgueCover.Data.CoreData
public import LebesgueCover.Data.KPoly

@[expose] public section

namespace C13b

theorem gamma_l_panels_shard_04_ok :
    (((GAMMA_L_PANELS_320.drop 240).take 80).zip
     ((GAMMA_L_EVALS_320.drop 240).take 80)).all
      (fun pr => let r := evalGammaLPanel pr.1; r.2 && decide (r.1 == pr.2)) = true := by decide +kernel
theorem k_poly_planes_shard_04_ok :
    ((K_POLY_TAGGED.drop 909).take 300).all
      (fun p => checkKPolyTaggedPlane GAMMA_L_EVALS_320 p.1 p.2) = true := by decide +kernel

end C13b
