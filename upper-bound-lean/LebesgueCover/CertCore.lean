module

public import LebesgueCover.IntervalCore


@[expose] public section

namespace C13b

abbrev ExactPlane := Int × Int × Int
abbrev StripBox := (Int × Int) × (Int × Int) × (Int × Int) × (Int × Int)
abbrev QuadBox := Int × Int × Int × Int
abbrev GammaChord := Vec2Iv × Vec2Iv × Int
abbrev AngEntry := (Int × Nat) × Vec2Iv × (Int × Int) × (Nat × Nat)

def Y_SCALE : Nat := 268435456

@[inline] def ivLt (a b : Iv) : Bool := decide (a.2 < b.1)
@[inline] def ivGt (a b : Iv) : Bool := decide (a.1 > b.2)
@[inline] def ivLe (a b : Iv) : Bool := decide (a.2 ≤ b.1)
@[inline] def ivGe (a b : Iv) : Bool := decide (a.1 ≥ b.2)

@[inline] def v2Neg (a : Vec2Iv) : Vec2Iv := (ivNeg a.1, ivNeg a.2)
@[inline] def v2Hull (a b : Vec2Iv) : Vec2Iv := (ivUnion a.1 b.1, ivUnion a.2 b.2)

@[inline] def v2CosSinDegVal (num : Int) (den : Nat) : Vec2Iv := (ivCosSinDeg num den).1


def nBCIv : Vec2Iv := (ONE_IV, ZERO_IV)
def nABIv : Vec2Iv := (HALF_IV, S3H_IV)
def nFAIv : Vec2Iv := (ivNeg HALF_IV, S3H_IV)
def nEFIv : Vec2Iv := (ivNeg ONE_IV, ZERO_IV)
def nDEIv : Vec2Iv := (ivNeg HALF_IV, ivNeg S3H_IV)
def nCDIv : Vec2Iv := (HALF_IV, ivNeg S3H_IV)
def nE0Iv : Vec2Iv := (ivNeg S3H_IV, ivNeg HALF_IV)

def nCIv : Vec2Iv := v2CosSinDegVal (-142253) 5000
def nEIv : Vec2Iv := v2CosSinDegVal (-742253) 5000
def nFIv : Vec2Iv := v2CosSinDegVal 757747 5000
def nBIv : Vec2Iv := v2CosSinDegVal 157747 5000
def nDpIv : Vec2Iv := v2CosSinDegVal (-457747) 5000
def nCpIv : Vec2Iv := v2CosSinDegVal (-157747) 5000
def nEpIv : Vec2Iv := v2CosSinDegVal (-757747) 5000
def nFpIv : Vec2Iv := v2CosSinDegVal 742253 5000

def A1Iv : Vec2Iv := (ZERO_IV, INV_S3_IV)
def B1Iv : Vec2Iv := (HALF_IV, ivDivNat INV_S3_IV 2)
def C1Iv : Vec2Iv := (HALF_IV, ivNeg (ivDivNat INV_S3_IV 2))
def D1Iv : Vec2Iv := (ZERO_IV, ivNeg INV_S3_IV)
def E1Iv : Vec2Iv := (ivNeg HALF_IV, ivNeg (ivDivNat INV_S3_IV 2))
def F1Iv : Vec2Iv := (ivNeg HALF_IV, ivDivNat INV_S3_IV 2)

def C3Iv : Vec2Iv := (lineInterIv nBCIv HALF_IV nCIv HALF_IV).1
def C2Iv : Vec2Iv := (lineInterIv nCDIv HALF_IV nCIv HALF_IV).1
def E3Iv : Vec2Iv := (lineInterIv nDEIv HALF_IV nEIv HALF_IV).1
def E2Iv : Vec2Iv := (lineInterIv nEFIv HALF_IV nEIv HALF_IV).1
def F3Iv : Vec2Iv := (lineInterIv nEFIv HALF_IV nFIv HALF_IV).1
def F2Iv : Vec2Iv := (lineInterIv nFAIv HALF_IV nFIv HALF_IV).1
def B3Iv : Vec2Iv := (lineInterIv nABIv HALF_IV nBIv HALF_IV).1
def B2Iv : Vec2Iv := (lineInterIv nBCIv HALF_IV nBIv HALF_IV).1
def DpDEIv : Vec2Iv := (lineInterIv nDEIv HALF_IV nDpIv HALF_IV).1
def DpCDIv : Vec2Iv := (lineInterIv nCDIv HALF_IV nDpIv HALF_IV).1
def CpCDIv : Vec2Iv := (lineInterIv nCDIv HALF_IV nCpIv HALF_IV).1

def uDCIv : Vec2Iv := (S3H_IV, HALF_IV)
def uMEIv : Vec2Iv := (ivNeg S3H_IV, HALF_IV)
def MmidIv : Vec2Iv := (ivDivNat (ivAdd D1Iv.1 E1Iv.1) 2, ivDivNat (ivAdd D1Iv.2 E1Iv.2) 2)

def tGIv : Iv :=
  let v := v2Sub D1Iv F3Iv
  let b := ivScaleInt (v2Dot v uDCIv) 2
  let c := ivSub (v2Dot v v) ONE_IV
  ivDivNat (ivAdd (ivNeg b) (ivSqrt (ivSub (ivSq b) (ivScaleInt c 4)))) 2

def GIv : Vec2Iv := v2Add D1Iv (v2Scale tGIv uDCIv)
def KIv : Vec2Iv := v2Add F3Iv nCIv
def IIv : Vec2Iv := v2Add B3Iv nEIv
def HIv : Vec2Iv := v2Add C3Iv nEFIv
def JIv : Vec2Iv := (circleCircleUpperIv B3Iv C3Iv true).1
def PIv : Vec2Iv := v2Add GIv nFAIv
def QIv : Vec2Iv := v2Add E3Iv nABIv
def XIv : Vec2Iv := (circleCircleUpperIv GIv E3Iv true).1

def tauIv : Iv := v2Dot (v2Sub E3Iv MmidIv) uMEIv

def thIv : Iv := (217676518688, 217676519288)

def L_iv (sp : Iv) : Vec2Iv × Bool :=
  let phi := ivSub (ivNeg (ivDivNat PI_IV 6)) sp
  let cs := ivCosSin phi
  let xL := ivAdd (ivNeg HALF_IV) cs.1.1
  let yL := ivMul (ivSub xL ONE_IV) INV_S3_IV
  ((xL, yL), cs.2)

def N_iv (tp : Iv) : Vec2Iv := v2Add MmidIv (v2Scale tp uMEIv)

def X_iv (sp tp : Iv) : Vec2Iv × Bool :=
  let l := L_iv sp
  if !l.2 then ((ZERO_IV, ZERO_IV), false)
  else circleCircleUpperIv l.1 (N_iv tp) true

def LthIv : Vec2Iv := (L_iv thIv).1
def X00Iv : Vec2Iv := (X_iv ZERO_IV ZERO_IV).1
def XrtIv : Vec2Iv := (X_iv thIv tauIv).1

def TahIv : Vec2Iv :=
  let v := v2Sub X00Iv LthIv
  let d2 := v2Dot v v
  let k := ivInv d2
  let s := ivDiv (ivSqrt (ivSub d2 ONE_IV)) d2
  (ivAdd LthIv.1 (ivAdd (ivMul k v.1) (ivMul s v.2)),
   ivAdd LthIv.2 (ivSub (ivMul k v.2) (ivMul s v.1)))

def nBaseIv : Vec2Iv := v2Sub TahIv LthIv
def cBaseIv : Iv := v2Dot nBaseIv X00Iv
def vXTIv : Vec2Iv := v2Sub TahIv X00Iv
def vLTIv : Vec2Iv := v2Sub TahIv LthIv

def lamQRIv : Iv := ivDiv (ivSub CSTAR_IV (v2Dot NSTAR_IV X00Iv)) (v2Dot NSTAR_IV vXTIv)
def QRIv : Vec2Iv := v2Add X00Iv (v2Scale lamQRIv vXTIv)

def lamQLIv : Iv := (3810230919610 - 200000, 3810230919610 + 200000)
def sQLIv : Iv := (96267195031 - 1500000, 96267195031 + 1500000)
def tQLIv : Iv := (274392050420 - 1500000, 274392050420 + 1500000)
def QLIv : Vec2Iv := (X_iv (ivNeg sQLIv) (ivNeg tQLIv)).1
def tTahIv : Iv := (1606319570811 - 500000, 1606319570811 + 500000)
def PhiTahIv : Vec2Iv := (X_iv (ivNeg thIv) (ivNeg tTahIv)).1

def RIv : Vec2Iv := (lineInterIv nFIv HALF_IV nABIv ZERO_IV).1
def SIv : Vec2Iv :=
  let dx := ivSub HALF_IV RIv.1
  (HALF_IV, ivSub RIv.2 (ivSqrt (ivSub ONE_IV (ivSq dx))))
def ToldIv : Vec2Iv := (circleCircleUpperIv SIv B3Iv false).1
def UIv : Vec2Iv :=
  let uE0p : Vec2Iv := (ivNeg HALF_IV, S3H_IV)
  let p0 := v2Scale HALF_IV nE0Iv
  let v := v2Sub p0 C3Iv
  let b := ivScaleInt (v2Dot v uE0p) 2
  let c := ivSub (v2Dot v v) ONE_IV
  let t := ivDivNat (ivAdd (ivNeg b) (ivSqrt (ivSub (ivSq b) (ivScaleInt c 4)))) 2
  v2Add p0 (v2Scale t uE0p)
def uSTIv : Vec2Iv := v2Sub ToldIv SIv
def uRSIv : Vec2Iv := v2Sub SIv RIv
def nEHExact : ExactPlane := (-17556496195988, -1120022830841, 8927890472253)


def X_jac_with_p_iv (sp tp : Iv) (p : Vec2Iv) : (Vec2Iv × Vec2Iv) × Bool :=
  let l := L_iv sp
  let phi := ivSub (ivNeg (ivDivNat PI_IV 6)) sp
  let cs := ivCosSin phi
  if !l.2 || !cs.2 then (( (ZERO_IV, ZERO_IV), (ZERO_IV, ZERO_IV) ), false)
  else
    let rL := v2Sub p l.1
    let rN := v2Sub p (N_iv tp)
    let det := v2Cross rL rN
    if det.2 ≥ 0 then (( (ZERO_IV, ZERO_IV), (ZERO_IV, ZERO_IV) ), false)
    else
      let idet := ivInv det
      let dL : Vec2Iv := (cs.1.2, ivMul cs.1.2 INV_S3_IV)
      let rs := v2Dot rL dL
      let rt := v2Dot rN uMEIv
      let dXs : Vec2Iv := (ivMul (ivMul rs rN.2) idet, ivMul (ivNeg (ivMul rs rN.1)) idet)
      let dXt : Vec2Iv := (ivMul (ivNeg (ivMul rt rL.2)) idet, ivMul (ivMul rt rL.1) idet)
      ((dXs, dXt), true)

def X_jac_iv (sp tp : Iv) : (Vec2Iv × Vec2Iv × Vec2Iv) × Bool :=
  let px := X_iv sp tp
  if !px.2 then (( (ZERO_IV, ZERO_IV), (ZERO_IV, ZERO_IV), (ZERO_IV, ZERO_IV) ), false)
  else
    let j := X_jac_with_p_iv sp tp px.1
    ((px.1, j.1.1, j.1.2), j.2)

def X_jac_mvf_iv (sp tp : Iv) : (Vec2Iv × Vec2Iv × Vec2Iv) × Bool :=
  let j0 := X_jac_iv sp tp
  if !j0.2 then j0
  else
    let sm := divFloorNat (sp.1 + sp.2) 2
    let tm := divFloorNat (tp.1 + tp.2) 2
    let ds : Iv := (sp.1 - sm, sp.2 - sm)
    let dt : Iv := (tp.1 - tm, tp.2 - tm)
    let pm := X_iv (sm, sm) (tm, tm)
    if !pm.2 then (( (ZERO_IV, ZERO_IV), (ZERO_IV, ZERO_IV), (ZERO_IV, ZERO_IV) ), false)
    else
      let dXs0 := j0.1.2.1; let dXt0 := j0.1.2.2
      let pTight : Vec2Iv :=
        (ivAdd pm.1.1 (ivAdd (ivMul dXs0.1 ds) (ivMul dXt0.1 dt)),
         ivAdd pm.1.2 (ivAdd (ivMul dXs0.2 ds) (ivMul dXt0.2 dt)))
      let j1 := X_jac_with_p_iv sp tp pTight
      ((pTight, j1.1.1, j1.1.2), j1.2)

def segDist2MinGtOne (pa pb ctr : Vec2Iv) : Bool :=
  if (v2Dist2 pa ctr).1 ≤ ONE || (v2Dist2 pb ctr).1 ≤ ONE then false
  else
    let dv := v2Sub pb pa
    let r0 := v2Sub pa ctr
    let r1 := v2Sub pb ctr
    if (v2Dot r0 dv).1 ≥ 0 then true
    else if (v2Dot r1 dv).2 ≤ 0 then true
    else
      let c0 := v2Dot r0 r0
      let c1 := ivScaleInt (v2Dot r0 dv) 2
      let c2 := v2Dot dv dv
      if c2.1 ≤ 0 then false
      else (ivSub c0 (ivDiv (ivSq c1) (ivScaleInt c2 4))).1 > ONE

@[inline] def segDist2MaxLtOne (pa pb ctr : Vec2Iv) : Bool :=
  decide ((v2Dist2 pa ctr).2 < ONE && (v2Dist2 pb ctr).2 < ONE)


def checkAllRange (n : Nat) (f : Nat → Bool) : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | k + 1 => if f k then go k else false
  go n

def checkStage1 : Bool :=
  let okDeg := (ivCosSinDeg (-142253) 5000).2 && (ivCosSinDeg (-742253) 5000).2 &&
    (ivCosSinDeg 757747 5000).2 && (ivCosSinDeg 157747 5000).2 &&
    (ivCosSinDeg (-457747) 5000).2 && (ivCosSinDeg (-157747) 5000).2 &&
    (ivCosSinDeg (-757747) 5000).2 && (ivCosSinDeg 742253 5000).2
  let okInter := (lineInterIv nBCIv HALF_IV nCIv HALF_IV).2 &&
    (lineInterIv nCDIv HALF_IV nCIv HALF_IV).2 &&
    (lineInterIv nDEIv HALF_IV nEIv HALF_IV).2 &&
    (lineInterIv nEFIv HALF_IV nEIv HALF_IV).2 &&
    (lineInterIv nEFIv HALF_IV nFIv HALF_IV).2 &&
    (lineInterIv nFAIv HALF_IV nFIv HALF_IV).2 &&
    (lineInterIv nABIv HALF_IV nBIv HALF_IV).2 &&
    (lineInterIv nBCIv HALF_IV nBIv HALF_IV).2 &&
    (lineInterIv nDEIv HALF_IV nDpIv HALF_IV).2 &&
    (lineInterIv nCDIv HALF_IV nDpIv HALF_IV).2 &&
    (lineInterIv nCDIv HALF_IV nCpIv HALF_IV).2 &&
    (lineInterIv nFIv HALF_IV nABIv ZERO_IV).2 &&
    (circleCircleUpperIv B3Iv C3Iv true).2 &&
    (circleCircleUpperIv GIv E3Iv true).2 &&
    (circleCircleUpperIv SIv B3Iv false).2 &&
    (X_iv ZERO_IV ZERO_IV).2 && (X_iv thIv tauIv).2 &&
    (X_iv (ivNeg sQLIv) (ivNeg tQLIv)).2 && (X_iv (ivNeg thIv) (ivNeg tTahIv)).2
  let lLo := L_iv (-thIv.1, -thIv.1)
  let lHi := L_iv (-thIv.2, -thIv.2)
  let okTh := lLo.2 && lHi.2 && ivLt lLo.1.1 GIv.1 && ivGt lHi.1.1 GIv.1
  let vXL := v2Sub X00Iv LthIv
  let okTah := decide ((v2Dot vXL vXL).1 > ONE) &&
    ivGt (v2Dot NSTAR_IV X00Iv) CSTAR_IV &&
    decide (lamQRIv.1 > 0 && lamQRIv.2 < ONE)
  let pQL := v2Add X00Iv (v2Scale lamQLIv vXTIv)
  let okQL :=
    let l1 := L_iv (sQLIv.1, sQLIv.1); let l2 := L_iv (sQLIv.2, sQLIv.2)
    l1.2 && l2.2 &&
    decide ((v2Dist2 pQL l1.1).2 < ONE && (v2Dist2 pQL l2.1).1 > ONE) &&
    decide ((v2Dist2 pQL (N_iv (tQLIv.1, tQLIv.1))).1 > ONE &&
            (v2Dist2 pQL (N_iv (tQLIv.2, tQLIv.2))).2 < ONE) &&
    decide ((v2Dot NSTAR_IV QLIv).1 ≤ CSTAR_IV.2 && (v2Dot NSTAR_IV QLIv).2 ≥ CSTAR_IV.1) &&
    decide ((v2Dist2 TahIv (N_iv (tTahIv.1, tTahIv.1))).1 > ONE &&
            (v2Dist2 TahIv (N_iv (tTahIv.2, tTahIv.2))).2 < ONE)
  let okChord := checkAllRange 32 fun i =>
    let lm : Iv := (divFloorNat (Int.ofNat i * ONE) 32, divCeilNat (Int.ofNat (i + 1) * ONE) 32)
    let pSeg := v2Add QLIv (v2Scale lm (v2Sub QRIv QLIv))
    let okRN := decide ((v2Dist2 pSeg LthIv).1 > ONE && (v2Dist2 pSeg (N_iv (ivNeg tauIv))).1 > ONE)
    let okD1 := segDist2MinGtOne D1Iv DpDEIv pSeg
    let okD2 := segDist2MinGtOne DpDEIv DpCDIv pSeg
    let okD3 := segDist2MinGtOne DpCDIv D1Iv pSeg
    okRN && okD1 && okD2 && okD3
  let outerVerts : List Vec2Iv := [PIv, QIv, TahIv, XrtIv, B1Iv, F1Iv, C3Iv, GIv, D1Iv, E3Iv]
  let okOuter := outerVerts.all fun v => ivLt (v2Dot NSTAR_IV v) CSTAR_IV
  let okEH :=
    decide (uSTIv.2.2 < 0) && decide (uRSIv.2.2 < 0) &&
    decide ((v2Dot uRSIv (v2Sub F3Iv RIv)).2 < 0) &&
    decide ((v2Dot uSTIv (v2Sub UIv SIv)).1 > ONE) &&
    decide ((v2Dot uSTIv (v2Sub JIv SIv)).1 > ONE) &&
    decide ((v2Dot nEpIv UIv).1 > HALF_IV.2) &&
    decide ((v2Dot nEpIv ToldIv).1 > HALF_IV.2) &&
    decide ((v2Dot nEpIv JIv).1 > HALF_IV.2) &&
    decide ((v2Dot nE0Iv ToldIv).1 > HALF_IV.2) &&
    decide ((v2Dot nE0Iv JIv).1 > HALF_IV.2) &&
    let nEHv : Vec2Iv := ((nEHExact.1, nEHExact.1), (nEHExact.2.1, nEHExact.2.1))
    decide ((v2Dot nEHv UIv).2 ≤ nEHExact.2.2 && (v2Dot nEHv ToldIv).2 ≤ nEHExact.2.2 &&
            (v2Dot nEHv JIv).1 > nEHExact.2.2) &&
    let rF2 : Vec2Iv :=
      (ivSub (ivDivNat F2Iv.1 2) (ivMulPos F2Iv.2 S3H_IV),
       ivSub (ivNeg (ivMulPos F2Iv.1 S3H_IV)) (ivDivNat F2Iv.2 2))
    decide ((v2Dot uRSIv (v2Sub rF2 RIv)).2 < 0)
  okDeg && okInter && okTh && okTah && okQL && okChord && okOuter && okEH

def checkStage2 : Bool :=
  let vAll : Iv := (-tauIv.2, tauIv.2)
  let okODE := checkAllRange 16 fun ks =>
    let k0 : Int := Int.ofNat ks - 8
    let sB : Iv := ((ivDivNat (ivScaleInt thIv k0) 8).1, (ivDivNat (ivScaleInt thIv (k0 + 1)) 8).2)
    let phiB := ivSub (ivNeg (ivDivNat PI_IV 6)) sB
    let cs := ivCosSin phiB
    if !cs.2 || cs.1.2.2 ≥ 0 then false
    else
      let dLB : Vec2Iv := (cs.1.2, ivMul cs.1.2 INV_S3_IV)
      if (v2Dot dLB uDCIv).2 ≥ 0 then false
      else
        checkAllRange 16 fun kt =>
          let j0 : Int := Int.ofNat kt - 8
          let tB : Iv := ((ivDivNat (ivScaleInt tauIv j0) 8).1, (ivDivNat (ivScaleInt tauIv (j0 + 1)) 8).2)
          let jac := X_jac_iv sB tB
          let lb := L_iv sB
          if !jac.2 || !lb.2 then false
          else
            let pB := jac.1.1; let dXtB := jac.1.2.2
            let rLB := v2Sub pB lb.1; let rNB := v2Sub pB (N_iv tB)
            decide ((v2Dot (v2Sub pB (N_iv vAll)) uMEIv).1 > 0) &&
            decide ((v2Cross rLB rNB).2 < 0) &&
            decide ((v2Dot dXtB uDCIv).1 > 0) &&
            decide ((v2Cross uDCIv rNB).1 > 0) &&
            decide ((v2Cross NSTAR_IV rNB).2 < 0) &&
            decide ((v2Cross nBaseIv rNB).2 < 0)
  let okLK := checkAllRange 8 fun ks =>
    let k0 : Int := Int.ofNat ks - 4
    let sB : Iv := ((ivDivNat (ivScaleInt thIv k0) 4).1, (ivDivNat (ivScaleInt thIv (k0 + 1)) 4).2)
    let ls := L_iv sB
    if !ls.2 then false
    else
      checkAllRange 8 fun ku =>
        let j0 : Int := Int.ofNat ku - 4
        let uB : Iv := ((ivDivNat (ivScaleInt thIv j0) 4).1, (ivDivNat (ivScaleInt thIv (j0 + 1)) 4).2)
        let phiMu := ivAdd (ivNeg (ivDivNat PI_IV 6)) uB
        let cs := ivCosSin phiMu
        let lmu := L_iv (ivNeg uB)
        if !cs.2 || !lmu.2 then false
        else
          let dLmu : Vec2Iv := (ivNeg cs.1.2, ivNeg (ivMul cs.1.2 INV_S3_IV))
          let dKdu := v2Refl60 dLmu
          let Ku := v2Refl60 lmu.1
          let deriv := ivScaleInt (v2Dot (v2Sub ls.1 Ku) dKdu) (-2)
          decide (deriv.1 > 0)
  let okUpR := decide ((v2Cross nBaseIv (v2Sub QRIv LthIv)).1 > 0 &&
                       (v2Cross nBaseIv (v2Neg uDCIv)).1 > 0)
  let sChord : Iv := (-thIv.2, thIv.2)
  let lChord := L_iv sChord
  let okUpChord := lChord.2 && checkAllRange 32 fun i =>
    let lm : Iv := (divFloorNat (Int.ofNat i * ONE) 32, divCeilNat (Int.ofNat (i + 1) * ONE) 32)
    let pSeg := v2Add QLIv (v2Scale lm (v2Sub QRIv QLIv))
    decide ((v2Cross NSTAR_IV (v2Sub pSeg lChord.1)).1 > 0)
  okODE && okLK && okUpR && okUpChord


def evalMvfBox (s0 s1 t0 t1 : Int) : (Vec2Iv × Vec2Iv × Vec2Iv × Vec2Iv × Iv × Iv) × Bool :=
  let sm := divFloorNat (s0 + s1) 2
  let tm := divFloorNat (t0 + t1) 2
  let ds : Iv := (s0 - sm, s1 - sm)
  let dt : Iv := (t0 - tm, t1 - tm)
  let pm := X_iv (sm, sm) (tm, tm)
  let jac := X_jac_iv (s0, s1) (t0, t1)
  if !pm.2 || !jac.2 then (((ZERO_IV, ZERO_IV), (ZERO_IV, ZERO_IV), (ZERO_IV, ZERO_IV), (ZERO_IV, ZERO_IV), ZERO_IV, ZERO_IV), false)
  else
    let dXs := jac.1.2.1; let dXt := jac.1.2.2
    let pBox : Vec2Iv :=
      (ivAdd pm.1.1 (ivAdd (ivMul dXs.1 ds) (ivMul dXt.1 dt)),
       ivAdd pm.1.2 (ivAdd (ivMul dXs.2 ds) (ivMul dXt.2 dt)))
    let ns := ivAdd (v2Dot NSTAR_IV pm.1) (ivAdd (ivMul (v2Dot NSTAR_IV dXs) ds) (ivMul (v2Dot NSTAR_IV dXt) dt))
    let us := ivAdd (v2Dot UALONG_IV pm.1) (ivAdd (ivMul (v2Dot UALONG_IV dXs) ds) (ivMul (v2Dot UALONG_IV dXt) dt))
    ((pBox, pm.1, dXs, dXt, ns, us), true)

@[inline] def inStripBox (st : StripBox) (s0 s1 t0 t1 : Int) (uIv vIv : Iv) : Bool :=
  decide (s0 ≥ st.1.1 && s1 ≤ st.1.2 &&
          t0 ≥ st.2.1.1 && t1 ≤ st.2.1.2 &&
          uIv.1 ≥ st.2.2.1.1 && uIv.2 ≤ st.2.2.1.2 &&
          vIv.1 ≥ st.2.2.2.1 && vIv.2 ≤ st.2.2.2.2)

def checkQuadLeaf (strips : List StripBox) (b : QuadBox) (tag : Nat) : Bool :=
  let s0 := b.1; let s1 := b.2.1; let t0 := b.2.2.1; let t1 := b.2.2.2
  let mp := evalMvfBox s0 s1 t0 t1
  let mn := evalMvfBox (-s1) (-s0) (-t1) (-t0)
  if !mp.2 || !mn.2 then false
  else
    let pPos := mp.1.1; let pmPos := mp.1.2.1; let dXsP := mp.1.2.2.1; let dXtP := mp.1.2.2.2.1
    let nsPos := mp.1.2.2.2.2.1; let uPos := mp.1.2.2.2.2.2
    let nsNeg := mn.1.2.2.2.2.1; let uNeg := mn.1.2.2.2.2.2
    if tag == 2 then
      ivLe nsPos CSTAR_IV && ivLe nsNeg CSTAR_IV
    else if tag == 3 then
      let sm := divFloorNat (s0 + s1) 2; let tm := divFloorNat (t0 + t1) 2
      let ds : Iv := (s0 - sm, s1 - sm); let dt : Iv := (t0 - tm, t1 - tm)
      let nbPos := ivAdd (v2Dot nBaseIv pmPos) (ivAdd (ivMul (v2Dot nBaseIv dXsP) ds) (ivMul (v2Dot nBaseIv dXtP) dt))
      let crPos := v2Cross vLTIv (v2Sub pPos LthIv)
      (decide (crPos.2 < 0) || ivGt nbPos cBaseIv) && ivLe nsNeg CSTAR_IV
    else if tag == 4 then
      let sm := divFloorNat (s0 + s1) 2; let tm := divFloorNat (t0 + t1) 2
      let ds : Iv := (s0 - sm, s1 - sm); let dt : Iv := (t0 - tm, t1 - tm)
      let nbPos := ivAdd (v2Dot nBaseIv pmPos) (ivAdd (ivMul (v2Dot nBaseIv dXsP) ds) (ivMul (v2Dot nBaseIv dXtP) dt))
      let crPos := v2Cross vLTIv (v2Sub pPos LthIv)
      decide (crPos.1 > 0) && ivLt nbPos cBaseIv && ivLe nsPos CSTAR_IV
    else if tag ≥ 100 then
      let code := tag - 100
      let iPos := code / 32
      let iNeg := code % 32
      match strips[iPos]?, strips[iNeg]? with
      | some stP, some stN =>
        inStripBox stP s0 s1 t0 t1 uPos nsPos &&
        inStripBox stN (-s1) (-s0) (-t1) (-t0) uNeg nsNeg
      | _, _ => false
    else false

def checkQuadLoop (strips : List StripBox) : List Nat → List QuadBox → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | op :: ops, b :: stk =>
    let s0 := b.1; let s1 := b.2.1; let t0 := b.2.2.1; let t1 := b.2.2.2
    if op == 0 then
      let sm := divFloorNat (s0 + s1) 2
      checkQuadLoop strips ops ((s0, sm, t0, t1) :: (sm, s1, t0, t1) :: stk)
    else if op == 1 then
      let tm := divFloorNat (t0 + t1) 2
      checkQuadLoop strips ops ((s0, s1, t0, tm) :: (s0, s1, tm, t1) :: stk)
    else
      if checkQuadLeaf strips b op then checkQuadLoop strips ops stk else false


@[inline] def exactVertNum (p1 p2 : ExactPlane) : Int × Int × Int :=
  let det := p1.1 * p2.2.1 - p1.2.1 * p2.1
  let nx := p1.2.2 * p2.2.1 - p2.2.2 * p1.2.1
  let ny := p1.1 * p2.2.2 - p2.1 * p1.2.2
  (nx, ny, det)

def checkExactPolyVerts (planes : List ExactPlane) : List Vec2Iv × Bool :=
  match planes with
  | [] => ([], false)
  | p0 :: _ =>
    let lastP := planes.getLastD p0
    let rec go (prev : ExactPlane) (rest : List ExactPlane) (acc : List Vec2Iv) : List Vec2Iv × Bool :=
      match rest with
      | [] => (acc.reverse, true)
      | curr :: tl =>
        let v := exactVertNum prev curr
        let det := v.2.2
        if det ≤ 0 then ([], false)
        else
          let vx : Iv := (divFloorNat (v.1 * ONE) det.natAbs, divCeilNat (v.1 * ONE) det.natAbs)
          let vy : Iv := (divFloorNat (v.2.1 * ONE) det.natAbs, divCeilNat (v.2.1 * ONE) det.natAbs)
          go curr tl ((vx, vy) :: acc)
    go lastP planes []

def checkAngEntry (sPlanes : List ExactPlane) (sVerts : List Vec2Iv) (e : AngEntry) : Bool :=
  let degNum := e.1.1; let degDen := e.1.2
  let u := e.2.1; let hPos := e.2.2.1.1; let hNeg := e.2.2.1.2
  let kPos := e.2.2.2.1; let kNeg := e.2.2.2.2
  if degDen == 0 then false
  else
    let cs := ivCosSinDeg degNum degDen
    let okCS := cs.2 && decide (u.1.1 ≤ cs.1.1.1 && cs.1.1.2 ≤ u.1.2 &&
                                u.2.1 ≤ cs.1.2.1 && cs.1.2.2 ≤ u.2.2)
    let M := sPlanes.length
    let checkCone (uVec : Vec2Iv) (hBound : Int) (k : Nat) : Bool :=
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
      | _, _, _, _, _ => false
    okCS && checkCone u hPos kPos && checkCone (v2Neg u) hNeg kNeg

def extractSorted {α : Type} (table : List α) (idxs : List Nat) : List α × Bool :=
  let rec go (cur : Nat) (tab : List α) (ids : List Nat) (acc : List α) : List α × Bool :=
    match ids with
    | [] => (acc.reverse, true)
    | i :: irest =>
      if i < cur then ([], false)
      else
        match tab with
        | [] => ([], false)
        | x :: trest =>
          if cur == i then go (cur + 1) trest irest (x :: acc)
          else go (cur + 1) trest ids acc
  go 0 table idxs []

def expandSparseNat (len : Nat) (sparse : List (Nat × Nat)) : List Nat × Bool :=
  let rec go (cur rem : Nat) (sp : List (Nat × Nat)) (acc : List Nat) : List Nat × Bool :=
    match rem with
    | 0 => match sp with | [] => (acc.reverse, true) | _ => ([], false)
    | r + 1 =>
      match sp with
      | (idx, v) :: srest =>
        if idx < cur then ([], false)
        else if idx == cur then go (cur + 1) r srest (v :: acc)
        else go (cur + 1) r sp (0 :: acc)
      | [] => go (cur + 1) r [] (0 :: acc)
  go 0 len sparse []

def buildDenseC (M : Nat) (terms : List (Nat × Iv)) : List Iv × List Iv :=
  let rec evalAt (k : Nat) : List (Nat × Iv) → Iv
    | [] => ZERO_IV
    | (idx, cf) :: rest =>
      let tail := evalAt k rest
      if idx == k then ivAdd cf tail else tail
  let rec go (j : Nat) (accP accN : List Iv) : List Iv × List Iv :=
    match j with
    | 0 => (accP, accN)
    | k + 1 => go k (evalAt k terms :: accP) (evalAt (k + M) terms :: accN)
  go M [] []

def buildTriCoeffs (uHalf : List Vec2Iv) : (List Iv × List Iv × List Iv) × Bool :=
  match uHalf with
  | [] => (([], [], []), false)
  | [_] => (([], [], []), false)
  | u0 :: _ =>
    let uLast := uHalf.getLastD u0
    let rec go (uPrev : Vec2Iv) (rest : List Vec2Iv) (acm acp ac0 : List Iv) : (List Iv × List Iv × List Iv) × Bool :=
      match rest with
      | [] => ((acm.reverse, acp.reverse, ac0.reverse), true)
      | uCurr :: tl =>
        let uNext := match tl with | h :: _ => h | [] => v2Neg u0
        let vCm := v2Cross uCurr uNext
        let vCp := v2Cross uPrev uCurr
        let vC0 := v2Cross uPrev uNext
        if vCm.1 ≤ 0 || vCp.1 ≤ 0 || vC0.1 ≤ 0 then (([], [], []), false)
        else go uCurr tl (vCm :: acm) (vCp :: acp) (vC0 :: ac0)
    go (v2Neg uLast) uHalf [] [] []

def evalDualCyclic (M : Nat) (lo hi : List Int) (cm cp c0r : List Iv)
    (cTerms : List (Nat × Iv)) (c0Iv : Iv) (sparseY : List (Nat × Nat)) : Int × Bool :=
  let yExp := expandSparseNat (2 * M) sparseY
  if !yExp.2 then (0, false)
  else
    let yPos := yExp.1.take M
    let yNeg := yExp.1.drop M
    match yPos, yNeg, cp, cm with
    | yP0 :: _, yN0 :: _, cp0 :: _, cm0 :: _ =>
      let yPLast := yPos.getLastD yP0
      let yNLast := yNeg.getLastD yN0
      let yPrevP := yNLast :: yPos.dropLast
      let yNextP := yPos.tail ++ [yN0]
      let yPrevN := yPLast :: yNeg.dropLast
      let yNextN := yNeg.tail ++ [yP0]
      let cpPrev := cp.getLastD cp0 :: cp.dropLast
      let cmNext := cm.tail ++ [cm0]
      let cPair := buildDenseC M cTerms
      let rec loop (acc : Int) :
          List Int → List Int → List Iv → List Iv → List Iv →
          List Iv → List Iv → List Nat → List Nat → List Nat →
          List Nat → List Nat → List Nat → Int × Bool
        | [], [], [], [], [], [], [], [], [], [], [], [], [] => (acc, true)
        | loj :: rlo, hij :: rhi, c0j :: rc0, cpj :: rcp, cmj :: rcm,
          cPj :: rcP, cNj :: rcN, ypj :: ryp, ypm :: rypm, ypp :: rypp,
          ynj :: ryn, ynm :: rynm, ynp :: rynp =>
          let yIv (q : Nat) : Iv := if q == 0 then ZERO_IV else ivRat (Int.ofNat q) Y_SCALE
          let atyP := ivSub (ivSub (ivMulPos c0j (yIv ypj)) (ivMulPos cpj (yIv ypm))) (ivMulPos cmj (yIv ypp))
          let atyN := ivSub (ivSub (ivMulPos c0j (yIv ynj)) (ivMulPos cpj (yIv ynm))) (ivMulPos cmj (yIv ynp))
          let wP := ivSub cPj atyP
          let wN := ivSub cNj atyN
          let diff := ivSub wP wN
          let p1 := if loj ≥ 0 then diff.2 * loj else diff.1 * loj
          let p2 := if hij ≥ 0 then diff.2 * hij else diff.1 * hij
          let step := wN.2 + divCeil (if p1 ≥ p2 then p1 else p2)
          loop (acc + step) rlo rhi rc0 rcp rcm rcP rcN ryp rypm rypp ryn rynm rynp
        | _, _, _, _, _, _, _, _, _, _, _, _, _ => (0, false)
      loop c0Iv.2 lo hi c0r cpPrev cmNext cPair.1 cPair.2 yPos yPrevP yNextP yNeg yPrevN yNextN
    | _, _, _, _ => (0, false)

def buildBoxBounds (entries : List AngEntry) (ptSets : List (List Vec2Iv))
    (idxDp : Nat × Bool) (idxFp : Nat × Bool) : List Int × List Int :=
  let rec minMaxDots (u : Vec2Iv) (pts : List Vec2Iv) (curLo curHi : Int) : Int × Int :=
    match pts with
    | [] => (curLo, curHi)
    | p :: rest =>
      let d := v2Dot p u
      let nLo := if d.1 < curLo then d.1 else curLo
      let nHi := if d.2 > curHi then d.2 else curHi
      minMaxDots u rest nLo nHi
  let rec applySets (u : Vec2Iv) (sets : List (List Vec2Iv)) (lj hj : Int) : Int × Int :=
    match sets with
    | [] => (lj, hj)
    | [] :: rest => applySets u rest lj hj
    | (p0 :: ps) :: rest =>
      let d0 := v2Dot p0 u
      let mm := minMaxDots u ps d0.1 d0.2
      let nLj := if mm.1 > lj then mm.1 else lj
      let nHj := if ONE + mm.2 < hj then ONE + mm.2 else hj
      applySets u rest nLj nHj
  let rec go (j : Nat) (es : List AngEntry) (accLo accHi : List Int) : List Int × List Int :=
    match es with
    | [] => (accLo.reverse, accHi.reverse)
    | e :: rest =>
      let u := e.2.1
      let lj0 := ONE - e.2.2.1.2
      let hj0 := e.2.2.1.1
      let bh := applySets u ptSets lj0 hj0
      let mutLo :=
        let l1 := if j == idxDp.1 && idxDp.2 && HALF_IV.1 > bh.1 then HALF_IV.1 else bh.1
        if j == idxFp.1 && idxFp.2 && HALF_IV.1 > l1 then HALF_IV.1 else l1
      let mutHi :=
        let h1 := if j == idxDp.1 && !idxDp.2 && HALF_IV.2 < bh.2 then HALF_IV.2 else bh.2
        if j == idxFp.1 && !idxFp.2 && HALF_IV.2 < h1 then HALF_IV.2 else h1
      go (j + 1) rest (mutLo :: accLo) (mutHi :: accHi)
  go 0 entries [] []


@[inline] def checkExactArcPlane (p : ExactPlane) (ctr : Vec2Iv) : Bool :=
  let nx := p.1; let ny := p.2.1; let d := p.2.2
  let normHi := (ivSqrt (0, divCeil (nx * nx + ny * ny))).2
  let dotHi := (v2Dot ((nx, nx), (ny, ny)) ctr).2
  decide (dotHi + normHi ≤ d)

@[inline] def checkExactHalfPlane (p : ExactPlane) (nIv : Vec2Iv) (dIv : Iv) : Bool :=
  let nx := p.1; let ny := p.2.1; let d := p.2.2
  let ex1 := nx - nIv.1.1; let ex2 := nIv.1.2 - nx
  let ex := if ex1 ≥ ex2 then ex1 else ex2
  let ey1 := ny - nIv.2.1; let ey2 := nIv.2.2 - ny
  let ey := if ey1 ≥ ey2 then ey1 else ey2
  let pad := (ex * 5 + ey * 6) / 10 + 2
  decide (ex ≥ 0 && ey ≥ 0 && dIv.2 + pad ≤ d)

def checkKPolyArea (i0 i1 i2 : Nat) (planes : List ExactPlane) : Bool :=
  match planes with
  | [] => false
  | p0 :: _ =>
    let lastP := planes.getLastD p0
    let rec buildVerts (prev : ExactPlane) (rest : List ExactPlane) (acc : List (Int × Int × Int)) :
        List (Int × Int × Int) × Bool :=
      match rest with
      | [] => (acc.reverse, true)
      | curr :: tl =>
        if curr.2.2 ≤ 0 then ([], false)
        else
          let v := exactVertNum prev curr
          if v.2.2 ≤ 0 then ([], false)
          else buildVerts curr tl (v :: acc)
    let vr := buildVerts lastP planes []
    if !vr.2 then false
    else
      let okSpan :=
        match vr.1[i0]?, vr.1[i1]?, vr.1[i2]? with
        | some a, some b, some c =>
          decide (a.1 * b.2.1 - a.2.1 * b.1 > 0 &&
                  b.1 * c.2.1 - b.2.1 * c.1 > 0 &&
                  c.1 * a.2.1 - c.2.1 * a.1 > 0)
        | _, _, _ => false
      if !okSpan then false
      else
        match vr.1 with
        | [] => false
        | v0 :: _ =>
          let rec sumEdges (rest : List (Int × Int × Int)) (acc : Int) : Int × Bool :=
            match rest with
            | [] => (acc, true)
            | [vLast] =>
              let ncr := vLast.1 * v0.2.1 - vLast.2.1 * v0.1
              if ncr ≤ 0 then (0, false)
              else
                let den := (vLast.2.2 * v0.2.2).natAbs
                (acc + divCeilNat (ncr * ONE) den, true)
            | v1 :: v2 :: tl =>
              let ncr := v1.1 * v2.2.1 - v1.2.1 * v2.1
              if ncr ≤ 0 then (0, false)
              else
                let den := (v1.2.2 * v2.2.2).natAbs
                sumEdges (v2 :: tl) (acc + divCeilNat (ncr * ONE) den)
          let sr := sumEdges vr.1 0
          sr.2 && decide (sr.1 * 250000000 < 211023203 * 2 * ONE)


@[inline] def ratDegEqMod360 (aNum : Int) (aDen : Nat) (bNum : Int) (bDen : Nat) : Bool :=
  if aDen == 0 || bDen == 0 then false
  else
    let diff := aNum * Int.ofNat bDen - bNum * Int.ofNat aDen
    let unit := 360 * Int.ofNat (aDen * bDen)
    decide (diff % unit == 0)

@[inline] def ratDegMatchHalf (aNum : Int) (aDen : Nat) (bNum : Int) (bDen : Nat) : Bool × Bool :=
  if ratDegEqMod360 aNum aDen bNum bDen then (true, false)
  else if ratDegEqMod360 aNum aDen (bNum + 180 * Int.ofNat bDen) bDen then (true, true)
  else (false, false)

@[inline] def modeGammaDeg (mode : Nat) (bNum : Int) (bDen : Nat) : Int × Nat :=
  let bd := Int.ofNat bDen
  if mode == 0 then (bNum - 180 * bd, bDen)
  else if mode == 1 then (300 * bd - bNum, bDen)
  else if mode == 2 then (bNum - 240 * bd, bDen)
  else (60 * bd - bNum, bDen)

def checkLocalAngleCol (entries : List AngEntry) (M : Nat) (col : Nat) (degNum : Int) (degDen : Nat) : Bool :=
  let j := if col < M then col else col - M
  let wantFlip := decide (col ≥ M)
  match entries[j]? with
  | none => false
  | some e =>
    let mr := ratDegMatchHalf degNum degDen e.1.1 e.1.2
    mr.1 && decide (mr.2 == wantFlip)

abbrev BetaCert := Nat × Nat × (Nat × Nat × Nat) × List (Nat × Nat)

def evalBetaPadded (angTable : List AngEntry) (entries : List AngEntry) (M : Nat)
    (lo hi : List Int) (cm cp c0r : List Iv)
    (mode : Nat) (midNum : Int) (midDen : Nat) (halfRad : Iv)
    (betaNum : Int) (betaDen : Nat) (bc : BetaCert) : Int × Bool :=
  let form := bc.1
  let gIdx := bc.2.1
  let col0 := bc.2.2.1.1; let col1 := bc.2.2.1.2.1; let col2 := bc.2.2.1.2.2
  let sy := bc.2.2.2
  let gd := modeGammaDeg mode betaNum betaDen
  match angTable[gIdx]? with
  | none => (0, false)
  | some ge =>
    if !ratDegEqMod360 gd.1 gd.2 ge.1.1 ge.1.2 then (0, false)
    else
      let cg := ge.2.1.1; let sg := ge.2.1.2
      let gmNum := gd.1 * Int.ofNat midDen - midNum * Int.ofNat gd.2
      let gmDen := gd.2 * midDen
      let ok0 := checkLocalAngleCol entries M col0 gmNum gmDen
      if form == 1 then
        let c1 := ivNeg (ivSub cg (ivMulPos sg INV_S3_IV))
        let c2 := ivNeg (ivScaleInt (ivMulPos sg INV_S3_IV) 2)
        let ok1 := checkLocalAngleCol entries M col1 (-midNum) midDen
        let ok2 := checkLocalAngleCol entries M col2 (60 * Int.ofNat midDen - midNum) midDen
        if !ok0 || !ok1 || !ok2 then (0, false)
        else
          let c0t := ivNeg (ivDivNat (ivAdd c1 c2) 2)
          let dr := evalDualCyclic M lo hi cm cp c0r [(col0, ONE_IV), (col1, c1), (col2, c2)] c0t sy
          let lip := ivMulPos (ONE + ivAbsHi c1 + ivAbsHi c2, ONE + ivAbsHi c1 + ivAbsHi c2) INV_S3_IV
          (dr.1 + (ivMulPos lip halfRad).2, dr.2)
      else if form == 2 then
        let c1 := ivNeg (ivAdd cg (ivMulPos sg INV_S3_IV))
        let c2 := ivNeg (ivAdd (ivNeg cg) (ivMulPos sg INV_S3_IV))
        let ok1 := checkLocalAngleCol entries M col1 (60 * Int.ofNat midDen - midNum) midDen
        let ok2 := checkLocalAngleCol entries M col2 (120 * Int.ofNat midDen - midNum) midDen
        if !ok0 || !ok1 || !ok2 then (0, false)
        else
          let c0t := ivNeg (ivDivNat (ivAdd c1 c2) 2)
          let dr := evalDualCyclic M lo hi cm cp c0r [(col0, ONE_IV), (col1, c1), (col2, c2)] c0t sy
          let lip := ivMulPos (ONE + ivAbsHi c1 + ivAbsHi c2, ONE + ivAbsHi c1 + ivAbsHi c2) INV_S3_IV
          (dr.1 + (ivMulPos lip halfRad).2, dr.2)
      else (0, false)

abbrev SubCert := (Int × Nat) × (Int × Nat) × List Nat × (Nat × Nat) ×
                  BetaCert × BetaCert × BetaCert × List (Nat × BetaCert)

def checkSortedHalfDeg (es : List AngEntry) : Bool :=
  let rec go (prevNum : Int) (prevDen : Nat) (first : Bool) : List AngEntry → Bool
    | [] => !first
    | e :: rest =>
      let n := e.1.1; let d := e.1.2
      if d == 0 || n < 0 || n ≥ 180 * Int.ofNat d then false
      else if !first && n * Int.ofNat prevDen ≤ prevNum * Int.ofNat d then false
      else go n d false rest
  go 0 1 true es

def checkStage4Sub (angTable : List AngEntry) (gammaChords : List GammaChord)
    (ptSets : List (List Vec2Iv)) (mode : Nat) (sc : SubCert) : Bool :=
  let aN := sc.1.1; let aD := sc.1.2
  let bN := sc.2.1.1; let bD := sc.2.1.2
  let angIdxs := sc.2.2.1
  let colDp := sc.2.2.2.1.1; let colFp := sc.2.2.2.1.2
  let cC := sc.2.2.2.2.1; let cE := sc.2.2.2.2.2.1; let cEp := sc.2.2.2.2.2.2.1
  let seps := sc.2.2.2.2.2.2.2
  if aD == 0 || bD == 0 || aN * Int.ofNat bD ≥ bN * Int.ofNat aD then false
  else
    let ext := extractSorted angTable angIdxs
    if !ext.2 then false
    else
      let entries := ext.1
      let M := entries.length
      if !checkSortedHalfDeg entries then false
      else if !checkLocalAngleCol entries M colDp (-457747) 5000 then false
      else if !checkLocalAngleCol entries M colFp 742253 5000 then false
      else
        let idxDp := (if colDp < M then colDp else colDp - M, decide (colDp ≥ M))
        let idxFp := (if colFp < M then colFp else colFp - M, decide (colFp ≥ M))
        let lh := buildBoxBounds entries ptSets idxDp idxFp
        let tri := buildTriCoeffs (entries.map fun e => e.2.1)
        if !tri.2 then false
        else
          let midN := aN * Int.ofNat bD + bN * Int.ofNat aD
          let midD := 2 * aD * bD
          let diffN := bN * Int.ofNat aD - aN * Int.ofNat bD
          let diffD := aD * bD
          let halfRad := ivDivNat (ivScaleInt PI_IV diffN) (360 * diffD)
          let rC := evalBetaPadded angTable entries M lh.1 lh.2 tri.1.1 tri.1.2.1 tri.1.2.2 mode midN midD halfRad (-142253) 5000 cC
          let rE := evalBetaPadded angTable entries M lh.1 lh.2 tri.1.1 tri.1.2.1 tri.1.2.2 mode midN midD halfRad (-742253) 5000 cE
          let rEp := evalBetaPadded angTable entries M lh.1 lh.2 tri.1.1 tri.1.2.1 tri.1.2.2 mode midN midD halfRad (-757747) 5000 cEp
          if !rC.2 || !rE.2 || !rEp.2 then false
          else if rC.1 ≥ HALF_IV.1 || rE.1 ≥ HALF_IV.1 || rEp.1 ≥ HALF_IV.1 then false
          else
            let rec buildSeps : List (Nat × BetaCert) → List (Vec2Iv × Int) × Bool
              | [] => ([], true)
              | (aIdx, bc) :: rest =>
                match angTable[aIdx]? with
                | none => ([], false)
                | some ae =>
                  if ae.2.1.2.1 ≤ 0 then ([], false)
                  else
                    let rb := evalBetaPadded angTable entries M lh.1 lh.2 tri.1.1 tri.1.2.1 tri.1.2.2 mode midN midD halfRad ae.1.1 ae.1.2 bc
                    if !rb.2 then ([], false)
                    else
                      let tl := buildSeps rest
                      ((ae.2.1, rb.1) :: tl.1, tl.2)
            let sp := buildSeps seps
            if !sp.2 || sp.1.isEmpty then false
            else
              gammaChords.all fun ch =>
                let qa := ch.1; let qb := ch.2.1; let vsl := ch.2.2
                sp.1.any fun pl =>
                  let u := pl.1; let ub := pl.2
                  let da := (v2Dot u qa).1; let db := (v2Dot u qb).1
                  let mn := if da ≤ db then da else db
                  let pad := divCeil (u.2.2 * vsl)
                  decide (mn - pad - ub > 0)

def stripCorners (st : StripBox) : List Vec2Iv :=
  let uLo : Iv := (st.2.2.1.1, st.2.2.1.1); let uHi : Iv := (st.2.2.1.2, st.2.2.1.2)
  let vLo : Iv := (st.2.2.2.1, st.2.2.2.1); let vHi : Iv := (st.2.2.2.2, st.2.2.2.2)
  [v2Add (v2Scale uLo UALONG_IV) (v2Scale vLo NSTAR_IV),
   v2Add (v2Scale uLo UALONG_IV) (v2Scale vHi NSTAR_IV),
   v2Add (v2Scale uHi UALONG_IV) (v2Scale vLo NSTAR_IV),
   v2Add (v2Scale uHi UALONG_IV) (v2Scale vHi NSTAR_IV)]

abbrev RatPair := Int × Nat
abbrev PairCert := Nat × Nat × Nat × Bool ×
  (RatPair × RatPair × RatPair × RatPair × RatPair × RatPair) ×
  (RatPair × RatPair) ×
  List Nat × (Nat × Nat) ×
  ((Nat × Nat × Nat) × List (Nat × Nat)) ×
  ((Nat × Nat × Nat) × List (Nat × Nat)) ×
  List SubCert

def checkRatEq (a b : RatPair) : Bool :=
  a.2 != 0 && b.2 != 0 && decide (a.1 * Int.ofNat b.2 == b.1 * Int.ofNat a.2)

def checkSubsTile (phiL phiR : RatPair) (subs : List SubCert) : Bool :=
  match subs with
  | [] => false
  | s0 :: _ =>
    if !checkRatEq s0.1 phiL then false
    else
      let rec go (prevB : RatPair) : List SubCert → Bool
        | [] => checkRatEq prevB phiR
        | sc :: rest => checkRatEq prevB sc.1 && go sc.2.1 rest
      go s0.2.1 subs.tail

def checkStage4Pair (angTable : List AngEntry) (gammaChords : List GammaChord)
    (strips : List StripBox) (pc : PairCert) : Bool :=
  let k1Idx := pc.1; let k2Idx := pc.2.1; let mode := pc.2.2.1; let signNeg := pc.2.2.2.1
  let segs := pc.2.2.2.2.1
  let sa := segs.1; let sb := segs.2.1; let ta := segs.2.2.1; let tb := segs.2.2.2.1
  let ka := segs.2.2.2.2.1; let kb := segs.2.2.2.2.2
  let phiL := pc.2.2.2.2.2.1.1; let phiR := pc.2.2.2.2.2.1.2
  let ivtIdxs := pc.2.2.2.2.2.2.1
  let ivtDp := pc.2.2.2.2.2.2.2.1.1; let ivtFp := pc.2.2.2.2.2.2.2.1.2
  let ivtL := pc.2.2.2.2.2.2.2.2.1; let ivtR := pc.2.2.2.2.2.2.2.2.2.1
  let subs := pc.2.2.2.2.2.2.2.2.2.2
  match strips[k1Idx]?, strips[k2Idx]? with
  | some st1, some st2 =>
    if sa.2 == 0 || sb.2 == 0 || ta.2 == 0 || tb.2 == 0 || ka.2 == 0 || kb.2 == 0 then false
    else if phiL.2 == 0 || phiR.2 == 0 || phiL.1 * Int.ofNat phiR.2 ≥ phiR.1 * Int.ofNat phiL.2 then false
    else
      let saIv := ivRat sa.1 sa.2; let sbIv := ivRat sb.1 sb.2
      let taIv := ivRat ta.1 ta.2; let tbIv := ivRat tb.1 tb.2
      let kaIv := ivRat ka.1 ka.2; let kbIv := ivRat kb.1 kb.2
      let okSegs :=
        decide ((saIv.2 ≤ -st2.1.2 || saIv.2 ≤ -thIv.2) && (sbIv.1 ≥ st1.1.2 || sbIv.1 ≥ thIv.2) &&
                (taIv.2 ≤ st1.2.1.1 || taIv.2 ≤ -tauIv.2) && (tbIv.1 ≥ -st2.2.1.1 || tbIv.1 ≥ tauIv.2) &&
                (kaIv.2 ≤ -st1.1.2 || kaIv.2 ≤ -thIv.2) && (kbIv.1 ≥ st2.1.2 || kbIv.1 ≥ thIv.2))
      let lSa := L_iv saIv; let lSb := L_iv sbIv; let lKa := L_iv kaIv; let lKb := L_iv kbIv
      if !okSegs || !lSa.2 || !lSb.2 || !lKa.2 || !lKb.2 then false
      else
        let p1Pts := stripCorners st1
        let q2Pts := (stripCorners st2).map v2Refl60
        let ptSets : List (List Vec2Iv) :=
          [p1Pts, q2Pts, [lSa.1, lSb.1], [N_iv taIv, N_iv tbIv], [v2Refl60 lKa.1, v2Refl60 lKb.1]]
        let ext := extractSorted angTable ivtIdxs
        if !ext.2 then false
        else
          let entries := ext.1; let M := entries.length
          if !checkSortedHalfDeg entries then false
          else if !checkLocalAngleCol entries M ivtDp (-457747) 5000 then false
          else if !checkLocalAngleCol entries M ivtFp 742253 5000 then false
          else
            let idxDp := (if ivtDp < M then ivtDp else ivtDp - M, decide (ivtDp ≥ M))
            let idxFp := (if ivtFp < M then ivtFp else ivtFp - M, decide (ivtFp ≥ M))
            let lh := buildBoxBounds entries ptSets idxDp idxFp
            let tri := buildTriCoeffs (entries.map fun e => e.2.1)
            if !tri.2 then false
            else
              let checkIvtEnd (ph : RatPair) (wantNeg : Bool) (cSpec : (Nat × Nat × Nat) × List (Nat × Nat)) : Bool :=
                let c0 := cSpec.1.1; let c1 := cSpec.1.2.1; let c2 := cSpec.1.2.2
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
                  dr.2 && decide (dr.1 < 0)
              let okIvtL := checkIvtEnd phiL signNeg ivtL
              let okIvtR := checkIvtEnd phiR (!signNeg) ivtR
              okIvtL && okIvtR && checkSubsTile phiL phiR subs &&
              subs.all (checkStage4Sub angTable gammaChords ptSets mode)
  | _, _ => false

def checkSPolyTaggedPlane (tag : Nat) (p : ExactPlane) : Bool :=
  let nPt : Vec2Iv := ((p.1, p.1), (p.2.1, p.2.1))
  if tag == 0 then checkExactHalfPlane p nBCIv HALF_IV
  else if tag == 1 then checkExactHalfPlane p nABIv HALF_IV
  else if tag == 2 then checkExactHalfPlane p nFAIv HALF_IV
  else if tag == 3 then checkExactHalfPlane p nEFIv HALF_IV
  else if tag == 4 then checkExactHalfPlane p nEIv HALF_IV
  else if tag == 5 then checkExactHalfPlane p nDEIv HALF_IV
  else if tag == 6 then checkExactHalfPlane p nCDIv HALF_IV
  else if tag == 7 then checkExactHalfPlane p nCIv HALF_IV
  else if tag == 10 then
    checkExactArcPlane p F3Iv &&
    decide ((v2Dot nPt (v2Sub F2Iv F3Iv)).2 ≤ 0 && (v2Dot nPt (v2Sub F1Iv F3Iv)).2 ≤ 0)
  else if tag == 11 then
    checkExactArcPlane p B3Iv &&
    decide ((v2Dot nPt (v2Sub B2Iv B3Iv)).2 ≤ 0 && (v2Dot nPt (v2Sub B1Iv B3Iv)).2 ≤ 0)
  else if tag == 12 then
    checkExactArcPlane p C3Iv && decide (p.2.1 ≤ 0)
  else if tag == 13 then
    checkExactArcPlane p E3Iv && decide ((v2Dot nPt (v2Sub D1Iv E3Iv)).2 ≤ 0)
  else if tag == 14 then
    checkExactArcPlane p GIv && decide ((v2Dot nPt (v2Sub D1Iv GIv)).2 ≤ 0)
  else false

abbrev GammaLPanelSpec := (Int × Nat) × (Int × Nat) × (Int × Int) × (Int × Int) ×
                          (Int × Int) × (Int × Int) × (Int × Int) × (Int × Int)

def evalGammaLPanel (ps : GammaLPanelSpec) : (Iv × Vec2Iv × Vec2Iv) × Bool :=
  let lfA := ps.1; let lfB := ps.2.1
  let sA := ps.2.2.1; let tA := ps.2.2.2.1
  let sB := ps.2.2.2.2.1; let tB := ps.2.2.2.2.2.1
  let sBox := ps.2.2.2.2.2.2.1; let tBox := ps.2.2.2.2.2.2.2
  if lfA.2 == 0 || lfB.2 == 0 then ((ZERO_IV, (ZERO_IV, ZERO_IV), (ZERO_IV, ZERO_IV)), false)
  else
    let pa := v2Add X00Iv (v2Scale (ivRat lfA.1 lfA.2) vXTIv)
    let pb := v2Add X00Iv (v2Scale (ivRat lfB.1 lfB.2) vXTIv)
    let lSaLo := L_iv (sA.1, sA.1); let lSaHi := L_iv (sA.2, sA.2)
    let lSbLo := L_iv (sB.1, sB.1); let lSbHi := L_iv (sB.2, sB.2)
    let lBoxLo := L_iv (sBox.1, sBox.1); let lBoxHi := L_iv (sBox.2, sBox.2)
    let qa := X_iv (ivNeg sA) (ivNeg tA); let qb := X_iv (ivNeg sB) (ivNeg tB)
    if !lSaLo.2 || !lSaHi.2 || !lSbLo.2 || !lSbHi.2 || !lBoxLo.2 || !lBoxHi.2 || !qa.2 || !qb.2 then
      ((ZERO_IV, (ZERO_IV, ZERO_IV), (ZERO_IV, ZERO_IV)), false)
    else
      let okNodes :=
        decide ((v2Dist2 pa lSaLo.1).2 < ONE && (v2Dist2 pa lSaHi.1).1 > ONE &&
                (v2Dist2 pa (N_iv (tA.1, tA.1))).1 > ONE && (v2Dist2 pa (N_iv (tA.2, tA.2))).2 < ONE &&
                (v2Dist2 pb lSbLo.1).2 < ONE && (v2Dist2 pb lSbHi.1).1 > ONE &&
                (v2Dist2 pb (N_iv (tB.1, tB.1))).1 > ONE && (v2Dist2 pb (N_iv (tB.2, tB.2))).2 < ONE)
      let okBox :=
        segDist2MaxLtOne pa pb lBoxLo.1 && segDist2MinGtOne pa pb lBoxHi.1 &&
        segDist2MinGtOne pa pb (N_iv (tBox.1, tBox.1)) && segDist2MaxLtOne pa pb (N_iv (tBox.2, tBox.2))
      if !okNodes || !okBox then ((ZERO_IV, (ZERO_IV, ZERO_IV), (ZERO_IV, ZERO_IV)), false)
      else
        let pPosBox := v2Hull pa pb
        let lPos := L_iv sBox
        let csP := ivCosSin (ivSub (ivNeg (ivDivNat PI_IV 6)) sBox)
        let jm0 := X_jac_mvf_iv (ivNeg sBox) (ivNeg tBox)
        let lNeg := L_iv (ivNeg sBox)
        let csM := ivCosSin (ivAdd (ivNeg (ivDivNat PI_IV 6)) sBox)
        if !lPos.2 || !csP.2 || !jm0.2 || !lNeg.2 || !csM.2 then
          ((ZERO_IV, (ZERO_IV, ZERO_IV), (ZERO_IV, ZERO_IV)), false)
        else
          let rLp := v2Sub pPosBox lPos.1; let rNp := v2Sub pPosBox (N_iv tBox)
          let dLp : Vec2Iv := (csP.1.2, ivMul csP.1.2 INV_S3_IV)
          let denS := v2Dot rLp dLp; let denT := v2Dot rNp uMEIv
          if (denS.1 ≤ 0 && denS.2 ≥ 0) || (denT.1 ≤ 0 && denT.2 ≥ 0) then
            ((ZERO_IV, (ZERO_IV, ZERO_IV), (ZERO_IV, ZERO_IV)), false)
          else
            let dsd := ivDiv (v2Dot rLp vXTIv) denS
            let dtd := ivDiv (v2Dot rNp vXTIv) denT
            let dXsm0 := jm0.1.2.1; let dXtm0 := jm0.1.2.2
            let dqx0 := ivNeg (ivAdd (ivMul dXsm0.1 dsd) (ivMul dXtm0.1 dtd))
            let dqy0 := ivNeg (ivAdd (ivMul dXsm0.2 dsd) (ivMul dXtm0.2 dtd))
            if dqx0.2 ≥ 0 || dqy0.2 ≥ 0 then
              ((ZERO_IV, (ZERO_IV, ZERO_IV), (ZERO_IV, ZERO_IV)), false)
            else
              let pNegBox := v2Hull qa.1 qb.1
              let rLm := v2Sub pNegBox lNeg.1; let rNm := v2Sub pNegBox (N_iv (ivNeg tBox))
              let dLm : Vec2Iv := (csM.1.2, ivMul csM.1.2 INV_S3_IV)
              let Am := ivMul (v2Dot rLm dLm) dsd
              let Bm := ivMul (v2Dot rNm uMEIv) dtd
              if Bm.1 ≤ 0 && Bm.2 ≥ 0 then
                ((ZERO_IV, (ZERO_IV, ZERO_IV), (ZERO_IV, ZERO_IV)), false)
              else
                let rRat := ivDiv Am Bm
                let slNum := ivSub (ivMul rRat rNm.1) rLm.1
                let slDen := ivSub rLm.2 (ivMul rRat rNm.2)
                if slDen.1 ≤ 0 && slDen.2 ≥ 0 then
                  ((ZERO_IV, (ZERO_IV, ZERO_IV), (ZERO_IV, ZERO_IV)), false)
                else
                  ((ivDiv slNum slDen, qa.1, qb.1), true)

def checkGammaLUpperPlane (panels : List (Iv × Vec2Iv × Vec2Iv)) (p : ExactPlane) : Bool :=
  let nx := p.1; let ny := p.2.1; let d := p.2.2
  if ny ≤ 0 then false
  else
    let mIv := ivDiv (-nx, -nx) (ny, ny)
    let uPt : Vec2Iv := ((nx, nx), (ny, ny))
    let okCone :=
      decide ((v2Cross uPt nFAIv).1 ≥ 0 &&
              (v2Cross (v2Sub XrtIv E3Iv) uPt).1 ≥ 0 &&
              (v2Cross uPt (v2Sub PhiTahIv GIv)).1 ≥ 0 &&
              (v2Cross (v2Sub TahIv LthIv) uPt).1 ≥ 0)
    let okPanels := panels.all fun pan =>
      let sl := pan.1; let qa := pan.2.1; let qb := pan.2.2
      let da := (v2Dot uPt qa).2; let db := (v2Dot uPt qb).2
      if sl.2 ≤ mIv.1 then decide (db ≤ d)
      else if sl.1 ≥ mIv.2 then decide (da ≤ d)
      else
        let dx := qa.1.2 - qb.1.1
        let dmA := if mIv.2 > sl.1 then mIv.2 - sl.1 else 0
        let dmB := if sl.2 > mIv.1 then sl.2 - mIv.1 else 0
        let A := divCeil (divCeil (ny * dmA) * dx)
        let Bv := divCeil (divCeil (ny * dmB) * dx)
        let val := if A + Bv == 0 then (if da ≥ db then da else db)
                   else divCeilNat (Bv * da + A * db + A * Bv) (A + Bv).natAbs
        decide (val ≤ d)
    let okEnds :=
      decide ((v2Dot uPt PIv).2 ≤ d && (v2Dot uPt QLIv).2 ≤ d &&
              (v2Dot uPt QRIv).2 ≤ d && (v2Dot uPt TahIv).2 ≤ d && (v2Dot uPt XrtIv).2 ≤ d)
    okCone && okPanels && okEnds

def checkKPolyTaggedPlane (glPanels : List (Iv × Vec2Iv × Vec2Iv)) (tag : Nat) (p : ExactPlane) : Bool :=
  if tag ≤ 14 then checkSPolyTaggedPlane tag p
  else if tag == 20 then decide (p == nEHExact)
  else if tag == 21 then
    let nx := p.1; let ny := p.2.1
    if ny ≤ 0 then false
    else
      let uPt : Vec2Iv := ((nx, nx), (ny, ny))
      let mIv := ivDiv (-nx, -nx) (ny, ny)
      checkExactArcPlane p LthIv &&
      decide ((v2Cross uPt nFAIv).1 ≥ 0 &&
              (v2Cross (v2Sub XrtIv E3Iv) uPt).1 ≥ 0 &&
              (v2Cross uPt (v2Sub PhiTahIv GIv)).1 ≥ 0 &&
              (v2Cross uPt nBaseIv).1 ≥ 0 &&
              (v2Cross uPt NSTAR_IV).1 ≥ 0) &&
      glPanels.all fun pan => decide (pan.1.1 ≥ mIv.2)
  else if tag == 22 then checkExactHalfPlane p nBaseIv cBaseIv
  else if tag == 23 then checkExactHalfPlane p NSTAR_IV CSTAR_IV
  else if tag == 24 then checkGammaLUpperPlane glPanels p
  else false

def checkFeasiblePairs63 (strips : List StripBox) (coveredPairs : List (Nat × Nat)) : Bool :=
  checkAllRange 11 fun i1 =>
    match strips[i1]? with
    | none => false
    | some st1 =>
      checkAllRange 22 fun i2 =>
        if !(i2 ≤ i1 || i2 ≥ 11) then true
        else
          match strips[i2]? with
          | none => false
          | some st2 =>
            if st1.1.2 + st2.1.2 < 0 || st1.2.1.1 + st2.2.1.1 > 0 then true
            else coveredPairs.any fun pr => pr.1 == i1 && pr.2 == i2

def checkGammaLPanelsTiling (panels : List GammaLPanelSpec) : Bool :=
  match panels with
  | [] => false
  | p0 :: rest =>
    let r0 := ivRat p0.1.1 p0.1.2
    let rec go (prevB : RatPair) : List GammaLPanelSpec → Bool
      | [] => checkRatEq prevB (1, 1)
      | pn :: tl => checkRatEq prevB pn.1 && go pn.2.1 tl
    p0.1.2 != 0 && decide (r0.2 ≤ lamQLIv.1) && go p0.2.1 rest

def checkGammaStarChords (chords : List GammaChord) (panels20 : List GammaLPanelSpec)
    (p1Degs p4Degs : List Int) : Bool :=
  let okP1 : Bool :=
    match p1Degs with
    | [d1, d2, d3, d4, d5, d6, d7] =>
      let pts : List (Vec2Iv × Bool) :=
        [(PIv, true),
         let c := ivCosSinDeg d1 1000000; (v2Add GIv c.1, c.2),
         let c := ivCosSinDeg d2 1000000; (v2Add GIv c.1, c.2),
         let c := ivCosSinDeg d3 1000000; (v2Add GIv c.1, c.2),
         let c := ivCosSinDeg d4 1000000; (v2Add GIv c.1, c.2),
         let c := ivCosSinDeg d5 1000000; (v2Add GIv c.1, c.2),
         let c := ivCosSinDeg d6 1000000; (v2Add GIv c.1, c.2),
         let c := ivCosSinDeg d7 1000000; (v2Add GIv c.1, c.2),
         (PhiTahIv, true)]
      let okPts := pts.all fun pb => pb.2 && decide (pb.1.2.1 > GIv.2.2)
      let rec chkP1 (i : Nat) (l : List (Vec2Iv × Bool)) : Bool :=
        match l with
        | (pa, _) :: (pb, okb) :: tl =>
          match chords[i]? with
          | some ch =>
            decide (ch.1 == pa && ch.2.1 == pb && ch.2.2 == 0 && pa.1.2 < pb.1.1) &&
            chkP1 (i + 1) ((pb, okb) :: tl)
          | none => false
        | _ => true
      okPts && chkP1 0 pts
    | _ => false
  let okP2 : Bool :=
    checkGammaLPanelsTiling panels20 &&
    let rec chkP2 (i : Nat) : List GammaLPanelSpec → Bool
      | [] => decide (i == 28)
      | ps :: tl =>
        let ev := evalGammaLPanel ps
        match chords[i]? with
        | some ch =>
          let sl := ev.1.1; let qa := ev.1.2.1; let qb := ev.1.2.2
          let dm := sl.2 - sl.1; let dx := qa.1.2 - qb.1.1
          let vsl := divCeil (dm * dx) / 4 + 2
          ev.2 && decide (ch.1 == qb && ch.2.1 == qa && ch.2.2 ≥ vsl) && chkP2 (i + 1) tl
        | none => false
    chkP2 8 panels20
  let okP3 : Bool :=
    match chords[28]?, chords[29]? with
    | some c28, some c29 =>
      decide (c28 == (QLIv, QRIv, 0) && c29 == (QRIv, TahIv, 0))
    | _, _ => false
  let okP4 : Bool :=
    match p4Degs with
    | [d1, d2, d3, d4, d5, d6, d7] =>
      let pts : List (Vec2Iv × Bool) :=
        [(TahIv, true),
         let c := ivCosSinDeg d1 1000000; (v2Add LthIv c.1, c.2),
         let c := ivCosSinDeg d2 1000000; (v2Add LthIv c.1, c.2),
         let c := ivCosSinDeg d3 1000000; (v2Add LthIv c.1, c.2),
         let c := ivCosSinDeg d4 1000000; (v2Add LthIv c.1, c.2),
         let c := ivCosSinDeg d5 1000000; (v2Add LthIv c.1, c.2),
         let c := ivCosSinDeg d6 1000000; (v2Add LthIv c.1, c.2),
         let c := ivCosSinDeg d7 1000000; (v2Add LthIv c.1, c.2),
         (XrtIv, true)]
      let okPts := pts.all fun pb => pb.2 && decide (pb.1.2.1 > LthIv.2.2)
      let rec chkP4 (i : Nat) (l : List (Vec2Iv × Bool)) : Bool :=
        match l with
        | (pa, _) :: (pb, okb) :: tl =>
          match chords[i]? with
          | some ch =>
            decide (ch.1 == pa && ch.2.1 == pb && ch.2.2 == 0 && pa.1.2 < pb.1.1) &&
            chkP4 (i + 1) ((pb, okb) :: tl)
          | none => false
        | _ => true
      okPts && chkP4 30 pts
    | _ => false
  decide (chords.length == 38) && okP1 && okP2 && okP3 && okP4

end C13b
