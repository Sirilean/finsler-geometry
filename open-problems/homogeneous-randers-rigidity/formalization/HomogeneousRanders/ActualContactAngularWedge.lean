import HomogeneousRanders.ActualContactGlobalDisintegration

/-! In the actual radial coordinate system the derivative of the
radial coordinate vector is the original Euler vector. The
pulled-back original contact exterior form is therefore exactly
the contraction of the transformed top form divided by dimension.
This identifies the local angular density with the original
contact wedge (up to its fixed factorial and orientation). -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff BigOperators

def contactRadiusEval {m : ℕ} : Module.Dual ℝ (PhaseCovector (m+1)) where
  toFun p := p (phaseBasis (Sum.inr 0))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem contactRadialChartDerivativeRadialAxis {ι : Type*} [Fintype ι] {m : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι (m+1)) (s : ℝ) (hs : s*s=1)
    (q : Vec (Fin (m+1))) (u : Vec (Fin m)) (hq : q∈C.U) :
    fderiv ℝ (contactRadialCoordinateMap F C s) (q,Fin.cons 1 u)
      (phaseBasis (Sum.inr 0))=(0,contactAngularUnit F C s q u) := by
  let z : ChartPhase (m+1) := (q,Fin.cons 1 u)
  let e : ChartPhase (m+1) := phaseBasis (Sum.inr 0)
  let a := contactAngularUnit F C s q u
  let B := contactRadialCoordinateMap F C s
  let c := fun t : ℝ => z+t • e
  have hc : HasDerivAt c e 0 := by
    simpa [c] using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add z
  have hz : c 0=z := by simp [c]
  have hB := (contactRadialCoordinateMapSmooth F C s hs z hq).differentiableAt (by simp)
  have hBD : HasFDerivAt B (fderiv ℝ B z) (c 0) := hz.symm ▸ hB.hasFDerivAt
  have he : B ∘ c=(fun t : ℝ=>(q,(1+t) • a)) := by
    funext t
    have h : c t=(q,Fin.cons (1+t) u) := by
      apply Prod.ext
      · simp [c,z,e,phaseBasis]
      · funext i
        refine Fin.cases ?_ (fun j=>?_) i
        · simp [c,z,e,phaseBasis,localBasis]
        · simp [c,z,e,phaseBasis,localBasis]
    rw [Function.comp_apply,h]
    simp [B,a,contactRadialCoordinateMap]
  have h1 := hBD.comp_hasDerivAt 0 hc
  have h2 : HasDerivAt (fun t : ℝ=>(q,(1+t) • a)) (0,a) 0 := by
    simpa using (hasDerivAt_const (0:ℝ) q).prodMk
      (((hasDerivAt_id (0:ℝ)).const_add 1).smul_const a)
  rw [he] at h1
  exact h1.unique h2

def contactPulledOne {n : ℕ} (L : LocalL n) (q v : Vec (Fin n))
    (A : ChartPhase n→L[ℝ]ChartPhase n) : ContactExterior (PhaseCovector n) :=
  ∑ i,dY L q v i • contactExteriorInclusion (contactDualPullback A (actualContactDq i))

def contactPulledTwo {n : ℕ} (L : LocalL n) (q v : Vec (Fin n))
    (A : ChartPhase n→L[ℝ]ChartPhase n) : ContactExterior (PhaseCovector n) :=
  contactExteriorTwoSum (contactDualPullback A ∘ actualContactDp L q v)
    (contactDualPullback A ∘ actualContactDq)

theorem contactPulledTopDensity {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q v : Vec (Fin n))
    (hq : q∈C.U) (hv : v≠0) (A : ChartPhase n→L[ℝ]ChartPhase n) :
    let E := (contactPhaseBasis n).dualBasis.reindex (contactInterleavedIndex n).symm
    (contactPulledTwo (chartEnergy F C) q v A)^n=
      n.factorial • ((A.det*(gMatrix (chartEnergy F C) q v).det) •
        ExteriorAlgebra.ιMulti ℝ (n*2) E) := by
  let L := chartEnergy F C
  let B := fderiv ℝ (contactLegendreCoordinateMap L) (q,v)
  let E := (contactPhaseBasis n).dualBasis.reindex (contactInterleavedIndex n).symm
  let H := contactDualPullback A
  let K := contactDualPullback B
  have hrow : ∀ j : PhaseIndex n,K ((contactPhaseBasis n).dualBasis j)=
      Sum.elim actualContactDq (actualContactDp L q v) j := by
    intro j
    apply LinearMap.ext; intro w
    change (contactPhaseBasis n).dualBasis j (B w)=_
    unfold B L
    rw [contactPhaseDualRead,contactLegendreDerivativeCoordinates F C q v hq hv]
    cases j <;> rfl
  have hfun : (H.comp K) ∘ E=
      Sum.elim (H ∘ actualContactDq) (H ∘ actualContactDp L q v) ∘ contactInterleavedIndex n := by
    funext i
    have hh := congrArg H (hrow (contactInterleavedIndex n i))
    simp only [Function.comp_apply, LinearMap.comp_apply, E, Module.Basis.reindex_apply, Equiv.symm_symm]
    rw [hh]
    cases contactInterleavedIndex n i <;> rfl
  have hb : B.det = (gMatrix (chartEnergy F C) q v).det := by
    unfold B L
    rw [←actualPhaseLinearMatrixDet,contactLegendreDerivativeMatrix F C q v hq hv,chartLegendreJacobianDet]
  rw [contactPulledTwo,contactExteriorTwoTopPower,contactPairProductExterior,←hfun,
    actualExteriorTopDetMap E (H.comp K),LinearMap.det_comp,contactDualPullbackDet,
    contactDualPullbackDet,hb]

theorem actualContactAngularWedgeContraction {ι : Type*} [Fintype ι] {m : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι (m+1)) (s : ℝ) (hs : s*s=1)
    (q : Vec (Fin (m+1))) (u : Vec (Fin m)) (hq : q∈C.U) :
    let v := contactAngularUnit F C s q u
    let A := fderiv ℝ (contactRadialCoordinateMap F C s) (q,Fin.cons 1 u)
    let E := (contactPhaseBasis (m+1)).dualBasis.reindex (contactInterleavedIndex (m+1)).symm
    contactPulledOne (chartEnergy F C) q v A * (contactPulledTwo (chartEnergy F C) q v A)^m=
      ((m.factorial:ℝ)*(A.det*(gMatrix (chartEnergy F C) q v).det)) •
        contactInterior contactRadiusEval (ExteriorAlgebra.ιMulti ℝ ((m+1)*2) E) := by
  let v := contactAngularUnit F C s q u
  let A := fderiv ℝ (contactRadialCoordinateMap F C s) (q,Fin.cons 1 u)
  let E := (contactPhaseBasis (m+1)).dualBasis.reindex (contactInterleavedIndex (m+1)).symm
  let L := chartEnergy F C
  have hv : v≠0 := by
    have h := contactAngularUnitNorm F C s hs q u hq
    intro he
    change contactChartRadius F C q v=1 at h
    rw [he] at h
    simp [contactChartRadius,F.zero _ (C.sphereImage _ hq)] at h
  have hA := contactRadialChartDerivativeRadialAxis F C s hs q u hq
  have hq0 : ∀ i,contactRadiusEval ((contactDualPullback A ∘ actualContactDq) i)=0 := by
    intro i
    change actualContactDq i (A (phaseBasis (Sum.inr 0)))=0
    rw [hA]
    rfl
  have hp : ∀ i,contactRadiusEval ((contactDualPullback A ∘ actualContactDp L q v) i)=dY L q v i := by
    intro i
    change actualContactDp L q v i (A (phaseBasis (Sum.inr 0)))=dY L q v i
    rw [hA]
    exact actualContactRadialDp F C q v hq hv i
  have hC := contactInteriorTwoPower contactRadiusEval
    (contactDualPullback A ∘ actualContactDp L q v)
    (contactDualPullback A ∘ actualContactDq) hq0 m
  change contactInterior contactRadiusEval ((contactPulledTwo L q v A)^(m+1))=
    ((m+1:ℕ):ℝ) • (contactExteriorOneSum contactRadiusEval
      (contactDualPullback A ∘ actualContactDp L q v)
      (contactDualPullback A ∘ actualContactDq)*(contactPulledTwo L q v A)^m) at hC
  unfold contactExteriorOneSum at hC
  simp_rw [hp] at hC
  change _=((m+1:ℕ):ℝ) • (contactPulledOne L q v A*(contactPulledTwo L q v A)^m) at hC
  rw [contactPulledTopDensity F C q v hq hv A,map_nsmul,map_smul] at hC
  apply (smul_right_injective _ (show ((m+1:ℕ):ℝ)≠0 by positivity))
  refine hC.symm.trans ?_
  rw [Nat.factorial_succ]
  rw [←Nat.cast_smul_eq_nsmul ℝ,Nat.cast_mul,mul_smul,←mul_smul (m.factorial : ℝ)]

end
end HomogeneousRanders
