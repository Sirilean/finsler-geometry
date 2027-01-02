import HomogeneousRanders.AbstractActualContactAngularDensity
import HomogeneousRanders.ActualContactAngularBasisDensity

/-! The actual contact form on any local atlas has the true
Legendre derivative, and the top exterior power contracts
against the actual radial direction. At unit radius its
angular density is the genuine Hilbert ∧ (dHilbert)^m,
with the usual m! coefficient. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff ENNReal BigOperators
universe u v
variable {m : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas (m+1) M I)

set_option linter.unusedSectionVars false in
theorem abstractActualContactRadialDp
    (i₀ : I) (q v : Vec (Fin (m+1)))
    (hq : q∈(A.chart i₀).target) (hv : v≠0) (i : Fin (m+1)) :
    actualRadialEvaluation v (actualContactDp (abstractAtlasEnergy A i₀) q v i)=
      dY (abstractAtlasEnergy A i₀) q v i := by
  let L := abstractAtlasEnergy A i₀
  let φ := fun z : ChartPhase (m+1)=>dY L z.1 z.2 i
  have hφ := (localSmoothPartialY L q v (abstractAtlasEnergySmooth A i₀ q v hq hv) i).differentiableAt (by simp)
  have hline : HasDerivAt (fun t : ℝ=>(q,(1+t) • v)) (0,v) 0 := by
    simpa using (hasDerivAt_const (0:ℝ) q).prodMk (((hasDerivAt_id (0:ℝ)).const_add 1).smul_const v)
  have hφ' : HasFDerivAt φ (fderiv ℝ φ (q,v)) (q,(1+(0:ℝ)) • v) := by
    simpa using hφ.hasFDerivAt
  have hleft := hφ'.comp_hasDerivAt 0 hline
  have hright : HasDerivAt (fun t : ℝ=>(1+t)*dY L q v i) (dY L q v i) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).const_add 1).mul_const (dY L q v i))
  have he : (fun t : ℝ=>φ (q,(1+t) • v))=ᶠ[nhds 0](fun t=>(1+t)*dY L q v i) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (-1:ℝ)<0)] with t ht
    have ht' : (-1:ℝ)<t := ht
    exact abstractAtlasDYScale A i₀ q v hq hv (1+t) (by linarith) i
  exact hleft.unique (hright.congr_of_eventuallyEq he)


set_option linter.unusedSectionVars false in
theorem abstractActualContactDpReadout
    (i₀ : I) (q v : Vec (Fin (m+1)))
    (hq : q∈(A.chart i₀).target) (hv : v≠0) (u : ChartPhase (m+1)) (i : Fin (m+1)) :
    actualContactDp (abstractAtlasEnergy A i₀) q v i u=
      (matrixAct (mixedXY (abstractAtlasEnergy A i₀) q v) u.1+
        matrixAct (gMatrix (abstractAtlasEnergy A i₀) q v) u.2) i := by
  let L := abstractAtlasEnergy A i₀
  let φ := fun z : ChartPhase (m+1)=>dY L z.1 z.2 i
  have hφ := (localSmoothPartialY L q v (abstractAtlasEnergySmooth A i₀ q v hq hv) i).differentiableAt (by simp)
  unfold actualContactDp
  change fderiv ℝ φ (q,v) (u.1,u.2)=_
  rw [splitProductDerivative φ q v u.1 u.2 hφ,derivativeCoordinateExpansion,derivativeCoordinateExpansion]
  simp [φ,L,mixedXY,gMatrix,matrixAct,mul_comm]


set_option linter.unusedSectionVars false in
theorem abstractContactLegendreCoordinateSmooth
    (i₀ : I) (q v : Vec (Fin (m+1)))
    (hq : q∈(A.chart i₀).target) (hv : v≠0) :
    ContDiffAt ℝ ∞ (contactLegendreCoordinateMap (abstractAtlasEnergy A i₀)) (q,v) := by
  exact contDiffAt_fst.prodMk (contDiffAt_pi.mpr
    (localSmoothPartialY (abstractAtlasEnergy A i₀) q v (abstractAtlasEnergySmooth A i₀ q v hq hv)))

theorem abstractContactLegendreDerivativeCoordinates
    (i₀ : I) (q v : Vec (Fin (m+1)))
    (hq : q∈(A.chart i₀).target) (hv : v≠0) (u : ChartPhase (m+1)) :
    let P := fderiv ℝ (contactLegendreCoordinateMap (abstractAtlasEnergy A i₀)) (q,v)
    P u=(u.1,fun i=>actualContactDp (abstractAtlasEnergy A i₀) q v i u) := by
  have h := (abstractContactLegendreCoordinateSmooth A i₀ q v hq hv).differentiableAt (by simp)
  apply Prod.ext
  · have hh := (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp (q,v) h.hasFDerivAt
    exact congrArg (fun B : ChartPhase (m+1)→L[ℝ]Vec (Fin (m+1))=>B u)
      (hh.unique (ContinuousLinearMap.fst ℝ (Vec (Fin (m+1))) (Vec (Fin (m+1)))).hasFDerivAt)
  · funext i
    have hh := ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)).hasFDerivAt.comp
      (q,v) h.hasFDerivAt
    have hi := (localSmoothPartialY (abstractAtlasEnergy A i₀) q v
      (abstractAtlasEnergySmooth A i₀ q v hq hv) i).differentiableAt (by simp)
    exact congrArg (fun B : ChartPhase (m+1)→L[ℝ]ℝ=>B u) (hh.unique hi.hasFDerivAt)

theorem abstractContactLegendreDerivativeMatrix
    (i₀ : I) (q v : Vec (Fin (m+1)))
    (hq : q∈(A.chart i₀).target) (hv : v≠0) :
    phaseLinearMatrix (fderiv ℝ (contactLegendreCoordinateMap (abstractAtlasEnergy A i₀)) (q,v))=
      chartLegendreJacobianMatrix (abstractAtlasEnergy A i₀) q v := by
  ext i j
  unfold phaseLinearMatrix
  rw [abstractContactLegendreDerivativeCoordinates A i₀ q v hq hv]
  cases i <;> cases j <;>
    simp [chartLegendreJacobianMatrix,phaseComponent,phaseBasis,abstractActualContactDpReadout A i₀ q v hq hv,
      matrixAct,Matrix.one_apply,localBasis,mul_ite]


theorem abstractContactRadialChartDerivativeRadialAxis
    (i₀ : I) (s : ℝ) (hs : s*s=1)
    (q : Vec (Fin (m+1))) (u : Vec (Fin m)) (hq : q∈(A.chart i₀).target) :
    fderiv ℝ (abstractContactRadialCoordinateMap A i₀ s) (q,Fin.cons 1 u)
      (phaseBasis (Sum.inr 0))=(0,abstractContactAngularUnit A i₀ s q u) := by
  let z : ChartPhase (m+1) := (q,Fin.cons 1 u)
  let e : ChartPhase (m+1) := phaseBasis (Sum.inr 0)
  let a := abstractContactAngularUnit A i₀ s q u
  let B := abstractContactRadialCoordinateMap A i₀ s
  let c := fun t : ℝ => z+t • e
  have hc : HasDerivAt c e 0 := by
    simpa [c] using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add z
  have hz : c 0=z := by simp [c]
  have hB := (abstractContactRadialCoordinateMapSmooth A i₀ s hs z hq).differentiableAt (by simp)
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
    simp [B,a,abstractContactRadialCoordinateMap]
  have h1 := hBD.comp_hasDerivAt 0 hc
  have h2 : HasDerivAt (fun t : ℝ=>(q,(1+t) • a)) (0,a) 0 := by
    simpa using (hasDerivAt_const (0:ℝ) q).prodMk
      (((hasDerivAt_id (0:ℝ)).const_add 1).smul_const a)
  rw [he] at h1
  exact h1.unique h2


theorem abstractContactPulledTopDensity
    (i₀ : I) (q v : Vec (Fin (m+1)))
    (hq : q∈(A.chart i₀).target) (hv : v≠0) (P : ChartPhase (m+1)→L[ℝ]ChartPhase (m+1)) :
    let E := (contactPhaseBasis (m+1)).dualBasis.reindex (contactInterleavedIndex (m+1)).symm
    (contactPulledTwo (abstractAtlasEnergy A i₀) q v P)^(m+1)=
      (m+1).factorial • ((P.det*(gMatrix (abstractAtlasEnergy A i₀) q v).det) •
        ExteriorAlgebra.ιMulti ℝ ((m+1)*2) E) := by
  let L := abstractAtlasEnergy A i₀
  let B := fderiv ℝ (contactLegendreCoordinateMap L) (q,v)
  let E := (contactPhaseBasis (m+1)).dualBasis.reindex (contactInterleavedIndex (m+1)).symm
  let H := contactDualPullback P
  let K := contactDualPullback B
  have hrow : ∀ j : PhaseIndex (m+1),K ((contactPhaseBasis (m+1)).dualBasis j)=
      Sum.elim actualContactDq (actualContactDp L q v) j := by
    intro j
    apply LinearMap.ext
    intro w
    change (contactPhaseBasis (m+1)).dualBasis j (B w)=_
    unfold B L
    rw [contactPhaseDualRead,abstractContactLegendreDerivativeCoordinates A i₀ q v hq hv]
    cases j <;> rfl
  have hfun : (H.comp K) ∘ E=
      Sum.elim (H ∘ actualContactDq) (H ∘ actualContactDp L q v) ∘ contactInterleavedIndex (m+1) := by
    funext i
    have hh := congrArg H (hrow (contactInterleavedIndex (m+1) i))
    simp only [Function.comp_apply, LinearMap.comp_apply, E, Module.Basis.reindex_apply, Equiv.symm_symm]
    rw [hh]
    cases contactInterleavedIndex (m+1) i <;> rfl
  have hb : B.det = (gMatrix (abstractAtlasEnergy A i₀) q v).det := by
    unfold B L
    rw [←actualPhaseLinearMatrixDet,abstractContactLegendreDerivativeMatrix A i₀ q v hq hv,chartLegendreJacobianDet]
  rw [contactPulledTwo,contactExteriorTwoTopPower,contactPairProductExterior,←hfun,
    actualExteriorTopDetMap E (H.comp K),LinearMap.det_comp,contactDualPullbackDet,
    contactDualPullbackDet,hb]

theorem abstractActualContactAngularWedgeContraction
    (i₀ : I) (s : ℝ) (hs : s*s=1)
    (q : Vec (Fin (m+1))) (u : Vec (Fin m)) (hq : q∈(A.chart i₀).target) :
    let v := abstractContactAngularUnit A i₀ s q u
    let P := fderiv ℝ (abstractContactRadialCoordinateMap A i₀ s) (q,Fin.cons 1 u)
    let E := (contactPhaseBasis (m+1)).dualBasis.reindex (contactInterleavedIndex (m+1)).symm
    contactPulledOne (abstractAtlasEnergy A i₀) q v P * (contactPulledTwo (abstractAtlasEnergy A i₀) q v P)^m=
      ((m.factorial:ℝ)*(P.det*(gMatrix (abstractAtlasEnergy A i₀) q v).det)) •
        contactInterior contactRadiusEval (ExteriorAlgebra.ιMulti ℝ ((m+1)*2) E) := by
  let v := abstractContactAngularUnit A i₀ s q u
  let P := fderiv ℝ (abstractContactRadialCoordinateMap A i₀ s) (q,Fin.cons 1 u)
  let E := (contactPhaseBasis (m+1)).dualBasis.reindex (contactInterleavedIndex (m+1)).symm
  let L := abstractAtlasEnergy A i₀
  have hv : v≠0 := by
    have h := abstractContactAngularUnitNorm A i₀ s hs q u hq
    intro he
    change A.norm i₀ q v=1 at h
    rw [he] at h
    rw [A.normZero i₀ q hq] at h
    norm_num at h
  have hA := abstractContactRadialChartDerivativeRadialAxis A i₀ s hs q u hq
  have hq0 : ∀ i,contactRadiusEval ((contactDualPullback P ∘ actualContactDq) i)=0 := by
    intro i
    change actualContactDq i (P (phaseBasis (Sum.inr 0)))=0
    rw [hA]
    rfl
  have hp : ∀ i,contactRadiusEval ((contactDualPullback P ∘ actualContactDp L q v) i)=dY L q v i := by
    intro i
    change actualContactDp L q v i (P (phaseBasis (Sum.inr 0)))=dY L q v i
    rw [hA]
    exact abstractActualContactRadialDp A i₀ q v hq hv i
  have hC := contactInteriorTwoPower contactRadiusEval
    (contactDualPullback P ∘ actualContactDp L q v)
    (contactDualPullback P ∘ actualContactDq) hq0 m
  change contactInterior contactRadiusEval ((contactPulledTwo L q v P)^(m+1))=
    ((m+1:ℕ):ℝ) • (contactExteriorOneSum contactRadiusEval
      (contactDualPullback P ∘ actualContactDp L q v)
      (contactDualPullback P ∘ actualContactDq)*(contactPulledTwo L q v P)^m) at hC
  unfold contactExteriorOneSum at hC
  simp_rw [hp] at hC
  change _=((m+1:ℕ):ℝ) • (contactPulledOne L q v P*(contactPulledTwo L q v P)^m) at hC
  rw [abstractContactPulledTopDensity A i₀ q v hq hv P,map_nsmul,map_smul] at hC
  apply (smul_right_injective _ (show ((m+1:ℕ):ℝ)≠0 by positivity))
  refine hC.symm.trans ?_
  rw [Nat.factorial_succ]
  rw [←Nat.cast_smul_eq_nsmul ℝ,Nat.cast_mul,mul_smul,←mul_smul (m.factorial : ℝ)]

theorem abstractActualContactAngularDensityWedge
    (i₀ : I) (s : ℝ) (hs : s*s=1)
    (q : Vec (Fin (m+1))) (u : Vec (Fin m)) (hq : q∈(A.chart i₀).target) :
    let v := abstractContactAngularUnit A i₀ s q u
    let P := fderiv ℝ (abstractContactRadialCoordinateMap A i₀ s) (q,Fin.cons 1 u)
    ∃ c : ℝ,
      contactPulledOne (abstractAtlasEnergy A i₀) q v P * (contactPulledTwo (abstractAtlasEnergy A i₀) q v P)^m=
        c • ExteriorAlgebra.ιMulti ℝ (m*2+1)
          (fun k=>contactAngularOrderedBasis m ⟨k.val+1,by omega⟩) ∧
      ENNReal.ofReal |c|=(m.factorial:ℝ≥0∞)*abstractContactAngularDensity A i₀ s q u := by
  let v := abstractContactAngularUnit A i₀ s q u
  let P := fderiv ℝ (abstractContactRadialCoordinateMap A i₀ s) (q,Fin.cons 1 u)
  let c : ℝ := (m.factorial:ℝ)*(P.det*(gMatrix (abstractAtlasEnergy A i₀) q v).det)
  refine ⟨c,?_,?_⟩
  · have h := abstractActualContactAngularWedgeContraction A i₀ s hs q u hq
    dsimp only at h
    rwa [←show contactAngularOrderedBasis m=
      (contactPhaseBasis (m+1)).dualBasis.reindex (contactInterleavedIndex (m+1)).symm from rfl,
      contactAngularBasisContraction] at h
  · have hB : abstractContactRadialCoordinateMap A i₀ s (q,Fin.cons 1 u)=(q,v) := by
      simp [abstractContactRadialCoordinateMap,v]
    unfold abstractContactAngularDensity abstractChartContactDensity c
    dsimp only
    rw [hB,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_mul (abs_nonneg _),ENNReal.ofReal_natCast]

end
end HomogeneousRanders
