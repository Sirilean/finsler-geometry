import HomogeneousRanders.ActualExteriorTopDetMap
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Data.List.OfFn

/-! The top exterior coefficient is the determinant of the actual
Legendre phase differential, computed on an explicit ordered dual
basis. The order interleaves dp_i,dq_i; changing orientation cannot
change the absolute density. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff BigOperators

def contactPhaseBasis (n : ℕ) : Module.Basis (PhaseIndex n) ℝ (ChartPhase n) :=
  (Pi.basisFun ℝ (Fin n)).prod (Pi.basisFun ℝ (Fin n))

theorem contactPhaseBasisRead {n : ℕ} (i : PhaseIndex n) :
    contactPhaseBasis n i=phaseBasis i := by
  cases i <;> simp [contactPhaseBasis,phaseBasis,Pi.basisFun_apply] <;> funext j <;> simp [localBasis,Pi.single_apply]

theorem contactPhaseDualRead {n : ℕ} (i : PhaseIndex n) (u : ChartPhase n) :
    (contactPhaseBasis n).dualBasis i u=phaseComponent u i := by
  cases i <;> simp [contactPhaseBasis,phaseComponent]

def contactLegendreCoordinateMap {n : ℕ} (L : LocalL n) (z : ChartPhase n) :
    ChartPhase n := (z.1,fun i=>dY L z.1 z.2 i)

theorem contactLegendreCoordinateSmooth {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q v : Vec (Fin n))
    (hq : q∈C.U) (hv : v≠0) :
    ContDiffAt ℝ ∞ (contactLegendreCoordinateMap (chartEnergy F C)) (q,v) := by
  exact contDiffAt_fst.prodMk (contDiffAt_pi.mpr
    (localSmoothPartialY (chartEnergy F C) q v (actualChartEnergyJointSmooth F C q v hq hv)))

theorem contactLegendreDerivativeCoordinates {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q v : Vec (Fin n))
    (hq : q∈C.U) (hv : v≠0) (u : ChartPhase n) :
    let A := fderiv ℝ (contactLegendreCoordinateMap (chartEnergy F C)) (q,v)
    A u=(u.1,fun i=>actualContactDp (chartEnergy F C) q v i u) := by
  have h := (contactLegendreCoordinateSmooth F C q v hq hv).differentiableAt (by simp)
  apply Prod.ext
  · have hh := (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp (q,v) h.hasFDerivAt
    exact congrArg (fun B : ChartPhase n→L[ℝ]Vec (Fin n)=>B u)
      (hh.unique (ContinuousLinearMap.fst ℝ (Vec (Fin n)) (Vec (Fin n))).hasFDerivAt)
  · funext i
    have hh := ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)).hasFDerivAt.comp
      (q,v) h.hasFDerivAt
    have hi := (localSmoothPartialY (chartEnergy F C) q v
      (actualChartEnergyJointSmooth F C q v hq hv) i).differentiableAt (by simp)
    exact congrArg (fun B : ChartPhase n→L[ℝ]ℝ=>B u) (hh.unique hi.hasFDerivAt)

theorem contactLegendreDerivativeMatrix {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q v : Vec (Fin n))
    (hq : q∈C.U) (hv : v≠0) :
    phaseLinearMatrix (fderiv ℝ (contactLegendreCoordinateMap (chartEnergy F C)) (q,v))=
      chartLegendreJacobianMatrix (chartEnergy F C) q v := by
  ext i j
  unfold phaseLinearMatrix
  rw [contactLegendreDerivativeCoordinates F C q v hq hv]
  cases i <;> cases j <;>
    simp [chartLegendreJacobianMatrix,phaseComponent,phaseBasis,actualContactDpReadout F C q v hq hv,
      matrixAct,Matrix.one_apply,localBasis,mul_ite]

def contactDualPullback {n : ℕ} (A : ChartPhase n→L[ℝ]ChartPhase n) :
    PhaseCovector n→ₗ[ℝ]PhaseCovector n where
  toFun p := p.comp A.toLinearMap
  map_add' a b := by apply LinearMap.ext; intro x; rfl
  map_smul' a b := by apply LinearMap.ext; intro x; rfl

theorem contactDualPullbackDet {n : ℕ} (A : ChartPhase n→L[ℝ]ChartPhase n) :
    LinearMap.det (contactDualPullback A)=A.det := by
  let b := contactPhaseBasis n
  have he : LinearMap.toMatrix b.dualBasis b.dualBasis (contactDualPullback A)=
      (phaseLinearMatrix A).transpose := by
    ext i j
    rw [LinearMap.toMatrix_apply,Module.Basis.dualBasis_repr]
    change b.dualBasis j (A (b i))=phaseComponent (A (phaseBasis i)) j
    rw [contactPhaseBasisRead,contactPhaseDualRead]
  rw [←LinearMap.det_toMatrix b.dualBasis,he,Matrix.det_transpose,actualPhaseLinearMatrixDet]

def contactInterleavedIndex (n : ℕ) : Fin (n*2)≃PhaseIndex n :=
  finProdFinEquiv.symm.trans
    {toFun:=fun p=>if p.2=0 then Sum.inr p.1 else Sum.inl p.1
     invFun:=fun i=>Sum.elim (fun j=>(j,1)) (fun j=>(j,0)) i
     left_inv:=by rintro ⟨i,j⟩;fin_cases j <;> simp
     right_inv:=by intro i;cases i <;> simp}

theorem contactInterleavedIndexApply {n : ℕ} (i : Fin n) (j : Fin 2) :
    contactInterleavedIndex n (finProdFinEquiv (i,j))=
      (if j=0 then Sum.inr i else Sum.inl i) := by
  simp [contactInterleavedIndex]

theorem contactPairProductExterior {n : ℕ} (a b : Fin n→PhaseCovector n) :
    contactPairListProduct (List.ofFn (fun i=>(a i,b i)))=
      ExteriorAlgebra.ιMulti ℝ (n*2)
        (Sum.elim b a ∘ contactInterleavedIndex n) := by
  rw [ExteriorAlgebra.ιMulti_apply,List.ofFn_mul,List.prod_flatten]
  unfold contactPairListProduct
  rw [List.map_ofFn,List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply,List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_nil,mul_one,Fin.val_zero,Fin.val_succ]
  unfold contactSimplePair contactExteriorInclusion
  have h0 := contactInterleavedIndexApply i (0:Fin 2)
  have h1 := contactInterleavedIndexApply i (1:Fin 2)
  simp only [if_true] at h0
  simp at h1
  rw [show (⟨i.val*2+0,by omega⟩:Fin (n*2))=finProdFinEquiv (i,0) by ext; simp [finProdFinEquiv,mul_comm],
    show (⟨i.val*2+1,by omega⟩:Fin (n*2))=finProdFinEquiv (i,1) by ext; simp [finProdFinEquiv,mul_comm,add_comm],h0,h1]
  rfl

theorem actualContactExteriorTopDensity {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q v : Vec (Fin n))
    (hq : q∈C.U) (hv : v≠0) :
    let E := (contactPhaseBasis n).dualBasis.reindex (contactInterleavedIndex n).symm
    (actualHilbertExteriorTwo (chartEnergy F C) q v)^n=
      n.factorial • ((gMatrix (chartEnergy F C) q v).det • ExteriorAlgebra.ιMulti ℝ (n*2) E) := by
  let L := chartEnergy F C
  let B := fderiv ℝ (contactLegendreCoordinateMap L) (q,v)
  let E := (contactPhaseBasis n).dualBasis.reindex (contactInterleavedIndex n).symm
  let H := contactDualPullback B
  have hrow : ∀ j : PhaseIndex n,H ((contactPhaseBasis n).dualBasis j)=
      Sum.elim actualContactDq (actualContactDp L q v) j := by
    intro j
    apply LinearMap.ext; intro u
    change (contactPhaseBasis n).dualBasis j (B u)=_
    unfold B L
    rw [contactPhaseDualRead,contactLegendreDerivativeCoordinates F C q v hq hv]
    cases j <;> rfl
  have hfun : H ∘ E=Sum.elim actualContactDq (actualContactDp L q v) ∘ contactInterleavedIndex n := by
    funext i
    simpa [E] using hrow (contactInterleavedIndex n i)
  rw [actualHilbertExteriorTopPowerWhole L q v,contactPairProductExterior,
    ←hfun,actualExteriorTopDetMap E H,contactDualPullbackDet,
    ←actualPhaseLinearMatrixDet,contactLegendreDerivativeMatrix F C q v hq hv,chartLegendreJacobianDet]

end
end HomogeneousRanders
