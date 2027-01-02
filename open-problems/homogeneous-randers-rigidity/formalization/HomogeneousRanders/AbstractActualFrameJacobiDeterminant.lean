import HomogeneousRanders.AbstractActualFrameCurvatureProperties
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The genuine angular Jacobi tensor is nonsingular before the
first conjugate time; its terminal derivative is nonsingular by
actual initial-value uniqueness, not by an assumed endpoint rank.
All combinations are fields in the original tangent quotient. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff BigOperators
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))
  (z : AbstractManifoldUnitState A)
local notation "γ" => (fun r=>G.flow r z)
local notation "x" => (fun r=>abstractUnitStateBase A (G.flow r z))
local notation "qAt" => (fun i r=>abstractStatePosition A i (G.flow r z))
local notation "vAt" => (fun i r=>abstractStateVelocity A i (G.flow r z))
local notation "hAt" => (fun i r=>gMatrix (abstractAtlasEnergy A i) (qAt i r) (vAt i r))

theorem actualOrthonormalCombinationZero {m k : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (e : Fin k→Vec (Fin m)) (hG : ∀ i j,bilinear H (e i) (e j)=if i=j then 1 else 0)
    (a : Vec (Fin k)) (ha : (∑ i,a i • e i)=0) : a=0 := by
  funext j
  have h := congrArg (fun w=>bilinear H w (e j)) ha
  change bilinear H (∑ i,a i • e i) (e j)=bilinear H 0 (e j) at h
  rw [actualBilinearSumFirst] at h
  simp_rw [hG] at h
  simpa [bilinear,mul_ite,Finset.sum_ite_eq'] using h

theorem actualMatrixDetNonzeroFromKernel {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (h : ∀ a : Vec (Fin m),matrixAct M a=0→a=0) : M.det≠0 := by
  have hInj : Injective M.mulVec := by
    intro a b hab
    apply sub_eq_zero.mp
    apply h
    change M.mulVec (a-b)=0
    rw [Matrix.mulVec_sub,hab,sub_self]
  exact ((Matrix.isUnit_iff_isUnit_det M).mp (Matrix.mulVec_injective_iff_isUnit.mp hInj)).ne_zero

variable (E J : Fin (n-1)→ℝ→AbstractManifoldTangent A)
  (hE : ∀ j,AbstractActualParallelFieldOn A G z (E j) (Icc (-1) (Real.pi+1)))
  (hJ : ∀ j,AbstractAtlasNormalJacobi A (fun r => G.flow r z) (J j))
local notation "eAt" => (fun i j r=>abstractTangentCoordinateVelocity A i (E j r))
local notation "jAt" => (fun i j r=>abstractTangentCoordinateVelocity A i (J j r))
variable (hGram : ∀ a b t,t∈Icc 0 Real.pi→abstractAtlasGram A (G.flow t z) (E a t) (E b t)=if a=b then 1 else 0)
  (hN : ∀ a t,t∈Icc 0 Real.pi→abstractAtlasGram A (G.flow t z) (G.flow t z).val (E a t)=0)

include hE hGram hN in
set_option linter.unusedSectionVars false in
theorem abstractActualFrameChartGramAndNormal (i : I) (t : ℝ) (hi : x t∈(A.chart i).source)
    (ht : t∈Icc 0 Real.pi) :
    (∀ a b,bilinear (hAt i t) (eAt i a t) (eAt i b t)=if a=b then 1 else 0) ∧
    ∀ a,bilinear (hAt i t) (vAt i t) (eAt i a t)=0 := by
  constructor
  · intro a b
    have h := hGram a b t ht
    rw [abstractAtlasGramInChart A i _ _ _ ((hE a).1 t) ((hE b).1 t) hi] at h
    exact h
  · intro a
    have h := hN a t ht
    rw [abstractAtlasGramInChart A i _ _ _ rfl ((hE a).1 t) hi] at h
    exact h

include hE hJ hGram in
set_option linter.unusedSectionVars false in
theorem abstractActualFrameCombinationNontrivial (i : I) (hi : x 0∈(A.chart i).source)
    (hInit : ∀ j,deriv (jAt i j) 0=eAt i j 0)
    (a : Vec (Fin (n-1))) (ha : a≠0) :
    ∃ t,¬abstractNormalJacobiZeroAt A γ (abstractActualJacobiCombination A G z J a) t := by
  by_contra! hAll
  let Z := abstractActualJacobiCombination A G z J a
  have he : (fun r=>abstractTangentCoordinateVelocity A i (Z r))=ᶠ[nhds 0](fun _=>0) := by
    filter_upwards [((abstractUnitStateBaseContinuous A).comp (abstractAtlasCompleteFlowContinuous A G z)).continuousAt.eventually
      ((A.chart i).open_source.mem_nhds hi)] with r hr
    exact hAll r i hr
  have h := abstractActualJacobiCombinationDerivative A G z J a hJ i 0 hi
  change deriv (fun r=>abstractTangentCoordinateVelocity A i (Z r)) 0=_ at h
  rw [he.deriv_eq,deriv_const] at h
  simp_rw [hInit] at h
  have hG : ∀ a b,bilinear (hAt i 0) (eAt i a 0) (eAt i b 0)=if a=b then 1 else 0 := by
    intro a b
    have hh := hGram a b 0 ⟨le_rfl,Real.pi_pos.le⟩
    rw [abstractAtlasGramInChart A i _ _ _ ((hE a).1 0) ((hE b).1 0) hi] at hh
    exact hh
  exact ha (actualOrthonormalCombinationZero (hAt i 0) (fun k=>eAt i k 0) hG a h.symm)

include hE hJ hGram hN in
set_option linter.unusedSectionVars false in
theorem abstractActualFrameYZeroKernel (hn : 1≤n) (t : ℝ) (ht : t∈Icc 0 Real.pi)
    (a : Vec (Fin (n-1)))
    (ha : matrixAct (abstractActualFrameY A G z E J t) a=0) :
    abstractNormalJacobiZeroAt A γ (abstractActualJacobiCombination A G z J a) t := by
  intro i hi
  let Z := abstractActualJacobiCombination A G z J a
  let w := abstractTangentCoordinateVelocity A i (Z t)
  obtain ⟨hG,hNorm⟩ := abstractActualFrameChartGramAndNormal A G z E hE hGram hN i t hi ht
  obtain ⟨hqt,hvt⟩ := abstractUnitStateSlit A i (γ t) hi
  have hZ := abstractActualJacobiCombinationNormal A G z J a hJ
  have hExpand := actualNormalFrameReconstruction hn (hAt i t) (vAt i t) w (fun k=>eAt i k t)
    (abstractAtlasMetricSymmetric A i _ _ hqt hvt) (abstractActualUnitHessianOne A G z i t hi)
    (hZ.2 i t hi).2.1 hNorm hG
  have hCoeff (k : Fin (n-1)) : bilinear (hAt i t) w (eAt i k t)=0 := by
    have h := congrFun ha k
    unfold matrixAct at h
    change (∑ l,abstractActualFrameY A G z E J t k l*a l)=0 at h
    unfold w Z
    rw [abstractActualJacobiCombinationCoordinate A G z J a hJ i t hi,actualBilinearSumFirst]
    calc
      _ = ∑ l,abstractActualFrameY A G z E J t k l*a l := by
        apply Finset.sum_congr rfl
        intro l _
        rw [abstractActualFrameYRegistration A G z E J hE hJ i t hi k l,mul_comm]
      _ = 0 := h
  change w = 0
  calc
    w = ∑ j,bilinear (hAt i t) w (eAt i j t) • eAt i j t := hExpand
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [hCoeff,zero_smul]

include hE hJ hGram hN in
set_option linter.unusedSectionVars false in
theorem abstractActualFrameVZeroKernel
    (hn : 1≤n) (t : ℝ) (ht : t∈Icc 0 Real.pi) (i : I) (hi : x t∈(A.chart i).source)
    (a : Vec (Fin (n-1)))
    (ha : matrixAct (abstractActualFrameV A G z E J t) a=0) :
    abstractActualJacobiCovariantChart A G z (abstractActualJacobiCombination A G z J a) i t=0 := by
  let Z := abstractActualJacobiCombination A G z J a
  let w := abstractActualJacobiCovariantChart A G z Z i t
  let L := abstractAtlasEnergy A i
  obtain ⟨hG,hNorm⟩ := abstractActualFrameChartGramAndNormal A G z E hE hGram hN i t hi ht
  obtain ⟨hqt,hvt⟩ := abstractUnitStateSlit A i (γ t) hi
  have hZ := abstractActualJacobiCombinationNormal A G z J a hJ
  have hExpand := actualNormalFrameReconstruction hn (hAt i t) (vAt i t) w (fun k=>eAt i k t)
    (abstractAtlasMetricSymmetric A i _ _ hqt hvt) (abstractActualUnitHessianOne A G z i t hi)
    (abstractActualJacobiCovariantNormal A G z Z hZ i t hi) hNorm hG
  have hLin : w=∑ l,a l • abstractActualJacobiCovariantChart A G z (J l) i t := by
    unfold w Z abstractActualJacobiCovariantChart covariantFieldValue
    change deriv (fun r => abstractTangentCoordinateVelocity A i (abstractActualJacobiCombination A G z J a r)) t +
      matrixAct _ (abstractTangentCoordinateVelocity A i (abstractActualJacobiCombination A G z J a t)) =
      ∑ l,a l • (deriv (fun r => abstractTangentCoordinateVelocity A i (J l r)) t +
        matrixAct _ (abstractTangentCoordinateVelocity A i (J l t)))
    rw [abstractActualJacobiCombinationDerivative A G z J a hJ i t hi,
      abstractActualJacobiCombinationCoordinate A G z J a hJ i t hi,actualMatrixActSum]
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    rw [smul_add]
  have hCoeff (k : Fin (n-1)) : bilinear (hAt i t) w (eAt i k t)=0 := by
    have h := congrFun ha k
    change matrixAct (abstractActualFrameV A G z E J t) a k=0 at h
    rw [abstractActualFrameVRegistration A G z E J hE hJ i t hi] at h
    unfold matrixAct abstractActualFrameVChart at h
    rw [hLin,actualBilinearSumFirst]
    simpa [mul_comm] using h
  change w = 0
  calc
    w = ∑ j,bilinear (hAt i t) w (eAt i j t) • eAt i j t := hExpand
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [hCoeff,zero_smul]

include hE hJ hGram hN in
set_option linter.unusedSectionVars false in
theorem abstractActualFrameJacobiNonsingular
    (hn : 1≤n) (i : I) (hi : x 0∈(A.chart i).source)
    (hInit : ∀ j,deriv (jAt i j) 0=eAt i j 0)
    (hZero : ∀ j,abstractNormalJacobiZeroAt A γ (J j) 0)
    (hTerminal : ∀ j,abstractNormalJacobiZeroAt A γ (J j) Real.pi)
    (hNC : ∀ t,0<t→t<Real.pi→¬AbstractAtlasConjugateAt A γ t) :
    (∀ t∈Ioo 0 Real.pi,(abstractActualFrameY A G z E J t).det≠0) ∧
      (abstractActualFrameV A G z E J Real.pi).det≠0 := by
  have hZ0 (a : Vec (Fin (n-1))) : abstractNormalJacobiZeroAt A γ (abstractActualJacobiCombination A G z J a) 0 := by
    intro c hc
    rw [abstractActualJacobiCombinationCoordinate A G z J a hJ c 0 hc]
    apply Finset.sum_eq_zero
    intro j _
    rw [hZero j c hc,smul_zero]
  have hZT (a : Vec (Fin (n-1))) : abstractNormalJacobiZeroAt A γ (abstractActualJacobiCombination A G z J a) Real.pi := by
    intro c hc
    rw [abstractActualJacobiCombinationCoordinate A G z J a hJ c Real.pi hc]
    apply Finset.sum_eq_zero
    intro j _
    rw [hTerminal j c hc,smul_zero]
  constructor
  · intro t ht
    apply actualMatrixDetNonzeroFromKernel
    intro a ha
    by_contra hne
    have hNZ := abstractActualFrameCombinationNontrivial A G z E J hE hJ hGram i hi hInit a hne
    exact hNC t ht.1 ht.2 ⟨abstractActualJacobiCombination A G z J a,
      abstractActualJacobiCombinationNormal A G z J a hJ,hNZ,hZ0 a,
      abstractActualFrameYZeroKernel A G z E J hE hJ hGram hN hn t ⟨ht.1.le,ht.2.le⟩ a ha⟩
  · apply actualMatrixDetNonzeroFromKernel
    intro a ha
    by_contra hne
    let Z := abstractActualJacobiCombination A G z J a
    obtain ⟨c,hc⟩ := A.cover (x Real.pi)
    have hCov := abstractActualFrameVZeroKernel A G z E J hE hJ hGram hN hn Real.pi
      ⟨Real.pi_pos.le,le_rfl⟩ c hc a ha
    have hZeroT := hZT a c hc
    change abstractActualJacobiCovariantChart A G z Z c Real.pi=0 at hCov
    unfold abstractActualJacobiCovariantChart covariantFieldValue at hCov
    change abstractTangentCoordinateVelocity A c (Z Real.pi) = 0 at hZeroT
    change deriv (fun r => abstractTangentCoordinateVelocity A c (Z r)) Real.pi +
      matrixAct _ (abstractTangentCoordinateVelocity A c (Z Real.pi)) = 0 at hCov
    have hMatZero (C : Matrix (Fin n) (Fin n) ℝ) : matrixAct C (0:Vec (Fin n)) = 0 := by
      exact Matrix.mulVec_zero C
    rw [hZeroT,hMatZero,add_zero] at hCov
    have hPhase : abstractJacobiChartPhase A Z c Real.pi=0 := Prod.ext hZeroT hCov
    have hAll := abstractNormalJacobiZeroPhaseUnique A γ Z
      (abstractAtlasCompleteFlowGlobalGeodesic A G z) (abstractActualJacobiCombinationNormal A G z J a hJ) c Real.pi hc hPhase
    obtain ⟨t,ht⟩ := abstractActualFrameCombinationNontrivial A G z E J hE hJ hGram i hi hInit a hne
    exact ht (hAll t)

end
end HomogeneousRanders
