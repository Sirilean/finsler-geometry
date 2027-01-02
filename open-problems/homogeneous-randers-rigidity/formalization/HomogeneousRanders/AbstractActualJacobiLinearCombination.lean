import HomogeneousRanders.AbstractActualFrameJacobiRates

/-! Finite linear combinations of actual normal Jacobi fields are
constructed in the genuine tangent quotient, not in a fictitious
global coordinate space. Chart registration makes their derivatives
and the original linearized equation genuine in every chart. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff BigOperators
universe u v
variable {n k : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))
  (z : AbstractManifoldUnitState A)
local notation "γ" => (fun r=>G.flow r z)
local notation "x" => (fun r=>abstractUnitStateBase A (G.flow r z))
variable (J : Fin k→ℝ→AbstractManifoldTangent A) (a : Vec (Fin k))

def abstractActualJacobiCombination (t : ℝ) : AbstractManifoldTangent A :=
  let i := Classical.choose (A.cover (x t))
  let q : (A.chart i).target := ⟨A.chart i (x t),(A.chart i).map_source (Classical.choose_spec (A.cover _))⟩
  abstractTangentChartMap A i (q,∑ k,a k • abstractTangentCoordinateVelocity A i (J k t))

set_option linter.unusedSectionVars false in
theorem abstractActualJacobiCombinationBase (t : ℝ) :
    abstractTangentBase A (abstractActualJacobiCombination A G z J a t)=x t := by
  unfold abstractActualJacobiCombination
  exact (A.chart _).left_inv (Classical.choose_spec (A.cover _))

theorem abstractActualJacobiCombinationCoordinate
    (hJ : ∀ k,AbstractAtlasNormalJacobi A γ (J k))
    (i : I) (t : ℝ) (hi : x t∈(A.chart i).source) :
    abstractTangentCoordinateVelocity A i (abstractActualJacobiCombination A G z J a t)=
      ∑ l,a l • abstractTangentCoordinateVelocity A i (J l t) := by
  let c := Classical.choose (A.cover (x t))
  have hc : x t∈(A.chart c).source := Classical.choose_spec (A.cover _)
  let q : (A.chart c).target := ⟨A.chart c (x t),(A.chart c).map_source hc⟩
  let D := fderiv ℝ (abstractChartTransition A c i) q.val
  change abstractTangentCoordinateVelocity A i (abstractTangentChartMap A c
    (q,∑ l,a l • abstractTangentCoordinateVelocity A c (J l t)))=_
  rw [abstractTangentCoordinateVelocityMk A i c _ (by rw [(A.chart c).left_inv hc];exact hi),map_sum]
  apply Finset.sum_congr rfl
  intro l _
  have h := abstractTangentCoordinateTransition A (J l t) c i
    (by rw [(hJ l).1];exact hc) (by rw [(hJ l).1];exact hi)
  rw [(hJ l).1 t] at h
  rw [map_smul,←h]

theorem abstractActualJacobiCombinationDerivative
    (hJ : ∀ k,AbstractAtlasNormalJacobi A γ (J k))
    (i : I) (t : ℝ) (hi : x t∈(A.chart i).source) :
    deriv (fun r=>abstractTangentCoordinateVelocity A i (abstractActualJacobiCombination A G z J a r)) t=
      ∑ l,a l • deriv (fun r=>abstractTangentCoordinateVelocity A i (J l r)) t := by
  have hNear : (fun r=>abstractTangentCoordinateVelocity A i (abstractActualJacobiCombination A G z J a r))=ᶠ[nhds t]
      (fun r=>∑ l,a l • abstractTangentCoordinateVelocity A i (J l r)) := by
    filter_upwards [((abstractUnitStateBaseContinuous A).comp (abstractAtlasCompleteFlowContinuous A G z)).continuousAt.eventually
      ((A.chart i).open_source.mem_nhds hi)] with r hr
    exact abstractActualJacobiCombinationCoordinate A G z J a hJ i r hr
  have hD : ∀ l,HasDerivAt (fun r=>a l • abstractTangentCoordinateVelocity A i (J l r))
      (a l • deriv (fun r=>abstractTangentCoordinateVelocity A i (J l r)) t) t := fun l=>
      (((hJ l).2 i t hi).1.differentiableAt (by simp)).hasDerivAt.const_smul (a l)
  exact ((HasDerivAt.fun_sum (u:=Finset.univ) (fun l _=>hD l)).congr_of_eventuallyEq hNear).deriv

theorem abstractActualJacobiCombinationNormal
    (hJ : ∀ k,AbstractAtlasNormalJacobi A γ (J k)) :
    AbstractAtlasNormalJacobi A γ (abstractActualJacobiCombination A G z J a) := by
  refine ⟨abstractActualJacobiCombinationBase A G z J a,?_⟩
  intro i t hi
  let W := abstractActualJacobiCombination A G z J a
  let j := fun r=>abstractTangentCoordinateVelocity A i (W r)
  let B := fun l r=>abstractTangentCoordinateVelocity A i (J l r)
  let q := abstractStatePosition A i (γ t)
  let v := abstractStateVelocity A i (γ t)
  let L := abstractAtlasEnergy A i
  have hChart : ∀ᶠ r in nhds t,x r∈(A.chart i).source :=
    ((abstractUnitStateBaseContinuous A).comp (abstractAtlasCompleteFlowContinuous A G z)).continuousAt.eventually
      ((A.chart i).open_source.mem_nhds hi)
  have he : j=ᶠ[nhds t](fun r=>∑ l,a l • B l r) := by
    filter_upwards [hChart] with r hr
    exact abstractActualJacobiCombinationCoordinate A G z J a hJ i r hr
  have hD : deriv j=ᶠ[nhds t](fun r=>∑ l,a l • deriv (B l) r) := by
    filter_upwards [hChart] with r hr
    exact abstractActualJacobiCombinationDerivative A G z J a hJ i r hr
  have hs : ContDiffAt ℝ ∞ j t := by
    exact (ContDiffAt.sum (s:=Finset.univ) (f:=fun l r=>a l • B l r) (fun l _=>
      contDiffAt_const.smul ((hJ l).2 i t hi).1)).congr_of_eventuallyEq he
  refine ⟨hs,?_,?_⟩
  · change bilinear (gMatrix L q v) v (j t)=0
    rw [he.eq_of_nhds,actualBilinearSumSecond]
    apply Finset.sum_eq_zero
    intro l _
    have hNormal : bilinear (gMatrix L q v) v (B l t)=0 := ((hJ l).2 i t hi).2.1
    rw [hNormal,mul_zero]
  · change deriv (deriv j) t=(-2:ℝ) •
      (matrixAct (sprayBaseMatrix L q v) (j t)+matrixAct (sprayVerticalMatrix L q v) (deriv j t))
    have hSecond : ∀ l,HasDerivAt (fun r=>a l • deriv (B l) r)
        (a l • deriv (deriv (B l)) t) t := by
      intro l
      have hs' : ContDiffAt ℝ 1 (fderiv ℝ (B l)) t :=
        (show ContDiffAt ℝ ∞ (B l) t from ((hJ l).2 i t hi).1).fderiv_right (by
          exact WithTop.coe_le_coe.mpr (le_top : ((1:ℕ∞)+1) ≤ ⊤))
      have hd' : ContDiffAt ℝ 1 (deriv (B l)) t := by
        simpa only [fderiv_deriv] using hs'.clm_apply
          (show ContDiffAt ℝ 1 (fun _ : ℝ=>(1:ℝ)) t from contDiffAt_const)
      exact (hd'.differentiableAt (by simp)).hasDerivAt.const_smul (a l)
    have hd := (HasDerivAt.fun_sum (u:=Finset.univ) (fun l _=>hSecond l)).congr_of_eventuallyEq hD
    rw [hd.deriv,he.eq_of_nhds,hD.eq_of_nhds,actualMatrixActSum,actualMatrixActSum]
    have hLin : ∀ l,deriv (deriv (B l)) t=(-2:ℝ) •
        (matrixAct (sprayBaseMatrix L q v) (B l t)+matrixAct (sprayVerticalMatrix L q v) (deriv (B l) t)) :=
      fun l=>((hJ l).2 i t hi).2.2
    simp_rw [hLin]
    rw [←Finset.sum_add_distrib,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [smul_comm,smul_add]

end
end HomogeneousRanders
