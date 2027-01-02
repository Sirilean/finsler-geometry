import HomogeneousRanders.AbstractActualContactAngularCoordinates
import HomogeneousRanders.ActualContactRadialChartDerivative

/-! The arbitrary chart angular parametrization is genuinely
smooth. Under radial scaling its derivative has the same
row/column scaling as ordinary polar coordinates. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff BigOperators
universe u v
variable {m : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas (m+1) M I)

set_option linter.unusedSectionVars false in
theorem abstractContactAngularUnitSmooth
    (i : I) (s : ℝ) (hs : s*s=1)
    (q : Vec (Fin (m+1))) (u : Vec (Fin m)) (hq : q∈(A.chart i).target) :
    ContDiffAt ℝ ∞ (fun z : Vec (Fin (m+1))×Vec (Fin m)=>abstractContactAngularUnit A i s z.1 z.2) (q,u) := by
  let w := actualStereoX s u
  have hwn : w≠0 := by
    intro h
    have hw := actualStereoXUnit s hs u
    change OnSphere w at hw
    rw [h] at hw
    simp [OnSphere,dot] at hw
  have hmap : ContDiffAt ℝ ∞ (fun z : Vec (Fin (m+1))×Vec (Fin m)=>(z.1,actualStereoX s z.2)) (q,u) :=
    contDiffAt_fst.prodMk ((actualStereoXSmooth s).contDiffAt.comp (q,u) contDiffAt_snd)
  have hR := (A.normSlitSmooth i q w hq hwn).comp (q,u) hmap
  exact (hR.inv (A.normPositive i q w hq hwn).ne').smul
    ((actualStereoXSmooth s).contDiffAt.comp (q,u) contDiffAt_snd)

theorem abstractContactRadialCoordinateMapSmooth
    (i : I) (s : ℝ) (hs : s*s=1)
    (z : ChartPhase (m+1)) (hq : z.1∈(A.chart i).target) :
    ContDiffAt ℝ ∞ (abstractContactRadialCoordinateMap A i s) z := by
  have ht : ContDiffAt ℝ ∞ (fun z : ChartPhase (m+1)=>(z.1,fun i : Fin m=>z.2 i.succ)) z := by
    fun_prop
  have hU := (abstractContactAngularUnitSmooth A i s hs z.1 (fun i=>z.2 i.succ) hq).comp z ht
  exact contDiffAt_fst.prodMk ((show ContDiffAt ℝ ∞ (fun z : ChartPhase (m+1)=>z.2 0) z by fun_prop).smul hU)

set_option linter.unusedSectionVars false in
theorem abstractContactRadialCoordinateScaleRelation
    (i : I) (s r : ℝ)
    (z : ChartPhase (m+1)) :
    abstractContactRadialCoordinateMap A i s (contactInputRadiusScale r z)=
      contactOutputRadiusScale r (abstractContactRadialCoordinateMap A i s z) := by
  apply Prod.ext
  · rfl
  · change (r*z.2 0) • abstractContactAngularUnit A i s z.1
      (fun i=>if i.succ=0 then r*z.2 i.succ else z.2 i.succ)=
      r • (z.2 0 • abstractContactAngularUnit A i s z.1 (fun i=>z.2 i.succ))
    simp [smul_smul]

theorem abstractContactRadialCoordinateJacobian
    (i : I) (s : ℝ) (hs : s*s=1)
    (z : ChartPhase (m+1)) (hq : z.1∈(A.chart i).target) (r : ℝ) (hr : 0<r) :
    let B := abstractContactRadialCoordinateMap A i s
    phaseLinearMatrix (fderiv ℝ B (contactInputRadiusScale r z))=
      contactRadialRowScale (m+1) r*phaseLinearMatrix (fderiv ℝ B z)*
        contactRadialColumnScale (Sum.inr 0) r := by
  let B := abstractContactRadialCoordinateMap A i s
  let I := contactInputRadiusScale (m:=m) r
  let J := contactInputRadiusScale (m:=m) r⁻¹
  let R := contactOutputRadiusScale (n:=m+1) r
  have hB := (abstractContactRadialCoordinateMapSmooth A i s hs z hq).differentiableAt (by simp)
  have hBI := (abstractContactRadialCoordinateMapSmooth A i s hs (I z) hq).differentiableAt (by simp)
  have h1 := hBI.hasFDerivAt.comp z I.hasFDerivAt
  have h2 := R.hasFDerivAt.comp z hB.hasFDerivAt
  have hEq : B ∘ I=R ∘ B := funext (abstractContactRadialCoordinateScaleRelation A i s r)
  rw [hEq] at h1
  have h := h1.unique h2
  have hJ : I.comp J=ContinuousLinearMap.id ℝ _ := by
    apply ContinuousLinearMap.ext
    intro w
    exact contactInputRadiusScaleInverse r hr.ne' w
  have hcomp := congrArg (fun A : ChartPhase (m+1)→L[ℝ]ChartPhase (m+1)=>A.comp J) h
  change ((fderiv ℝ B (I z)).comp I).comp J=(R.comp (fderiv ℝ B z)).comp J at hcomp
  rw [ContinuousLinearMap.comp_assoc,hJ,ContinuousLinearMap.comp_id] at hcomp
  change phaseLinearMatrix (fderiv ℝ B (I z))=
    contactRadialRowScale (m+1) r*phaseLinearMatrix (fderiv ℝ B z)*contactRadialColumnScale (Sum.inr 0) r
  rw [hcomp,phaseLinearMatrixComposition,phaseLinearMatrixComposition]
  unfold R J
  rw [contactOutputRadiusScaleMatrix,contactInputRadiusScaleMatrix]

end
end HomogeneousRanders
