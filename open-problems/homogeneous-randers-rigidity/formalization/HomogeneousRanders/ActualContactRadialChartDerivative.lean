import HomogeneousRanders.ActualContactRadialChart

/-! The radius-coordinate change on the actual phase chart is
linear in the base and radial slot. Differentiating that exact
homogeneity relation yields the row/column factors used by the
proved contact density. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set
open scoped ContDiff BigOperators

theorem contactChartRadiusJointSmooth {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q v : Vec (Fin n))
    (hq : q∈C.U) (hv : v≠0) :
    ContDiffAt ℝ ∞ (fun z : ChartPhase n=>contactChartRadius F C z.1 z.2) (q,v) :=
  (actualContactRadiusSmooth F (actualContactChartWrite C (q,v))
    (actualContactChartWriteSlit C q v hq hv)).comp (q,v) (actualContactChartWriteSmooth C q v hq)

theorem contactAngularUnitSmooth {ι : Type*} [Fintype ι] {m : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι (m+1)) (s : ℝ) (hs : s*s=1)
    (q : Vec (Fin (m+1))) (u : Vec (Fin m)) (hq : q∈C.U) :
    ContDiffAt ℝ ∞ (fun z : Vec (Fin (m+1))×Vec (Fin m)=>contactAngularUnit F C s z.1 z.2) (q,u) := by
  let w := actualStereoX s u
  have hwn : w≠0 := by
    intro h
    have hw := actualStereoXUnit s hs u
    change OnSphere w at hw
    rw [h] at hw
    simp [OnSphere,dot] at hw
  have hmap : ContDiffAt ℝ ∞ (fun z : Vec (Fin (m+1))×Vec (Fin m)=>(z.1,actualStereoX s z.2)) (q,u) :=
    contDiffAt_fst.prodMk ((actualStereoXSmooth s).contDiffAt.comp (q,u) contDiffAt_snd)
  have hR := (contactChartRadiusJointSmooth F C q w hq hwn).comp (q,u) hmap
  exact (hR.inv (contactChartRadiusPositive F C q w hq hwn).ne').smul
    ((actualStereoXSmooth s).contDiffAt.comp (q,u) contDiffAt_snd)

theorem contactRadialCoordinateMapSmooth {ι : Type*} [Fintype ι] {m : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι (m+1)) (s : ℝ) (hs : s*s=1)
    (z : ChartPhase (m+1)) (hq : z.1∈C.U) :
    ContDiffAt ℝ ∞ (contactRadialCoordinateMap F C s) z := by
  have ht : ContDiffAt ℝ ∞ (fun z : ChartPhase (m+1)=>(z.1,fun i : Fin m=>z.2 i.succ)) z := by
    fun_prop
  have hU := (contactAngularUnitSmooth F C s hs z.1 (fun i=>z.2 i.succ) hq).comp z ht
  exact contDiffAt_fst.prodMk ((show ContDiffAt ℝ ∞ (fun z : ChartPhase (m+1)=>z.2 0) z by fun_prop).smul hU)

def contactInputRadiusScale {m : ℕ} (r : ℝ) : ChartPhase (m+1)→L[ℝ]ChartPhase (m+1) :=
  ({toFun:=fun z=>(z.1,fun i=>if i=0 then r*z.2 i else z.2 i)
    map_add':=by
      intro a b
      apply Prod.ext
      · rfl
      · funext i;by_cases hi : i=0 <;> simp [hi,mul_add]
    map_smul':=by
      intro c a
      apply Prod.ext
      · rfl
      · funext i;by_cases hi : i=0 <;> simp [hi,smul_eq_mul,mul_left_comm]
    } : ChartPhase (m+1)→ₗ[ℝ]ChartPhase (m+1)).toContinuousLinearMap

def contactOutputRadiusScale {n : ℕ} (r : ℝ) : ChartPhase n→L[ℝ]ChartPhase n :=
  ((ContinuousLinearMap.fst ℝ _ _).prod (r • ContinuousLinearMap.snd ℝ _ _))

theorem contactInputRadiusScaleInverse {m : ℕ} (r : ℝ) (hr : r≠0)
    (z : ChartPhase (m+1)) :
    contactInputRadiusScale r (contactInputRadiusScale r⁻¹ z)=z := by
  apply Prod.ext
  · rfl
  · funext i
    change (if i=0 then r*(if i=0 then r⁻¹*z.2 i else z.2 i)
      else (if i=0 then r⁻¹*z.2 i else z.2 i))=z.2 i
    by_cases h : i=0 <;> simp [h,hr]

theorem contactRadialCoordinateScaleRelation {ι : Type*} [Fintype ι] {m : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι (m+1)) (s r : ℝ)
    (z : ChartPhase (m+1)) :
    contactRadialCoordinateMap F C s (contactInputRadiusScale r z)=
      contactOutputRadiusScale r (contactRadialCoordinateMap F C s z) := by
  apply Prod.ext
  · rfl
  · change (r*z.2 0) • contactAngularUnit F C s z.1
      (fun i=>if i.succ=0 then r*z.2 i.succ else z.2 i.succ)=
      r • (z.2 0 • contactAngularUnit F C s z.1 (fun i=>z.2 i.succ))
    simp [smul_smul]

theorem phaseLinearMatrixComposition {n : ℕ}
    (A B : ChartPhase n→L[ℝ]ChartPhase n) :
    phaseLinearMatrix (A.comp B)=phaseLinearMatrix A*phaseLinearMatrix B := by
  ext i j
  change phaseComponent (A (B (phaseBasis j))) i=_
  rw [phaseComponentLinearExpansion]
  rfl

theorem contactInputRadiusScaleMatrix {m : ℕ} (r : ℝ) :
    phaseLinearMatrix (contactInputRadiusScale r⁻¹ : ChartPhase (m+1)→L[ℝ]ChartPhase (m+1))=
      contactRadialColumnScale (Sum.inr (0:Fin (m+1))) r := by
  ext i j
  cases i <;> cases j <;>
    simp [phaseLinearMatrix,phaseBasis,phaseComponent,contactInputRadiusScale,
      contactRadialColumnScale,Matrix.diagonal_apply,localBasis]
  all_goals split_ifs <;> simp_all

theorem contactOutputRadiusScaleMatrix {n : ℕ} (r : ℝ) :
    phaseLinearMatrix (contactOutputRadiusScale r : ChartPhase n→L[ℝ]ChartPhase n)=
      contactRadialRowScale n r := by
  ext i j
  cases i <;> cases j <;>
    simp [phaseLinearMatrix,phaseBasis,phaseComponent,contactOutputRadiusScale,
      contactRadialRowScale,Matrix.diagonal_apply,localBasis]

theorem contactRadialCoordinateJacobian {ι : Type*} [Fintype ι] {m : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι (m+1)) (s : ℝ) (hs : s*s=1)
    (z : ChartPhase (m+1)) (hq : z.1∈C.U) (r : ℝ) (hr : 0<r) :
    let B := contactRadialCoordinateMap F C s
    phaseLinearMatrix (fderiv ℝ B (contactInputRadiusScale r z))=
      contactRadialRowScale (m+1) r*phaseLinearMatrix (fderiv ℝ B z)*
        contactRadialColumnScale (Sum.inr 0) r := by
  let B := contactRadialCoordinateMap F C s
  let I := contactInputRadiusScale (m:=m) r
  let J := contactInputRadiusScale (m:=m) r⁻¹
  let R := contactOutputRadiusScale (n:=m+1) r
  have hB := (contactRadialCoordinateMapSmooth F C s hs z hq).differentiableAt (by simp)
  have hBI := (contactRadialCoordinateMapSmooth F C s hs (I z) hq).differentiableAt (by simp)
  have h1 := hBI.hasFDerivAt.comp z I.hasFDerivAt
  have h2 := R.hasFDerivAt.comp z hB.hasFDerivAt
  have hEq : B ∘ I=R ∘ B := funext (contactRadialCoordinateScaleRelation F C s r)
  rw [hEq] at h1
  have h := h1.unique h2
  have hJ : I.comp J=ContinuousLinearMap.id ℝ _ := by
    apply ContinuousLinearMap.ext; intro w
    exact contactInputRadiusScaleInverse r hr.ne' w
  have hcomp := congrArg (fun A : ChartPhase (m+1)→L[ℝ]ChartPhase (m+1)=>A.comp J) h
  dsimp only at hcomp
  rw [ContinuousLinearMap.comp_assoc,hJ,ContinuousLinearMap.comp_id] at hcomp
  dsimp only [I,J,R,B] at hcomp ⊢
  rw [hcomp,phaseLinearMatrixComposition,phaseLinearMatrixComposition,
    contactOutputRadiusScaleMatrix,contactInputRadiusScaleMatrix]

end
end HomogeneousRanders
