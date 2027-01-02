import HomogeneousRanders.AbstractActualRoundFlagTransport
import HomogeneousRanders.ActualSphereActionRoundRigidity

/-! Transfer of the original actual atlas isometries through the
genuine smooth equivalence to a standard linear sphere action.
The norm preservation follows from the chain rule in two actual
pulled charts; no linear invariance is assumed of the norm. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I) (D : AbstractRoundAtlasDiffeomorphism A)
local notation "V" => Vec (Fin (n+1))

theorem abstractActualRoundLinearIsometry (P : AbstractAtlasIsometry A) (R : V→L[ℝ]V)
    (hEq : ∀ x : M,(D.base (P.base x)).val=R (D.base x).val)
    (x y : V) (hx : OnSphere x) (hy : Tangent x y) :
    (abstractActualRoundSphereMetric A D).F (R x) (R y)=
      (abstractActualRoundSphereMetric A D).F x y := by
  let x₀ : RoundSphereType n := ⟨x,hx⟩
  let m := D.base.symm x₀
  let x₁ := D.base (P.base m)
  have hX1 : x₁.val=R x := by
    unfold x₁ m;rw [hEq,D.base.apply_symm_apply]
  obtain ⟨i,s,hs,q,hq,hX⟩ := abstractRoundPulledChartCover A D x₀
  obtain ⟨j,t,ht,r,hr,hY⟩ := abstractRoundPulledChartCover A D x₁
  let C := abstractRoundPulledSphereChart A D i s hs
  let E := abstractRoundPulledSphereChart A D j t ht
  let f := abstractIsometryCoordinateMap A P.base i j
  have hbase : (A.chart i).symm q=m := by
    apply D.base.injective
    apply Subtype.ext
    rw [←abstractRoundPulledXFormula A D i s hs q hq]
    unfold m
    rw [D.base.apply_symm_apply]
    exact hX
  have hbase' : (A.chart j).symm r=P.base m := by
    apply D.base.injective
    apply Subtype.ext
    rw [←abstractRoundPulledXFormula A D j t ht r hr]
    exact hY
  have hj : P.base ((A.chart i).symm q)∈(A.chart j).source := by
    rw [hbase,←hbase'];exact (A.chart j).map_target hr.1
  have hfr : f q=r := by
    unfold f abstractIsometryCoordinateMap
    rw [Function.comp_apply,Function.comp_apply,hbase,←hbase',(A.chart j).right_inv hr.1]
  have hf : ContDiffAt ℝ ∞ f q := P.smoothF i j q hq.1 hj
  obtain ⟨w,hw,_⟩ := C.tangentBijective q hq y (by rw [hX];exact hy)
  have hnear : ∀ᶠ p in nhds q,p∈C.U ∧ f p∈E.U := by
    have hNearE : ∀ᶠ z in nhds (f q),z∈E.U := by
      rw [hfr];exact E.openU.mem_nhds hr
    filter_upwards [C.openU.mem_nhds hq,hf.continuousAt.eventually hNearE] with p hp hfp
    exact ⟨hp,hfp⟩
  have he : E.X∘f=ᶠ[nhds q] R∘C.X := by
    filter_upwards [hnear,abstractIsometryCoordinateNear A P.base i j q hq.1 hj] with p hp hOverlap
    change abstractRoundPulledX A D j t (f p)=R (abstractRoundPulledX A D i s p)
    rw [abstractRoundPulledXFormula A D j t ht (f p) hp.2,
      abstractRoundPulledXFormula A D i s hs p hp.1]
    have hfj : P.base ((A.chart i).symm p)∈(A.chart j).source := hOverlap.2
    unfold f abstractIsometryCoordinateMap
    rw [Function.comp_apply,Function.comp_apply,(A.chart j).left_inv hfj,hEq]
  have hCsm := C.smoothX.contDiffAt (C.openU.mem_nhds hq)
  have hEsm := E.smoothX.contDiffAt (E.openU.mem_nhds hr)
  have hEAt : ContDiffAt ℝ ∞ E.X (f q) := by rw [hfr];exact hEsm
  have h1 := (((hEAt.differentiableAt (by simp)).hasFDerivAt).comp q
    (hf.differentiableAt (by simp)).hasFDerivAt).fderiv
  have h2 := (R.hasFDerivAt.comp q (hCsm.differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [he.fderiv_eq,h2,hfr] at h1
  have hder := congrArg (fun L : Vec (Fin n)→L[ℝ]V=>L w) h1
  change R (fderiv ℝ C.X q w)=(fderiv ℝ E.X r) (fderiv ℝ f q w) at hder
  rw [hw] at hder
  rw [←hX1,←hY,hder]
  change (abstractActualRoundSphereMetric A D).F (abstractRoundPulledX A D j t r)
    (fderiv ℝ (abstractRoundPulledX A D j t) r (fderiv ℝ f q w))=_
  rw [abstractRoundPulledGauge A D j t ht r (fderiv ℝ f q w) hr]
  have hX' : abstractRoundPulledX A D i s q=x := hX
  have hw' : fderiv ℝ (abstractRoundPulledX A D i s) q w=y := hw
  rw [←hX',←hw',abstractRoundPulledGauge A D i s hs q w hq]
  have h := P.normPreserving i j q w hq.1 hj
  change A.norm j (f q) (fderiv ℝ f q w)=A.norm i q w at h
  rw [hfr] at h
  exact h

theorem abstractActualRoundLinearActionInvariant {G : Type*}
    (σ : G→AbstractAtlasIsometry A) (R : G→V→L[ℝ]V)
    (hEq : ∀ g : G,∀ x : M,(D.base ((σ g).base x)).val=R g (D.base x).val) :
    ∀ g : G,∀ x y : V,OnSphere x→Tangent x y→
      (abstractActualRoundSphereMetric A D).F (R g x) (R g y)=
        (abstractActualRoundSphereMetric A D).F x y :=
  fun g x y hx hy=>abstractActualRoundLinearIsometry A D (σ g) (R g) (hEq g) x y hx hy

end
end HomogeneousRanders
