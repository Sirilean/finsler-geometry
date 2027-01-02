import HomogeneousRanders.AbstractActualRoundIsometryTransport
import HomogeneousRanders.ActualQuotientIsometryLift

/-! Every true original atlas isometry gives a genuine sphere
diffeomorphism and metric isometry after the smooth standard-model
identification. Local ambient extensions are obtained from the
actual pulled sphere charts, and the compact sphere permits a
global smooth extension without imposing linearity on the map. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I) (D : AbstractRoundAtlasDiffeomorphism A)
  (P : AbstractAtlasIsometry A)
local notation "V" => Vec (Fin (n+1))
local notation "F" => abstractActualRoundSphereMetric A D

def abstractActualRoundConjugateIsometry : RoundSphereType n≃ₜ RoundSphereType n :=
  (D.base.symm.trans P.base).trans D.base

theorem abstractActualRoundAnyIsometryLocal (x : RoundSphereType n) :
    ∃ H : V→V,ContDiffAt ℝ ∞ H x.val ∧
      (∀ᶠ y : V in nhds x.val,∀ hy : OnSphere y,
        H y=(abstractActualRoundConjugateIsometry A D P ⟨y,hy⟩).val) ∧
      ∀ v,Tangent x.val v→(F).F (H x.val) (fderiv ℝ H x.val v)=(F).F x.val v := by
  let U := abstractActualRoundConjugateIsometry A D P
  let m := D.base.symm x
  let y := U x
  obtain ⟨i,s,hs,q,hq,hX⟩ := abstractRoundPulledChartCover A D x
  obtain ⟨j,t,ht,r,hr,hY⟩ := abstractRoundPulledChartCover A D y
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
  have hyq : C.Y x.val=q := by rw [←hX,C.leftInverse q hq]
  have hYC : ContDiffAt ℝ ∞ C.Y x.val :=
    C.smoothY.contDiffAt (C.YdomainOpen.mem_nhds (C.imageInYdomain ⟨q,hq,hX⟩))
  have hEX : ContDiffAt ℝ ∞ E.X r := E.smoothX.contDiffAt (E.openU.mem_nhds hr)
  let H := E.X∘f∘C.Y
  have hH : ContDiffAt ℝ ∞ H x.val := by
    have hfY : ContDiffAt ℝ ∞ (f∘C.Y) x.val :=
      (by rw [hyq];exact hf : ContDiffAt ℝ ∞ f (C.Y x.val)).comp x.val hYC
    exact (by rw [Function.comp_apply,hyq,hfr];exact hEX :
      ContDiffAt ℝ ∞ E.X ((f∘C.Y) x.val)).comp x.val hfY
  have hnearC : ∀ᶠ z in nhds x.val,z∈C.Ydomain := C.YdomainOpen.mem_nhds (C.imageInYdomain ⟨q,hq,hX⟩)
  have hnearY : ∀ᶠ z in nhds x.val,C.Y z∈C.U := hYC.continuousAt.eventually (by rw [hyq];exact C.openU.mem_nhds hq)
  have hnearE : ∀ᶠ z in nhds x.val,f (C.Y z)∈E.U := by
    have hc : ContinuousAt (fun z : V=>f (C.Y z)) x.val :=
      ContinuousAt.comp (g:=f) (f:=C.Y) (by rw [hyq];exact hf.continuousAt) hYC.continuousAt
    have htarget : ∀ᶠ z in nhds (f (C.Y x.val)),z∈E.U := by
      rw [hyq,hfr];exact E.openU.mem_nhds hr
    exact hc.eventually htarget
  have hnearA := hYC.continuousAt.eventually (by rw [hyq];exact abstractIsometryCoordinateNear A P.base i j q hq.1 hj)
  have hEq : ∀ᶠ z : V in nhds x.val,∀ hz : OnSphere z,H z=(U ⟨z,hz⟩).val := by
    filter_upwards [hnearC,hnearY,hnearE,hnearA] with z hz hzc hze hza
    intro hunit
    have hzImage : z∈C.X '' C.U := by
      change z∈abstractRoundPulledX A D i s '' abstractRoundPulledDomain A D i s
      rw [abstractRoundPulledImage A D i s hs];exact ⟨hz,hunit⟩
    have hId : (D.base ((A.chart i).symm (C.Y z)))=⟨z,hunit⟩ := by
      apply Subtype.ext
      rw [←abstractRoundPulledXFormula A D i s hs (C.Y z) hzc]
      exact C.rightInverse z hzImage
    change abstractRoundPulledX A D j t (f (C.Y z))=(D.base (P.base (D.base.symm ⟨z,hunit⟩))).val
    rw [abstractRoundPulledXFormula A D j t ht _ hze]
    unfold f abstractIsometryCoordinateMap
    rw [Function.comp_apply,Function.comp_apply,(A.chart j).left_inv hza.2,←hId,D.base.symm_apply_apply]
  refine ⟨H,hH,hEq,?_⟩
  intro v hv
  obtain ⟨w,hw,_⟩ := C.tangentBijective q hq v (by rw [hX];exact hv)
  have hYv : fderiv ℝ C.Y x.val v=w := by
    rw [←hX,←hw,chartDifferentialLeftInverse C q w hq]
  have hDer : fderiv ℝ H x.val v=fderiv ℝ E.X r (fderiv ℝ f q w) := by
    -- Direct chain rule with the actual first composed derivative.
    have hf' : HasFDerivAt f (fderiv ℝ f q) (C.Y x.val) := by
      rw [hyq];exact (hf.differentiableAt (by simp)).hasFDerivAt
    have h1 := hf'.comp x.val (hYC.differentiableAt (by simp)).hasFDerivAt
    have hE' : HasFDerivAt E.X (fderiv ℝ E.X r) ((f∘C.Y) x.val) := by
      rw [Function.comp_apply,hyq,hfr];exact (hEX.differentiableAt (by simp)).hasFDerivAt
    have h2 := (hE'.comp x.val h1).fderiv
    exact (congrArg (fun L : V→L[ℝ]V=>L v) h2).trans (by
      simp only [ContinuousLinearMap.comp_apply,hYv])
  have hHx : H x.val=E.X r := by unfold H;rw [Function.comp_apply,Function.comp_apply,hyq,hfr]
  rw [hHx,hDer]
  change (F).F (abstractRoundPulledX A D j t r)
    (fderiv ℝ (abstractRoundPulledX A D j t) r (fderiv ℝ f q w))=_
  rw [abstractRoundPulledGauge A D j t ht r _ hr,←hX,←hw]
  change _=(F).F (abstractRoundPulledX A D i s q) (fderiv ℝ (abstractRoundPulledX A D i s) q w)
  rw [abstractRoundPulledGauge A D i s hs q w hq]
  have he := P.normPreserving i j q w hq.1 hj
  rwa [show abstractIsometryCoordinateMap A P.base i j=f from rfl,hfr] at he

theorem abstractActualRoundAnyIsometryExtension :
    ∃ H : V→V,ContDiff ℝ ∞ H ∧
      (∀ x : RoundSphereType n,H x.val=(abstractActualRoundConjugateIsometry A D P x).val) ∧
      ∀ (x : RoundSphereType n) v,Tangent x.val v→(F).F (H x.val) (fderiv ℝ H x.val v)=(F).F x.val v := by
  classical
  let U := abstractActualRoundConjugateIsometry A D P
  let K : Set V := {x | OnSphere x}
  let f := fun x : V=>if h : OnSphere x then (U ⟨x,h⟩).val else 0
  have hlocal : ∀ x∈K,∃ H : V→V,ContDiffAt ℝ ∞ H x ∧ ∀ᶠ y in nhds x,y∈K→f y=H y := by
    intro x hx
    obtain ⟨H,hH,hEq,hM⟩ := abstractActualRoundAnyIsometryLocal A D P ⟨x,hx⟩
    refine ⟨H,hH,?_⟩
    filter_upwards [hEq] with y hy
    intro h
    change OnSphere y at h
    rw [show f y=(U ⟨y,h⟩).val by unfold f; exact dif_pos h]
    exact (hy h).symm
  obtain ⟨H,hH,_,hEq⟩ := sphereRadialSmoothCompactExtension n f hlocal
  have he : ∀ x : RoundSphereType n,H x.val=(U x).val := by
    intro x
    simpa [f,x.property] using (hEq x.property).symm
  refine ⟨H,hH,he,?_⟩
  intro x v hv
  obtain ⟨L,hL,hLE,hLM⟩ := abstractActualRoundAnyIsometryLocal A D P x
  let γ := actualNavigationTangentCurve x.val v
  obtain ⟨h0,hd,hγ⟩ := actualNavigationTangentCurveSpec x.val v x.property hv
  change γ 0=x.val at h0
  change HasDerivAt γ v 0 at hd
  change ∀ t : ℝ,OnSphere (γ t) at hγ
  have hHγ := ((hH.differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hd)
  have hL' : DifferentiableAt ℝ L (γ 0) := by rw [h0];exact hL.differentiableAt (by simp)
  have hLγ := hL'.hasFDerivAt.comp_hasDerivAt 0 hd
  have hNear : (fun t=>H (γ t))=ᶠ[nhds 0](fun t=>L (γ t)) := by
    have hh : ∀ᶠ t in nhds (0:ℝ),∀ hz : OnSphere (γ t),L (γ t)=(U ⟨γ t,hz⟩).val := by
      have hLE' : ∀ᶠ z : V in nhds (γ 0),∀ hz : OnSphere z,L z=(U ⟨z,hz⟩).val := by
        rw [h0]; exact hLE
      exact hd.continuousAt.eventually hLE'
    filter_upwards [hh] with r hr
    exact (he ⟨γ r,hγ r⟩).trans (hr (hγ r)).symm
  have hdEq := (hHγ.congr_of_eventuallyEq hNear.symm).unique hLγ
  rw [h0] at hdEq
  have hLx : L x.val=(U x).val := hLE.self_of_nhds x.property
  rw [hdEq,he,←hLx]
  exact hLM v hv

theorem abstractActualRoundAnyIsometryDiffeomorphism :
    ∃ Q : SphereDiffeomorphism (Fin (n+1)),MetricIsometry F Q ∧
      ∀ x : RoundSphereType n,Q.f x.val=(abstractActualRoundConjugateIsometry A D P x).val := by
  obtain ⟨H,hH,hEq,hM⟩ := abstractActualRoundAnyIsometryExtension A D P
  let P' := abstractAtlasIsometryInverse A P
  obtain ⟨L,hL,hEq',hM'⟩ := abstractActualRoundAnyIsometryExtension A D P'
  let U := abstractActualRoundConjugateIsometry A D P
  have hInv : abstractActualRoundConjugateIsometry A D P'=U.symm := by
    ext x
    rfl
  rw [hInv] at hEq'
  let Q : SphereDiffeomorphism (Fin (n+1)) :=
    {f:=H,inv:=L,smoothF:=hH,smoothInv:=hL
     intoSphere:=fun x hx=>by rw [hEq ⟨x,hx⟩];exact (U ⟨x,hx⟩).property
     invIntoSphere:=fun x hx=>by rw [hEq' ⟨x,hx⟩];exact (U.symm ⟨x,hx⟩).property
     leftInverse:=fun x hx=>by rw [hEq ⟨x,hx⟩,hEq' (U ⟨x,hx⟩),U.symm_apply_apply]
     rightInverse:=fun x hx=>by rw [hEq' ⟨x,hx⟩,hEq (U.symm ⟨x,hx⟩),U.apply_symm_apply] }
  exact ⟨Q,fun x v hx hv=>hM ⟨x,hx⟩ v hv,hEq⟩

end
end HomogeneousRanders
