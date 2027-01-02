import HomogeneousRanders.ActualSphereActionLocalSmoothExtension
import HomogeneousRanders.ActualSphereActionStandardConjugacy
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Actual smooth radial coordinates away from the zero tangent
vector. The known absence of conjugacy implies the true projected
radial derivative is invertible. The resulting local inverse is
obtained from the smooth inverse-function theorem. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology Set

theorem actualSphereActionRadialSmooth {n:ℕ} {F:SphereMetric (Fin (n+1))}
    {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (x:Vec (Fin (n+1))) (hx:OnSphere x)
    (v:collapseTangentSubmodule x) (hv:v.val≠0):
    ContDiffAt ℝ ∞ (fun v=>(actualRadialExp P x hx v).val) v:=by
  let I:=(collapseTangentSubmodule x).subtype.toContinuousLinearMap
  let r:=fun u:collapseTangentSubmodule x=>F.F x u.val
  let y:=fun u:collapseTangentSubmodule x=>(r u)⁻¹ • u.val
  have hr:0<r v:=F.positive _ _ hx v.property hv
  have hR:ContDiffAt ℝ ∞ r v:=(actualNormFibreSmooth F x v.val hx v.property hv).comp v I.contDiff.contDiffAt
  have hY:ContDiffAt ℝ ∞ y v:=(hR.inv hr.ne').smul I.contDiff.contDiffAt
  have hP:=actualSphereActionJointSmoothFlowAt P.A P.smoothA P.compactA P.flow P.initial P.solution (r v) (x,y v)
  have hC:=hP.comp v (hR.prodMk (contDiffAt_const.prodMk hY))
  have hh:=contDiffAt_fst.comp v hC
  have he:(fun u:collapseTangentSubmodule x=>(P.flow (x,y u) (r u)).1)=ᶠ[nhds v]
      (fun u=>(actualRadialExp P x hx u).val):=by
    filter_upwards [I.continuous.continuousAt.eventually_ne hv] with u hu
    have hne : u≠0 := fun he=>hu (by rw [he];rfl)
    simp [actualRadialExp,actualBoundaryRadialFlowEndpoint,hne,boundaryNormalize,r,y]
  exact hh.congr_of_eventuallyEq he.symm

def ActualUniformShortNonconjugate {n:ℕ} (F:SphereMetric (Fin (n+1))):Prop:=
  ∃ T>0,∀ γ,UnitGeodesic n F γ→∀ t,0<t→t<T→¬ConjugateAt n F γ t

theorem actualConstantShortNonconjugate {n:ℕ} (hn:2≤n) (F:SphereMetric (Fin (n+1)))
    (hK:ConstantFlag n F 1):ActualUniformShortNonconjugate F:=
  ⟨Real.pi,Real.pi_pos,fun γ hγ=>(actualConstantFirstConjugatePi hn F hK γ hγ).2.2⟩

theorem actualHomogeneousScalarShortNonconjugate {n:ℕ} (hn:3≤n) (F:SphereMetric (Fin (n+1)))
    (hH:Homogeneous F) (hflag:ScalarFlag n F):ActualUniformShortNonconjugate F:=by
  let x:=localBasis (0:Fin (n+1))
  have hx:OnSphere x:=actualCoordinateBasisSphere _
  obtain ⟨T,z,hT,hz,hzn,_,hEnd⟩:=actualCommonFirstTimeGoal n hn F hflag x hx
  refine ⟨T,hT,?_⟩
  intro γ hγ t ht htT
  obtain ⟨D,hD,hDx⟩:=hH (γ 0) x (hγ.2.1 0).1 hx
  let δ:=fun s=>D.f (γ s)
  have hδ:=actualArbitraryIsometryUnitGeodesic F D hD γ hγ
  have hδ0:δ 0=x:=hDx
  have hFirst:FirstConjugateAt n F γ T:=
    (actualArbitraryIsometryFirstConjugateIff F hflag.1 D hD γ hγ T).mp (hEnd δ hδ hδ0).1
  exact hFirst.2.2 t ht htT

theorem actualSphereActionNonzeroRadialCenter {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F)
    (y:RoundSphereType n):
    ∃ x:RoundSphereType n,∃ v:collapseTangentSubmodule x.val,
      v.val≠0 ∧ actualRadialExp P x.val x.property v=y ∧
      ¬ConjugateAt n F (fun t=>(P.flow (x.val,(F.F x.val v.val)⁻¹ • v.val) t).1) (F.F x.val v.val):=by
  obtain ⟨T,hT,hShort⟩:=hShort
  let r:=T/2
  have hr:0<r:=by unfold r;linarith
  have hrT:r<T:=by unfold r;linarith
  let u:=Classical.choice (boundaryIndicatrixNonempty (by omega:1≤n) F hAtlas y.val y.property)
  let z:=(y.val,u.val)
  have hz:z∈finslerUnitTangentLocus F:=⟨y.property,u.property.1,u.property.2⟩
  let z0:=P.flow z (-r)
  have hz0:=P.unitInvariant z hz (-r)
  let x:RoundSphereType n:=⟨z0.1,hz0.1⟩
  let v:collapseTangentSubmodule x.val:=⟨r • z0.2,tangentScaled _ _ _ hz0.2.1⟩
  have hzn:z0.2≠0:=by intro h;have H:=hz0.2.2;rw [h,F.zero _ hz0.1] at H;norm_num at H
  have hv:v.val≠0:=smul_ne_zero hr.ne' hzn
  have hvr:F.F x.val v.val=r:=by
    change F.F z0.1 (r • z0.2)=r
    rw [F.posHomogeneous _ _ _ hz0.1 hz0.2.1 hr,hz0.2.2,mul_one]
  have hN:(F.F x.val v.val)⁻¹ • v.val=z0.2:=by
    rw [hvr]
    change r⁻¹ • (r • z0.2)=_
    rw [smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  obtain ⟨L,hL⟩:=P.smoothA.lipschitzWith_of_hasCompactSupport P.compactA (by simp)
  have hflow:P.flow z0 r=z:=by
    unfold z0
    rw [←actualAutonomousGlobalFlowLaw P.A L hL P.flow P.initial P.solution z (-r) r,neg_add_cancel,P.initial]
  refine ⟨x,v,hv,?_,?_⟩
  · apply Subtype.ext
    unfold actualRadialExp
    rw [actualBoundaryRadialFlowEndpointPositive F x.val x.property 1 P.flow P.unitInvariant v (by rwa [hvr]),one_mul]
    change (P.flow (x.val,(F.F x.val v.val)⁻¹ • v.val) (F.F x.val v.val)).1=y.val
    rw [hN,hvr]
    exact congrArg Prod.fst hflow
  · rw [hN,hvr]
    exact hShort _ (P.geodesic z0 hz0).1 r hr hrT

theorem actualSphereActionProjectedRadialInverseNear {n:ℕ}
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (x:RoundSphereType n)
    (v:collapseTangentSubmodule x.val) (hv:v.val≠0)
    (hNC:¬ConjugateAt n F (fun t=>(P.flow (x.val,(F.F x.val v.val)⁻¹ • v.val) t).1) (F.F x.val v.val)):
    let y:=actualRadialExp P x.val x.property v
    ∃ g:collapseTangentSubmodule y.val→collapseTangentSubmodule x.val,
      (∀ᶠ w in 𝓝 0, ContDiffAt ℝ ∞ g w) ∧ g 0=v ∧
      ∀ᶠ z in nhds y,actualRadialExp P x.val x.property (g (actualBoundaryProjection y.val y.property z.val))=z:=by
  let E:=actualRadialExp P x.val x.property
  let y:=E v
  let Q:=actualBoundaryProjection y.val y.property
  let q:=fun w=>Q (E w).val
  have hE:=actualSphereActionRadialSmooth P x.val x.property v hv
  have hq:ContDiffAt ℝ ∞ q v:=Q.contDiff.contDiffAt.comp v hE
  let D:=fderiv ℝ q v
  have hD:D=Q.comp (fderiv ℝ (fun w=>(E w).val) v):=
    (Q.hasFDerivAt.comp v (hE.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hI:Function.Injective D:=by
    intro u w huw
    have htU:=actualRadialExpDerivativeTangent P x.val x.property v u hv
    have htW:=actualRadialExpDerivativeTangent P x.val x.property v w hv
    let D':=fderiv ℝ (fun w=>(E w).val) v
    have hU:Q (D' u)=⟨D' u,htU⟩:=actualBoundaryProjectionInclusion y.val y.property ⟨D' u,htU⟩
    have hW:Q (D' w)=⟨D' w,htW⟩:=actualBoundaryProjectionInclusion y.val y.property ⟨D' w,htW⟩
    rw [hD] at huw
    change Q (D' u)=Q (D' w) at huw
    rw [hU,hW] at huw
    exact actualRadialExpDerivativeNoConjugate P x.val x.property v hv hNC (congrArg Subtype.val huw)
  have hS:=actualTangentInjectiveSurjective hAtlas x.val y.val x.property y.property D hI
  let B:=(LinearEquiv.ofBijective D.toLinearMap ⟨hI,hS⟩).toContinuousLinearEquiv
  have hd:HasFDerivAt q (B : collapseTangentSubmodule x.val →L[ℝ] collapseTangentSubmodule y.val) v:=(hq.differentiableAt (by simp)).hasFDerivAt
  let g:=hq.localInverse hd (by simp)
  have hg:ContDiffAt ℝ ∞ g (q v):=hq.to_localInverse hd (by simp)
  have hg0:g (q v)=v:=hq.localInverse_apply_image hd (by simp)
  have hq0:q v=0:=actualBoundaryProjectionBaseZero y.val y.property
  have hs : ∀ᶠ u in 𝓝 v, ContDiffAt ℝ ∞ q u := by
    filter_upwards [(collapseTangentSubmodule x.val).subtype.toContinuousLinearMap.continuous.continuousAt.eventually_ne hv] with u hu
    exact Q.contDiff.contDiffAt.comp u (actualSphereActionRadialSmooth P x.val x.property u hu)
  have hgNear := actualInverseSmoothNear q v B hq hd hs
  change ∀ᶠ w in 𝓝 (q v), ContDiffAt ℝ ∞ g w at hgNear
  rw [hq0] at hg hg0 hgNear
  refine ⟨g,hgNear,hg0,?_⟩
  let E0:=hq.toOpenPartialHomeomorph q hd (by simp)
  have hR:∀ᶠ w in nhds (q v),q (g w)=w:=by
    filter_upwards [E0.open_target.mem_nhds (hq.image_mem_toOpenPartialHomeomorph_target hd (by simp))] with w hw
    exact E0.right_inv hw
  rw [hq0] at hR
  have hQ:Continuous fun z:RoundSphereType n=>Q z.val:=Q.continuous.comp continuous_subtype_val
  have hQ0:Q y.val=0:=hq0
  have hnear:∀ᶠ z in nhds y,q (g (Q z.val))=Q z.val:=
    (hQ.continuousAt (x:=y)).eventually (show ∀ᶠ w in 𝓝 (Q y.val),q (g w)=w by rw [hQ0];exact hR)
  have hHE:y∈actualBoundaryHemisphere y.val:=by change 0<dot y.val y.val;rw [show dot y.val y.val=1 from y.property];norm_num
  have hEc:ContinuousAt E v:=tendsto_subtype_rng.mpr hE.continuousAt
  have hgc:ContinuousAt g 0:=hg.continuousAt
  have hEgc:ContinuousAt (fun z:RoundSphereType n=>E (g (Q z.val))) y:=by
    have hgc' : ContinuousAt g (Q y.val) := by rw [hQ0];exact hgc
    have hEc' : ContinuousAt E (g (Q y.val)) := by rw [hQ0,hg0];exact hEc
    exact hEc'.comp (f:=fun z:RoundSphereType n=>g (Q z.val)) (hgc'.comp (f:=fun z:RoundSphereType n=>Q z.val) hQ.continuousAt)
  have hV:∀ᶠ z in nhds y,E (g (Q z.val))∈actualBoundaryHemisphere y.val:=
    hEgc.eventually (by simpa [hQ0,hg0] using (actualBoundaryHemisphereOpen y.val).mem_nhds hHE)
  filter_upwards [hnear,hV,(actualBoundaryHemisphereOpen y.val).mem_nhds hHE] with z hz hz1 hz2
  let H:=actualBoundaryHemisphereHomeo y.val y.property
  have he:H ⟨E (g (Q z.val)),hz1⟩=H ⟨z,hz2⟩:=Subtype.ext hz
  exact congrArg Subtype.val (H.injective he)

theorem actualSphereActionProjectedRadialLocalInverse {n:ℕ}
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (x:RoundSphereType n)
    (v:collapseTangentSubmodule x.val) (hv:v.val≠0)
    (hNC:¬ConjugateAt n F (fun t=>(P.flow (x.val,(F.F x.val v.val)⁻¹ • v.val) t).1) (F.F x.val v.val)):
    let y:=actualRadialExp P x.val x.property v
    ∃ g:collapseTangentSubmodule y.val→collapseTangentSubmodule x.val,
      ContDiffAt ℝ ∞ g 0 ∧ g 0=v ∧
      ∀ᶠ z in nhds y,actualRadialExp P x.val x.property (g (actualBoundaryProjection y.val y.property z.val))=z:=by
  obtain ⟨g,hg,hg0,hinv⟩ := actualSphereActionProjectedRadialInverseNear P x v hv hNC
  exact ⟨g,hg.self_of_nhds,hg0,hinv⟩

end
end HomogeneousRanders
