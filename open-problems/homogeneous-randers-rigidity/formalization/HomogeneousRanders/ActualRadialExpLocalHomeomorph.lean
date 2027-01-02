import HomogeneousRanders.ActualRadialExpNonconjugateInverse
import HomogeneousRanders.ActualGaugeAndHemisphere
import HomogeneousRanders.ActualBoundaryZeroExponential
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! The actual derivative into the target round tangent plane
is a linear equivalence at a nonconjugate nonzero initial
vector: the true atlas tangent maps identify both spaces
with Fin n coordinate vectors. The actual inverse function
theorem in the endpoint hemisphere yields a real local
homeomorphism of the radial exponential. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology Set

def actualChartTangentEquiv {n : ℕ} (C : SphereChart (Fin (n+1)) n)
    (q : Vec (Fin n)) (hq : q∈C.U) (x : Vec (Fin (n+1))) (hx : C.X q=x) :
    Vec (Fin n)≃ₗ[ℝ]collapseTangentSubmodule x := by
  let A : Vec (Fin n)→ₗ[ℝ]collapseTangentSubmodule x :=
    { toFun:=fun v=>⟨fderiv ℝ C.X q v,by rw [←hx];exact C.tangentImage q hq v⟩
      map_add':=by intro u v;apply Subtype.ext;exact map_add _ _ _
      map_smul':=by intro a v;apply Subtype.ext;exact map_smul _ _ _ }
  refine LinearEquiv.ofBijective A ⟨?_,?_⟩
  · intro u v he
    exact chartTangentInjective C q hq (congrArg Subtype.val he)
  · intro w
    have hw : Tangent (C.X q) w.val := by rw [hx];exact w.property
    obtain ⟨v,hv,_⟩ := C.tangentBijective q hq w.val hw
    exact ⟨v,Subtype.ext hv⟩

theorem actualTangentInjectiveSurjective {n : ℕ}
    (hAtlas : HasAtlas (ι:=Fin (n+1)) n)
    (x y : Vec (Fin (n+1))) (hx : OnSphere x) (hy : OnSphere y)
    (D : collapseTangentSubmodule x→L[ℝ]collapseTangentSubmodule y)
    (hi : Function.Injective D) : Function.Surjective D := by
  obtain ⟨C,q,hq,hxC⟩ := hAtlas x hx
  obtain ⟨B,p,hp,hyB⟩ := hAtlas y hy
  let e := actualChartTangentEquiv C q hq x hxC
  let f := actualChartTangentEquiv B p hp y hyB
  let L : Vec (Fin n)→ₗ[ℝ]Vec (Fin n) :=
    f.symm.toLinearMap.comp (D.toLinearMap.comp e.toLinearMap)
  have hL : Function.Injective L := f.symm.injective.comp (hi.comp e.injective)
  have hs : Function.Surjective L := (LinearMap.injective_iff_surjective).mp hL
  intro w
  obtain ⟨u,hu⟩ := hs (f.symm w)
  refine ⟨e u,?_⟩
  apply f.symm.injective
  exact hu

theorem actualRadialExpLocalNonconjugate {n : ℕ} {F : SphereMetric (Fin (n+1))}
    {hAtlas : HasAtlas (ι:=Fin (n+1)) n}
    (P : ActualUnitFlowFamily F hAtlas) (x : Vec (Fin (n+1))) (hx : OnSphere x)
    (v : collapseTangentSubmodule x) (hv : v.val≠0)
    (hNC : ¬ConjugateAt n F
      (fun t=>(P.flow (x,(F.F x v.val)⁻¹ • v.val) t).1) (F.F x v.val)) :
    ∃ U : Set (collapseTangentSubmodule x), v∈U ∧ IsOpen U ∧
      IsOpenEmbedding (U.restrict (actualRadialExp P x hx)) := by
  let E := actualRadialExp P x hx
  let y := (E v).val
  have hy : OnSphere y := (E v).property
  let Q := actualBoundaryProjection y hy
  let g := fun w=>Q (E w).val
  have hE := actualRadialExpSmoothAwayZero P x hx v hv
  have hg : ContDiffAt ℝ 1 g v := Q.contDiff.contDiffAt.comp v hE
  let D := fderiv ℝ g v
  have hD : D=Q.comp (fderiv ℝ (fun w=>(E w).val) v) :=
    (Q.hasFDerivAt.comp v (hE.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hI : Function.Injective D := by
    intro u w huw
    have htU := actualRadialExpDerivativeTangent P x hx v u hv
    have htW := actualRadialExpDerivativeTangent P x hx v w hv
    let D' := fderiv ℝ (fun w=>(E w).val) v
    have hU : Q (D' u)=⟨D' u,htU⟩ :=
      actualBoundaryProjectionInclusion y hy ⟨D' u,htU⟩
    have hW : Q (D' w)=⟨D' w,htW⟩ :=
      actualBoundaryProjectionInclusion y hy ⟨D' w,htW⟩
    rw [hD] at huw
    change Q (D' u)=Q (D' w) at huw
    rw [hU,hW] at huw
    exact actualRadialExpDerivativeNoConjugate P x hx v hv hNC (congrArg Subtype.val huw)
  have hS := actualTangentInjectiveSurjective hAtlas x y hx hy D hI
  let B := (LinearEquiv.ofBijective D.toLinearMap ⟨hI,hS⟩).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt g (B:collapseTangentSubmodule x→L[ℝ]collapseTangentSubmodule y) v := by
    exact hg.hasStrictFDerivAt (by norm_num)
  let e := hd.toOpenPartialHomeomorph g
  have hev : v∈e.source := hd.mem_toOpenPartialHomeomorph_source
  let H := actualBoundaryHemisphere y
  have hH : E v∈H := by change 0<dot y y;rw [show dot y y=1 from hy];norm_num
  have hEc : ContinuousAt E v := by
    exact IsInducing.subtypeVal.continuousAt_iff.mpr hE.continuousAt
  have hN : E ⁻¹' H∈nhds v := hEc.eventually ((actualBoundaryHemisphereOpen y).mem_nhds hH)
  obtain ⟨U,hU,hUo,hUv⟩ := mem_nhds_iff.mp hN
  let W := U∩e.source
  have hWo : IsOpen W := hUo.inter e.open_source
  have hWv : v∈W := ⟨hUv,hev⟩
  have hWE : Set.MapsTo E W H := fun w hw=>hU hw.1
  have hproj : IsOpenEmbedding (W.restrict g) := by
    change IsOpenEmbedding fun w : W=>g w.val
    let inc : W→e.source := fun w=>⟨w.val,w.property.2⟩
    have hi : IsOpenEmbedding inc := by
      apply isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
      refine ⟨Continuous.subtype_mk continuous_subtype_val _,fun a b h=>Subtype.ext (congrArg (fun z : e.source => z.val) h),?_⟩
      intro A hA
      rw [isOpen_induced_iff] at hA
      obtain ⟨B,hB,hEq⟩ := hA
      have heq : inc '' A=(Subtype.val : e.source→_) ⁻¹' (B∩U) := by
        ext a
        constructor
        · rintro ⟨w,hw,rfl⟩
          exact ⟨by rwa [←hEq] at hw,w.property.1⟩
        · intro ha
          let w : W := ⟨a.val,ha.2,a.property⟩
          exact ⟨w,by rw [←hEq];exact ha.1,Subtype.ext rfl⟩
      rw [heq]
      exact (hB.inter hUo).preimage continuous_subtype_val
    exact e.isOpenEmbedding_restrict.comp hi
  let V := actualBoundaryProjectedBall y
  let h := actualBoundaryHemisphereHomeo y hy
  let j : W→V := fun w=>h ⟨E w.val,hWE w.property⟩
  have hj : IsOpenEmbedding j := by
    apply isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    refine ⟨Continuous.subtype_mk hproj.continuous _,
      fun u v huv=>hproj.injective (congrArg Subtype.val huv),?_⟩
    intro A hA
    have heq : j '' A=(Subtype.val : V→collapseTangentSubmodule y) ⁻¹' ((W.restrict g) '' A) := by
      ext b
      constructor
      · rintro ⟨w,hw,rfl⟩;exact ⟨w,hw,rfl⟩
      · rintro ⟨w,hw,hwb⟩;exact ⟨w,hw,Subtype.ext hwb⟩
    rw [heq]
    exact (hproj.isOpenMap _ hA).preimage continuous_subtype_val
  have hEo : IsOpenEmbedding (W.restrict E) := by
    have heq : W.restrict E=(Subtype.val : H→RoundSphereType n) ∘ h.symm ∘ j := by
      funext w
      change E w.val=(h.symm (h ⟨E w.val,hWE w.property⟩)).val
      rw [h.symm_apply_apply]
    rw [heq]
    exact (actualBoundaryHemisphereOpen y).isOpenEmbedding_subtypeVal.comp (h.symm.isOpenEmbedding.comp hj)
  exact ⟨W,hWv,hWo,hEo⟩

end
end HomogeneousRanders
