import HomogeneousRanders.ActualRadialLiftLengthBound

/-! A continuous lift in a nonconjugate nonzero exponential chart
is differentiable whenever the target curve is. The inverse is
the actual inverse-function theorem for the endpoint tangent
projection; the already-proved radial estimate therefore
applies to genuine local path lifts. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology Set

theorem actualNonconjugateProjectedExpDerivativeEquiv {n : ℕ}
    {F : SphereMetric (Fin (n+1))} {hAtlas : HasAtlas (ι:=Fin (n+1)) n}
    (P : ActualUnitFlowFamily F hAtlas) (x : Vec (Fin (n+1))) (hx : OnSphere x)
    (v : collapseTangentSubmodule x) (hv : v.val≠0)
    (hNC : ¬ConjugateAt n F
      (fun t=>(P.flow (x,(F.F x v.val)⁻¹ • v.val) t).1) (F.F x v.val)) :
    let y := (actualRadialExp P x hx v).val
    let hy : OnSphere y := (actualRadialExp P x hx v).property
    let Q := actualBoundaryProjection y hy
    let g := fun w=>Q (actualRadialExp P x hx w).val
    ∃ D : collapseTangentSubmodule x≃L[ℝ]collapseTangentSubmodule y,
      HasStrictFDerivAt g (D:collapseTangentSubmodule x→L[ℝ]collapseTangentSubmodule y) v := by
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
  have hi : Function.Injective D := by
    intro u w huw
    have htU := actualRadialExpDerivativeTangent P x hx v u hv
    have htW := actualRadialExpDerivativeTangent P x hx v w hv
    let D' := fderiv ℝ (fun w=>(E w).val) v
    have hU : Q (D' u)=⟨D' u,htU⟩ := actualBoundaryProjectionInclusion y hy ⟨D' u,htU⟩
    have hW : Q (D' w)=⟨D' w,htW⟩ := actualBoundaryProjectionInclusion y hy ⟨D' w,htW⟩
    rw [hD] at huw
    change Q (D' u)=Q (D' w) at huw
    rw [hU,hW] at huw
    exact actualRadialExpDerivativeNoConjugate P x hx v hv hNC (congrArg Subtype.val huw)
  have hs := actualTangentInjectiveSurjective hAtlas x y hx hy D hi
  let B := (LinearEquiv.ofBijective D.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv
  exact ⟨B,hg.hasStrictFDerivAt (by norm_num)⟩

theorem actualNonconjugateLiftDifferentiable {n : ℕ}
    {F : SphereMetric (Fin (n+1))} {hAtlas : HasAtlas (ι:=Fin (n+1)) n}
    (P : ActualUnitFlowFamily F hAtlas) (x : Vec (Fin (n+1))) (hx : OnSphere x)
    (l : ℝ→collapseTangentSubmodule x) (c : ℝ→Vec (Fin (n+1))) (t : ℝ)
    (hl : ContinuousAt l t) (hc : DifferentiableAt ℝ c t)
    (hv : (l t).val≠0)
    (hNC : ¬ConjugateAt n F
      (fun r=>(P.flow (x,(F.F x (l t).val)⁻¹ • (l t).val) r).1) (F.F x (l t).val))
    (hEq : (fun s=>(actualRadialExp P x hx (l s)).val)=ᶠ[nhds t] c) :
    DifferentiableAt ℝ l t := by
  let v := l t
  let y := (actualRadialExp P x hx v).val
  have hy : OnSphere y := (actualRadialExp P x hx v).property
  let Q := actualBoundaryProjection y hy
  let g := fun w=>Q (actualRadialExp P x hx w).val
  obtain ⟨D,hd⟩ := actualNonconjugateProjectedExpDerivativeEquiv P x hx v hv hNC
  let e := hd.toOpenPartialHomeomorph g
  have hsrc : v∈e.source := hd.mem_toOpenPartialHomeomorph_source
  have hinv := hd.to_localInverse
  have hqc : DifferentiableAt ℝ (fun s=>Q (c s)) t := Q.differentiableAt.comp t hc
  have h0 : Q (c t)=g v := by
    rw [←hEq.eq_of_nhds]
  have hi : DifferentiableAt ℝ (fun z=>e.symm z) (g v) := hinv.differentiableAt
  rw [←h0] at hi
  have hh := hi.comp t hqc
  have he : (fun s=>e.symm (Q (c s)))=ᶠ[nhds t] l := by
    filter_upwards [hl.eventually (e.open_source.mem_nhds hsrc),hEq] with s hs hEq'
    rw [←hEq']
    exact e.left_inv hs
  exact hh.congr_of_eventuallyEq he.symm

theorem actualNonconjugateLiftLength {n : ℕ}
    {F : SphereMetric (Fin (n+1))} {hAtlas : HasAtlas (ι:=Fin (n+1)) n}
    (P : ActualUnitFlowFamily F hAtlas) (x : Vec (Fin (n+1))) (hx : OnSphere x)
    (l : ℝ→collapseTangentSubmodule x) (c : ℝ→Vec (Fin (n+1))) (t : ℝ)
    (hl : ContinuousAt l t) (hc : DifferentiableAt ℝ c t)
    (hv : (l t).val≠0)
    (hNC : ¬ConjugateAt n F
      (fun r=>(P.flow (x,(F.F x (l t).val)⁻¹ • (l t).val) r).1) (F.F x (l t).val))
    (hEq : (fun s=>(actualRadialExp P x hx (l s)).val)=ᶠ[nhds t] c) :
    DifferentiableAt ℝ (fun s=>F.F x (l s).val) t ∧
      deriv (fun s=>F.F x (l s).val) t≤F.F (c t) (deriv c t) := by
  have hd := actualNonconjugateLiftDifferentiable P x hx l c t hl hc hv hNC hEq
  obtain ⟨hR,hB⟩ := actualLiftForwardLengthDerivative P x hx l c t (l t)
    (deriv l t) rfl hv hd.hasDerivAt hEq
  exact ⟨hR.differentiableAt,by rw [hR.deriv];exact hB⟩

end
end HomogeneousRanders
