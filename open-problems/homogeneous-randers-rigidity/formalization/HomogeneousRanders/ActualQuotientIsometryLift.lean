import HomogeneousRanders.ActualOrbitSmoothSheets
import HomogeneousRanders.ActualSmoothCompactExtension
import HomogeneousRanders.ActualCollapsedPolarDomain
import HomogeneousRanders.ActualNavigationIsometryGeometry

/-! A smooth local Finsler isometry of the actual quotient has an
actual sphere lift. Local smooth ambient representatives are obtained
from the quotient-sheet charts; a compact smooth extension yields
the exact ambient SphereDiffeomorphism interface of the original work. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
variable {n : ℕ}

theorem sphereRadialSmoothCompactExtension {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (n : ℕ) (f : Vec (Fin (n+1)) → G)
    (hl : ∀ x∈{x : Vec (Fin (n+1))|OnSphere x},∃ A : Vec (Fin (n+1))→G,
      ContDiffAt ℝ ∞ A x ∧ ∀ᶠ y in nhds x, OnSphere y→f y=A y) :
    ∃ A, ContDiff ℝ ∞ A ∧ HasCompactSupport A ∧ EqOn f A {x|OnSphere x} := by
  let ρ := fun y : Vec (Fin (n+1)) => (roundLength y)⁻¹ • y
  have hid : ∀ y,OnSphere y → ρ y=y := by
    intro y hy
    change dot y y=1 at hy
    simp [ρ,roundLength,hy]
  have hr : ∀ y, y≠0 → OnSphere (ρ y) ∧ ContDiffAt ℝ ∞ ρ y := by
    intro y hy
    have hp := roundLengthPositive y hy
    have hd : 0<dot y y := Real.sqrt_pos.mp hp
    have hs : ContDiffAt ℝ ∞ roundLength y := by
      unfold roundLength
      exact (by unfold dot; fun_prop : ContDiffAt ℝ ∞ (fun z : Vec (Fin (n+1)) => dot z z) y).sqrt hd.ne'
    exact ⟨normalizedRoundDirection y hy,(hs.inv hp.ne').smul contDiffAt_id⟩
  apply smoothCompactExtensionOfOpenLocal _ (actualCoordinateSphereCompact n) f
  intro x hx
  have hne : x≠0 := by
    intro he
    change dot x x=1 at hx
    rw [he] at hx
    simp [dot] at hx
  refine ⟨fun z=>f (ρ z),?_⟩
  filter_upwards [eventually_ne_nhds hne] with y hy
  obtain ⟨hρy,hρ⟩ := hr y hy
  obtain ⟨A,hA,hEq⟩ := hl (ρ y) hρy
  refine ⟨(hA.comp y hρ).congr_of_eventuallyEq ?_,fun h=>by rw [hid y h]⟩
  filter_upwards [hρ.continuousAt.eventually hEq, eventually_ne_nhds hy] with z hz hnz
  exact hz (hr z hnz).1

theorem actualOrbitSheetThrough
    (Γ : ActualHomeomorphGroup (RoundSphereType n))
    (hfin : Γ.carrier.Finite)
    (hfree : ∀ g∈Γ.carrier,g≠Homeomorph.refl (RoundSphereType n) → ∀ x,g x≠x)
    (x : RoundSphereType n) :
    ∃ S : ActualOrbitSheet Γ,∃ hx : actualOrbitProjection Γ x∈S.W,
      S.sectionMap ⟨actualOrbitProjection Γ x,hx⟩=x := by
  obtain ⟨e,he,heq⟩ := actualFiniteFreeOrbitLocalHomeomorph Γ hfin hfree x
  let S : ActualOrbitSheet Γ :=
    ⟨e.target,e.open_target,fun w=>e.symm w.val,
      e.continuousOn_invFun.comp_continuous continuous_subtype_val (fun w=>w.property),
      fun w=>by rw [heq];exact e.right_inv w.property⟩
  have hx : actualOrbitProjection Γ x∈S.W := by
    change actualOrbitProjection Γ x∈e.target
    rw [heq];exact e.map_source he
  refine ⟨S,hx,?_⟩
  change e.symm (actualOrbitProjection Γ x)=x
  rw [heq];exact e.left_inv he

/-- The intrinsic chart meaning of a smooth Finsler local isometry:
each pair of local sheets represents it by a smooth ambient map,
preserving the original tangent norm in those coordinates. This
condition is local, not a global lift hypothesis. -/
def ActualOrbitLocalIsometry
    (Γ Λ : ActualHomeomorphGroup (RoundSphereType n))
    (F G : SphereMetric (Fin (n+1)))
    (V : ActualSphereQuotient Γ→ActualSphereQuotient Λ) : Prop :=
  ∀ (S : ActualOrbitSheet Γ) (T : ActualOrbitSheet Λ)
    (q : S.W) (hq : V q.val∈T.W),
    ∃ A : Vec (Fin (n+1))→Vec (Fin (n+1)),
      ContDiffAt ℝ ∞ A (S.sectionMap q).val ∧
      (∀ᶠ z in nhds (S.sectionMap q).val,∀ hz : OnSphere z,
        ∀ _hS : (⟨z,hz⟩ : RoundSphereType n)∈range S.sectionMap,
        ∀ hT : V (actualOrbitProjection Γ ⟨z,hz⟩)∈T.W,
          A z=(T.sectionMap ⟨V (actualOrbitProjection Γ ⟨z,hz⟩),hT⟩).val) ∧
      (∀ v,Tangent (S.sectionMap q).val v →
        G.F (T.sectionMap ⟨V q.val,hq⟩).val
          (fderiv ℝ A (S.sectionMap q).val v)=F.F (S.sectionMap q).val v)

section Lift
variable (Γ Λ : ActualHomeomorphGroup (RoundSphereType n))
  (hfin : Γ.carrier.Finite) (hfin' : Λ.carrier.Finite)
  (hfree : ∀ g∈Γ.carrier,g≠Homeomorph.refl (RoundSphereType n) → ∀ x,g x≠x)
  (hfree' : ∀ g∈Λ.carrier,g≠Homeomorph.refl (RoundSphereType n) → ∀ x,g x≠x)
  (F G : SphereMetric (Fin (n+1)))
  (V : ActualSphereQuotient Γ ≃ₜ ActualSphereQuotient Λ)
  (hV : ActualOrbitLocalIsometry Γ Λ F G V)
  (U : RoundSphereType n ≃ₜ RoundSphereType n)
  (hU : ∀ x,actualOrbitProjection Λ (U x)=V (actualOrbitProjection Γ x))

/- The actual lift is locally a smooth ambient map around every
sphere point. Its derivative is isometric on the genuine tangent plane. -/
include hfin hfin' hfree hfree' hV hU in
theorem actualOrbitLiftLocalAmbient (x : RoundSphereType n) :
    ∃ A : Vec (Fin (n+1))→Vec (Fin (n+1)),
      ContDiffAt ℝ ∞ A x.val ∧
      (∀ᶠ z in nhds x.val,∀ hz : OnSphere z,A z=(U ⟨z,hz⟩).val) ∧
      (∀ v,Tangent x.val v→G.F (U x).val (fderiv ℝ A x.val v)=F.F x.val v) := by
  obtain ⟨S,hS,hSx⟩ := actualOrbitSheetThrough Γ hfin hfree x
  obtain ⟨T,hT,hTx⟩ := actualOrbitSheetThrough Λ hfin' hfree' (U x)
  have hq : V (actualOrbitProjection Γ x)∈T.W := by rw [←hU];exact hT
  obtain ⟨A,hA,hEq,hMetric⟩ := hV S T ⟨actualOrbitProjection Γ x,hS⟩ hq
  rw [hSx] at hA hEq hMetric
  have htq : (T.sectionMap ⟨V (actualOrbitProjection Γ x),hq⟩)=U x := by
    rw [←hTx]
    congr 1
    exact Subtype.ext (hU x).symm
  rw [htq] at hMetric
  let O := range S.sectionMap ∩ U ⁻¹' range T.sectionMap
  have hO : IsOpen O := (actualOrbitSheetOpenEmbedding Γ hfin hfree S).isOpen_range.inter
    ((actualOrbitSheetOpenEmbedding Λ hfin' hfree' T).isOpen_range.preimage U.continuous)
  have hxO : x∈O := ⟨⟨⟨_,hS⟩,hSx⟩,⟨⟨_,hT⟩,hTx⟩⟩
  obtain ⟨W,hWo,hWE⟩ := isOpen_induced_iff.mp hO
  have hxW : x.val∈W := by
    change x∈Subtype.val ⁻¹' W
    rwa [hWE]
  refine ⟨A,hA,?_,hMetric⟩
  filter_upwards [hEq,hWo.mem_nhds hxW] with z hzEq hzW
  intro hz
  let zS : RoundSphereType n := ⟨z,hz⟩
  have hzO : zS∈O := by
    rw [←hWE]
    exact hzW
  obtain ⟨w,hw⟩ := hzO.2
  have hwq : w.val=V (actualOrbitProjection Γ zS) := by
    rw [←T.over w,hw,hU]
  have hTz : V (actualOrbitProjection Γ zS)∈T.W := hwq ▸ w.property
  rw [hzEq hz hzO.1 hTz]
  have he : (⟨V (actualOrbitProjection Γ zS),hTz⟩ : T.W)=w :=
    Subtype.ext hwq.symm
  rw [he,hw]

include hfin hfin' hfree hfree' hV hU in
theorem actualOrbitLiftSmoothExtension :
    ∃ A : Vec (Fin (n+1))→Vec (Fin (n+1)),ContDiff ℝ ∞ A ∧
      (∀ x : RoundSphereType n,A x.val=(U x).val) ∧
      ∀ (x : RoundSphereType n) v,Tangent x.val v →
        G.F (A x.val) (fderiv ℝ A x.val v)=F.F x.val v := by
  classical
  let K : Set (Vec (Fin (n+1))) := {x | OnSphere x}
  let f : Vec (Fin (n+1))→Vec (Fin (n+1)) :=
    fun x=>if h : OnSphere x then (U ⟨x,h⟩).val else 0
  have hlocal : ∀ x∈K,∃ A : Vec (Fin (n+1))→Vec (Fin (n+1)),
      ContDiffAt ℝ ∞ A x ∧ ∀ᶠ y in nhds x,y∈K→f y=A y := by
    intro x hx
    obtain ⟨A,hA,hEq,hM⟩ := actualOrbitLiftLocalAmbient Γ Λ hfin hfin' hfree hfree' F G V hV U hU ⟨x,hx⟩
    refine ⟨A,hA,?_⟩
    filter_upwards [hEq] with y hy
    intro hyK
    rw [show f y=(U ⟨y,hyK⟩).val by exact dif_pos hyK]
    exact (hy hyK).symm
  obtain ⟨A,hA,_,hEq⟩ := sphereRadialSmoothCompactExtension n f hlocal
  have he : ∀ x : RoundSphereType n,A x.val=(U x).val := by
    intro x
    have h := (hEq x.property).symm
    simpa [f,x.property] using h
  refine ⟨A,hA,he,?_⟩
  intro x v hv
  obtain ⟨B,hB,hBE,hBM⟩ := actualOrbitLiftLocalAmbient Γ Λ hfin hfin' hfree hfree' F G V hV U hU x
  let γ := actualNavigationTangentCurve x.val v
  obtain ⟨h0,hd,hγ⟩ := actualNavigationTangentCurveSpec x.val v x.property hv
  change γ 0=x.val at h0
  have hc : ContinuousAt γ 0 := hd.continuousAt
  have hAγ := ((hA.differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hd)
  have hB' : DifferentiableAt ℝ B (γ 0) := by rw [h0];exact hB.differentiableAt (by simp)
  have hBγ := hB'.hasFDerivAt.comp_hasDerivAt 0 hd
  have hnear : (fun t=>A (γ t))=ᶠ[nhds 0](fun t=>B (γ t)) := by
    have hh : ∀ᶠ t in nhds (0:ℝ),∀ hz : OnSphere (γ t),B (γ t)=(U ⟨γ t,hz⟩).val := by
      have hlim : Tendsto γ (nhds 0) (nhds x.val) := h0 ▸ (show Tendsto γ (nhds 0) (nhds (γ 0)) from hc)
      exact hlim.eventually hBE
    filter_upwards [hh] with t ht
    exact (he ⟨γ t,hγ t⟩).trans (ht (hγ t)).symm
  have hD := (hAγ.congr_of_eventuallyEq hnear.symm).unique hBγ
  change fderiv ℝ A (γ 0) v = fderiv ℝ B (γ 0) v at hD
  rw [h0] at hD
  rw [he,hD]
  exact hBM v hv

end Lift
end
end HomogeneousRanders
