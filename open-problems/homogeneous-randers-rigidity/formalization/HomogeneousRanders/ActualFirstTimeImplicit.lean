import HomogeneousRanders.ActualFirstAngleRoot
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! The first conjugate time depends C1 on the actual initial
phase near each existing positive first root. Apply the ordinary
inverse function theorem to (angle(t,z),z). At the true pi root
the time derivative is exactly one. The first-root property of
the resulting local branch follows from the actual positive
crossing theorem, not an assumed smooth root selection. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology Set

theorem implicitScalarTimeAtUnitSpeed {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    (Θ : ℝ×E→ℝ) (hΘ : ContDiff ℝ 1 Θ) (T : ℝ) (z : E)
    (hD : HasDerivAt (fun t=>Θ (t,z)) 1 T) :
    ∃ τ : E→ℝ, ContDiffAt ℝ 1 τ z ∧ τ z=T ∧
      ∀ᶠ w in nhds z,Θ (τ w,w)=Θ (T,z) := by
  let H := fun p : ℝ×E=>(Θ p,p.2)
  have hs : ContDiffAt ℝ 1 H (T,z) :=
    hΘ.contDiffAt.prodMk contDiffAt_snd
  let D := fderiv ℝ H (T,z)
  have hd : HasFDerivAt H D (T,z) := (hs.differentiableAt (by norm_num)).hasFDerivAt
  have hsecond : ∀ p : ℝ×E,(D p).2=p.2 := by
    intro p
    have hd2 := (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp (T,z) hd
    have hh := hd2.unique (hasFDerivAt_snd (𝕜:=ℝ) (p:=(T,z)))
    exact congrArg (fun A : (ℝ×E)→L[ℝ]E=>A p) hh
  have hfirst : D (1,0)=(1,0) := by
    have hline : HasDerivAt (fun t : ℝ=>(t,z)) (1,0) T :=
      (hasDerivAt_id T).prodMk (hasDerivAt_const T z)
    have hh := (hd.comp_hasDerivAt T hline).unique (hD.prodMk (hasDerivAt_const T z))
    exact hh
  have hker : ∀ p : ℝ×E,D p=0 → p=0 := by
    intro p hp
    have hp2 : p.2=0 := by rw [←hsecond p,hp];rfl
    have he : p=p.1 • ((1:ℝ),(0:E)) := by ext <;> simp [hp2]
    have hp1 : p.1=0 := by
      have hh := congrArg Prod.fst hp
      rw [he,map_smul,hfirst] at hh
      simpa using hh
    exact Prod.ext hp1 hp2
  have hi : Function.Injective D := by
    intro p q hpq
    apply sub_eq_zero.mp
    exact hker (p-q) (by rw [map_sub,hpq,sub_self])
  have hsur : Function.Surjective D := (LinearMap.injective_iff_surjective (f:=D.toLinearMap)).mp hi
  let A := (LinearEquiv.ofBijective D.toLinearMap ⟨hi,hsur⟩).toContinuousLinearEquiv
  have hA : HasFDerivAt H (A:ℝ×E→L[ℝ]ℝ×E) (T,z) := hd
  let G := hs.toOpenPartialHomeomorph H hA (by norm_num)
  let inv := hs.localInverse hA (by norm_num)
  have hInv : ContDiffAt ℝ 1 inv (H (T,z)) := hs.to_localInverse hA (by norm_num)
  have hInv0 : inv (H (T,z))=(T,z) := hs.localInverse_apply_image hA (by norm_num)
  have ht : H (T,z)∈G.target := hs.image_mem_toOpenPartialHomeomorph_target hA (by norm_num)
  have hRest : (G : ℝ×E→ℝ×E)=H := hs.toOpenPartialHomeomorph_coe hA (by norm_num)
  let τ := fun w : E=>(inv (Θ (T,z),w)).1
  have hτ : ContDiffAt ℝ 1 τ z :=
    contDiffAt_fst.comp z (hInv.comp z (contDiffAt_const.prodMk contDiffAt_id))
  have hτ0 : τ z=T := congrArg Prod.fst hInv0
  refine ⟨τ,hτ,hτ0,?_⟩
  have hm : ∀ᶠ w in nhds z,(Θ (T,z),w)∈G.target :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually (G.open_target.mem_nhds ht)
  filter_upwards [hm] with w hw
  have he : H (inv (Θ (T,z),w))=(Θ (T,z),w) := by
    rw [←hRest]
    exact G.right_inv hw
  have hsnd : (inv (Θ (T,z),w)).2=w := congrArg Prod.snd he
  have he' : inv (Θ (T,z),w)=(τ w,w) := Prod.ext rfl hsnd
  rw [he'] at he;exact congrArg Prod.fst he

theorem actualFirstConjugateTimeLocal {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hflag : ScalarFlag n F) (hn : 2≤n)
    (P : ActualUnitFlowFamily F hflag.1) (z : Vec ι×Vec ι)
    (hz : z∈finslerUnitTangentLocus F) (T : ℝ)
    (hT : FirstConjugateAt n F (fun r=>(P.flow z r).1) T) :
    ∃ τ : (Vec ι×Vec ι)→ℝ, ContDiffAt ℝ 1 τ z ∧ τ z=T ∧
      ∀ᶠ w in nhds z,w∈finslerUnitTangentLocus F →
        FirstConjugateAt n F (fun r=>(P.flow w r).1) (τ w) := by
  let R := T+1
  have hR : 0<R := by unfold R;linarith [hT.1]
  obtain ⟨Θ,hΘ,hFam⟩ := actualScalarAngleFamilyOnWindow F hflag hn P R hR
  obtain ⟨θ,hθ0,hθ,hEq⟩ := hFam z hz
  have hπ := (actualFirstConjugateAnglePi F hflag hn _ (P.geodesic z hz).1 θ hθ0 hθ T).mp hT
  have hTR : T∈Ioo (-R) R := ⟨by unfold R;linarith [hT.1],by unfold R;linarith⟩
  have hΘT : Θ (T,z)=Real.pi := (hEq T hTR).trans hπ.2
  have hnear : (fun t=>Θ (t,z))=ᶠ[nhds T] θ := by
    filter_upwards [isOpen_Ioo.mem_nhds hTR] with t ht
    exact hEq t ht
  have hDθ := hθ T
  rw [hπ.2] at hDθ
  have hD : HasDerivAt (fun t=>Θ (t,z)) 1 T := by
    apply (show HasDerivAt θ 1 T by simpa [scalarJacobiAngleField] using hDθ).congr_of_eventuallyEq
    exact hnear
  obtain ⟨τ,hτ,hτ0,hτEq⟩ := implicitScalarTimeAtUnitSpeed Θ hΘ T z hD
  refine ⟨τ,hτ,hτ0,?_⟩
  have hp : ∀ᶠ w in nhds z,τ w∈Ioo 0 R := hτ.continuousAt.eventually
    (isOpen_Ioo.mem_nhds (by rw [hτ0];exact ⟨hT.1,hTR.2⟩))
  filter_upwards [hp,hτEq] with w hw hwe hwU
  obtain ⟨φ,hφ0,hφ,hφEq⟩ := hFam w hwU
  have hφπ : φ (τ w)=Real.pi := by
    rw [←hφEq (τ w) ⟨by linarith [hw.1,hR],hw.2⟩,hwe,hΘT]
  exact (actualFirstConjugateAnglePi F hflag hn _ (P.geodesic w hwU).1 φ hφ0 hφ _).mpr ⟨hw.1,hφπ⟩

end
end HomogeneousRanders
