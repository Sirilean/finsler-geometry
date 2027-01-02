import HomogeneousRanders.ActualFiniteFreeQuotient

/-! Hausdorffness and actual covering of the compact finite orbit
quotient; the finite action is identified with the full deck group. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Topology
variable {E : Type*} [TopologicalSpace E] [T2Space E]

theorem actualFiniteOrbitQuotientT2
    (Γ : ActualHomeomorphGroup E) (hfin : Γ.carrier.Finite) :
    T2Space (ActualOrbitQuotient Γ) := by
  classical
  letI : Finite Γ.carrier := hfin.to_subtype
  refine ⟨?_⟩
  intro q r hqr
  obtain ⟨x,rfl⟩ := actualOrbitProjectionSurjective Γ q
  obtain ⟨y,rfl⟩ := actualOrbitProjectionSurjective Γ r
  let X := (fun g : E ≃ₜ E => g x) '' Γ.carrier
  let Y := (fun g : E ≃ₜ E => g y) '' Γ.carrier
  have hX : X.Finite := hfin.image _
  have hY : Y.Finite := hfin.image _
  have hXY : Disjoint X Y := by
    apply Set.disjoint_left.mpr
    rintro z ⟨g,hg,hgz⟩ ⟨h,hh,hhz⟩
    apply hqr
    have he : (g.trans h.symm) x=y := by
      change h.symm (g x)=y
      change g x=z at hgz
      change h y=z at hhz
      rw [hgz,←hhz,h.symm_apply_apply]
    exact (actualOrbitProjectionFiber Γ x y).mpr
      ⟨g.trans h.symm,Γ.product g hg _ (Γ.inverse h hh),he⟩
  obtain ⟨D,hD,hsep⟩ := (hX.union hY).t2_separation
  let V : Set E := ⋃ g : Γ.carrier,D (g.val x)
  let W : Set E := ⋃ g : Γ.carrier,D (g.val y)
  have hVo : IsOpen V := isOpen_iUnion (fun g => (hD (g.val x)).2)
  have hWo : IsOpen W := isOpen_iUnion (fun g => (hD (g.val y)).2)
  have hVW : Disjoint V W := by
    apply Set.disjoint_left.mpr
    intro z hz hw
    obtain ⟨g,hg⟩ := mem_iUnion.mp hz
    obtain ⟨h,hh⟩ := mem_iUnion.mp hw
    have hx : g.val x∈X := ⟨g.val,g.property,rfl⟩
    have hy : h.val y∈Y := ⟨h.val,h.property,rfl⟩
    have hn : g.val x≠h.val y := fun he =>
      Set.disjoint_left.mp hXY hx (he.symm ▸ hy)
    exact Set.disjoint_left.mp (hsep (Or.inl hx) (Or.inr hy) hn) hg hh
  let U : Set E := ⋂ g : Γ.carrier,g.val ⁻¹' V
  let T : Set E := ⋂ g : Γ.carrier,g.val ⁻¹' W
  have hUo : IsOpen U := isOpen_iInter_of_finite
    (fun g => hVo.preimage g.val.continuous)
  have hTo : IsOpen T := isOpen_iInter_of_finite
    (fun g => hWo.preimage g.val.continuous)
  have hxU : x∈U := mem_iInter.mpr (fun g => mem_iUnion.mpr ⟨g,(hD (g.val x)).1⟩)
  have hyT : y∈T := mem_iInter.mpr (fun g => mem_iUnion.mpr ⟨g,(hD (g.val y)).1⟩)
  refine ⟨actualOrbitProjection Γ '' U,actualOrbitProjection Γ '' T,
    actualOrbitProjectionOpen Γ U hUo,actualOrbitProjectionOpen Γ T hTo,
    ⟨x,hxU,rfl⟩,⟨y,hyT,rfl⟩,?_⟩
  apply Set.disjoint_left.mpr
  rintro z ⟨a,ha,haz⟩ ⟨b,hb,hbz⟩
  obtain ⟨g,hg,hab⟩ := (actualOrbitProjectionFiber Γ a b).mp (haz.trans hbz.symm)
  have hbV : b∈V := hab ▸ mem_iInter.mp ha ⟨g,hg⟩
  have hbW : b∈W := mem_iInter.mp hb ⟨Homeomorph.refl E,Γ.identity⟩
  exact Set.disjoint_left.mp hVW hbV hbW

theorem actualFiniteOrbitCovering [CompactSpace E]
    (Γ : ActualHomeomorphGroup E) (hfin : Γ.carrier.Finite)
    (hfree : ∀ g∈Γ.carrier,g≠Homeomorph.refl E → ∀ x,g x≠x) :
    IsCoveringMap (actualOrbitProjection Γ) := by
  letI := actualFiniteOrbitQuotientT2 Γ hfin
  exact compactLocalHomeomorphCovering (actualFiniteFreeOrbitLocalHomeomorph Γ hfin hfree)

theorem actualFiniteOrbitAllDeck [CompactSpace E] [PathConnectedSpace E]
    (Γ : ActualHomeomorphGroup E) (hfin : Γ.carrier.Finite)
    (hfree : ∀ g∈Γ.carrier,g≠Homeomorph.refl E → ∀ x,g x≠x)
    (x : E) (D : ActualDeck (actualOrbitProjection Γ)) : D.val∈Γ.carrier := by
  letI := actualFiniteOrbitQuotientT2 Γ hfin
  have hp := actualFiniteOrbitCovering Γ hfin hfree
  obtain ⟨g,hg,hgx⟩ := (actualOrbitProjectionFiber Γ x (D.val x)).mp (D.property x).symm
  let G : ActualDeck (actualOrbitProjection Γ) :=
    ⟨g,fun y => (actualOrbitProjectionFiber Γ y (g y)).mpr ⟨g,hg,rfl⟩ |>.symm⟩
  have hGD : G=D := actualDeckEvaluationInjective hp x hgx
  exact congrArg Subtype.val hGD ▸ hg

end
end HomogeneousRanders
