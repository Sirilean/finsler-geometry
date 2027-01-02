import HomogeneousRanders.ActualUniversalCoverLifts

/-! Homeomorphisms of base spaces lift between simply connected covers.
    In particular the actual deck group acts freely and transitively
    on each genuine fibre. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Topology
open scoped ContinuousMap

section HomeomorphismLift
variable {E X E' X' : Type*} [TopologicalSpace E] [TopologicalSpace X]
  [TopologicalSpace E'] [TopologicalSpace X']
  [SimplyConnectedSpace E] [SimplyConnectedSpace E']
  {p : E → X} {q : E' → X'} (hp : IsCoveringMap p) (hq : IsCoveringMap q)
  (hE : ActualLocalPathBasis E) (hE' : ActualLocalPathBasis E')
  (D : X ≃ₜ X') (a : E) (b : E') (hab : q b=D (p a))

def actualUniversalLiftForward : E → E' :=
  actualBasedCoverLift hq ⟨D ∘ p,D.continuous.comp hp.continuous⟩ a
    ⟨b,mem_singleton_iff.mpr hab⟩

def actualUniversalLiftBackward : E' → E :=
  actualBasedCoverLift hp ⟨D.symm ∘ q,D.symm.continuous.comp hq.continuous⟩ b
    ⟨a,mem_singleton_iff.mpr (by change p a = D.symm (q b); rw [hab,D.symm_apply_apply])⟩

omit [SimplyConnectedSpace E'] in
theorem actualUniversalLiftForwardOver (x : E) :
    q (actualUniversalLiftForward hp hq D a b hab x)=D (p x) :=
  actualBasedCoverLiftOver _ _ _ _ x

omit [SimplyConnectedSpace E] in
theorem actualUniversalLiftBackwardOver (x : E') :
    p (actualUniversalLiftBackward hp hq D a b hab x)=D.symm (q x) :=
  actualBasedCoverLiftOver _ _ _ _ x

omit [SimplyConnectedSpace E'] in
theorem actualUniversalLiftForwardBase :
    actualUniversalLiftForward hp hq D a b hab a=b :=
  actualBasedCoverLiftAtBase _ _ _ _

omit [SimplyConnectedSpace E] in
theorem actualUniversalLiftBackwardBase :
    actualUniversalLiftBackward hp hq D a b hab b=a :=
  actualBasedCoverLiftAtBase _ _ _ _

include hE in
omit [SimplyConnectedSpace E'] in
theorem actualUniversalLiftForwardContinuous :
    Continuous (actualUniversalLiftForward hp hq D a b hab) :=
  actualBasedCoverLiftContinuous _ _ _ _ hE

include hE' in
omit [SimplyConnectedSpace E] in
theorem actualUniversalLiftBackwardContinuous :
    Continuous (actualUniversalLiftBackward hp hq D a b hab) :=
  actualBasedCoverLiftContinuous _ _ _ _ hE'

def actualUniversalCoverHomeomorph : E ≃ₜ E' := by
  let U := actualUniversalLiftForward hp hq D a b hab
  let V := actualUniversalLiftBackward hp hq D a b hab
  have hU := actualUniversalLiftForwardContinuous hp hq hE D a b hab
  have hV := actualUniversalLiftBackwardContinuous hp hq hE' D a b hab
  have hVU : V ∘ U=id := by
    refine actualCoverLiftUnique hp (hV.comp hU) continuous_id ?_ a ?_
    · intro x
      change p (V (U x))=p x
      unfold U V; rw [actualUniversalLiftBackwardOver hp hq D a b hab,actualUniversalLiftForwardOver hp hq D a b hab,D.symm_apply_apply]
    · change V (U a)=a
      unfold U V; rw [actualUniversalLiftForwardBase,actualUniversalLiftBackwardBase]
  have hUV : U ∘ V=id := by
    refine actualCoverLiftUnique hq (hU.comp hV) continuous_id ?_ b ?_
    · intro x
      change q (U (V x))=q x
      unfold U V; rw [actualUniversalLiftForwardOver hp hq D a b hab,actualUniversalLiftBackwardOver hp hq D a b hab,D.apply_symm_apply]
    · change U (V b)=b
      unfold U V; rw [actualUniversalLiftBackwardBase,actualUniversalLiftForwardBase]
  exact
    { toFun := U
      invFun := V
      left_inv := fun x => congrFun hVU x
      right_inv := fun x => congrFun hUV x
      continuous_toFun := hU
      continuous_invFun := hV }

theorem actualUniversalCoverHomeomorphOver (x : E) :
    q (actualUniversalCoverHomeomorph hp hq hE hE' D a b hab x)=D (p x) :=
  actualUniversalLiftForwardOver hp hq D a b hab x

theorem actualUniversalCoverHomeomorphBase :
    actualUniversalCoverHomeomorph hp hq hE hE' D a b hab a=b :=
  actualUniversalLiftForwardBase hp hq D a b hab

end HomeomorphismLift

section Deck
variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
  {p : E → X}

def ActualDeck (p : E → X) := {D : E ≃ₜ E // ∀ x,p (D x)=p x}

omit [TopologicalSpace X] in
theorem actualDeckInverse (D : ActualDeck p) (x : E) :
    p (D.val.symm x)=p x := by
  have h := D.property (D.val.symm x)
  simpa using h.symm

def actualDeckIdentity : ActualDeck p := ⟨Homeomorph.refl E,fun _ => rfl⟩

def actualDeckCompose (D T : ActualDeck p) : ActualDeck p :=
  ⟨T.val.trans D.val,fun x => (D.property (T.val x)).trans (T.property x)⟩

def actualDeckSymm (D : ActualDeck p) : ActualDeck p :=
  ⟨D.val.symm,actualDeckInverse D⟩

theorem actualDeckEvaluationInjective [PathConnectedSpace E]
    (hp : IsCoveringMap p) (a : E) :
    Injective (fun D : ActualDeck p => D.val a) := by
  intro D T h
  apply Subtype.ext
  apply Homeomorph.ext
  intro x
  exact congrFun (actualCoverLiftUnique hp D.val.continuous T.val.continuous
    (fun y => (D.property y).trans (T.property y).symm) a h) x

theorem actualDeckActsFreely [PathConnectedSpace E] (hp : IsCoveringMap p)
    (D : ActualDeck p) (a : E) (h : D.val a=a) :
    D=actualDeckIdentity := actualDeckEvaluationInjective hp a h

theorem actualDeckFiberTransitive [SimplyConnectedSpace E]
    (hp : IsCoveringMap p) (hE : ActualLocalPathBasis E)
    (a b : E) (h : p b=p a) : ∃! D : ActualDeck p,D.val a=b := by
  let U := actualUniversalCoverHomeomorph hp hp hE hE (Homeomorph.refl X) a b h
  let D : ActualDeck p := ⟨U,actualUniversalCoverHomeomorphOver hp hp hE hE _ a b h⟩
  have hD : D.val a=b := actualUniversalCoverHomeomorphBase hp hp hE hE _ a b h
  exact ⟨D,hD,fun T hT => actualDeckEvaluationInjective hp a (hT.trans hD.symm)⟩

theorem actualDeckFinite [CompactSpace E] [T2Space X] [PathConnectedSpace E]
    (hp : IsCoveringMap p) (hLocal : IsLocalHomeomorph p) (a : E) :
    Finite (ActualDeck p) := by
  have hF := compactLocalHomeomorphFiberFinite hLocal (p a)
  letI : Finite (CoverFiber p (p a)) := hF.to_subtype
  let e : ActualDeck p → CoverFiber p (p a) :=
    fun D => ⟨D.val a,mem_singleton_iff.mpr (D.property a)⟩
  exact Finite.of_injective e (fun D T h => actualDeckEvaluationInjective hp a
    (congrArg Subtype.val h))

end Deck

end
end HomogeneousRanders
