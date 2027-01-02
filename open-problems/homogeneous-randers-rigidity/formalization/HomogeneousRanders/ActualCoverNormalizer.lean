import HomogeneousRanders.ActualUniversalDeckGroup

/-! Normalizing the genuine deck group is equivalent to descending
    through its orbit fibres; this is a statement of actual topological
    quotient maps and not a replacement for metric descent. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function

variable {E X E' X' : Type*} [TopologicalSpace E] [TopologicalSpace X]
  [TopologicalSpace E'] [TopologicalSpace X']
  {p : E → X} {q : E' → X'}

def ActualDeckConjugating (p : E → X) (q : E' → X') (U : E ≃ₜ E') : Prop :=
  (∀ D : ActualDeck p, ∀ x, q (U (D.val x))=q (U x)) ∧
    (∀ T : ActualDeck q, ∀ y, p (U.symm (T.val y))=p (U.symm y))

theorem actualCoverLiftConjugatesDeck (U : E ≃ₜ E') (V : X ≃ₜ X')
    (h : ∀ x,q (U x)=V (p x)) :
    ActualDeckConjugating p q U := by
  have hi : ∀ y,p (U.symm y)=V.symm (q y) := by
    intro y
    apply V.injective
    rw [←h (U.symm y),U.apply_symm_apply,V.apply_symm_apply]
  constructor
  · intro D x
    rw [h,h,D.property]
  · intro T y
    rw [hi,hi,T.property]

def actualDeckConjugationEquiv (U : E ≃ₜ E')
    (h : ActualDeckConjugating p q U) :
    ActualDeck p ≃ ActualDeck q where
  toFun D := ⟨(U.symm.trans D.val).trans U,fun y => by
    change q (U (D.val (U.symm y)))=q y
    rw [h.1 D,U.apply_symm_apply]⟩
  invFun T := ⟨(U.trans T.val).trans U.symm,fun x => by
    change p (U.symm (T.val (U x)))=p x
    rw [h.2 T,U.symm_apply_apply]⟩
  left_inv D := by
    apply Subtype.ext
    ext x
    change U.symm (U (D.val (U.symm (U x))))=D.val x
    simp
  right_inv T := by
    apply Subtype.ext
    ext y
    change U (U.symm (T.val (U (U.symm y))))=T.val y
    simp

/-- The map of actual base quotients is defined by evaluation on one
    chosen fibre representative. The independence proof is explicit. -/
def actualDeckDescend (hp : Surjective p) (U : E → E') (x : X) : X' :=
  q (U (Classical.choose (hp x)))

omit [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace E'] [TopologicalSpace X'] in
theorem actualDeckDescendOver (hp : Surjective p) (U : E → E')
    (h : ∀ a b,p a=p b → q (U a)=q (U b)) (x : E) :
    actualDeckDescend (q:=q) hp U (p x)=q (U x) :=
  h _ x (Classical.choose_spec (hp (p x)))

theorem actualDeckDescendContinuous (hp : Surjective p) (hpo : IsOpenMap p)
    (U : E → E') (hU : Continuous U) (hq : Continuous q)
    (h : ∀ a b,p a=p b → q (U a)=q (U b)) :
    Continuous (actualDeckDescend (q:=q) hp U) := by
  rw [continuous_def]
  intro W hW
  have he : p '' ((q ∘ U) ⁻¹' W) =
      actualDeckDescend (q:=q) hp U ⁻¹' W := by
    ext x
    constructor
    · rintro ⟨a,ha,rfl⟩
      rw [mem_preimage,actualDeckDescendOver hp U h]
      exact ha
    · intro hx
      obtain ⟨a,rfl⟩ := hp x
      exact ⟨a,by simpa only [mem_preimage,actualDeckDescendOver hp U h] using hx,rfl⟩
  rw [←he]
  exact hpo _ (hW.preimage (hq.comp hU))

/-- The true fibre-orbit property comes from the based universal lift
    above; it is not independently imposed on the normalizer. -/
theorem actualDeckConjugatingFibers [SimplyConnectedSpace E] [SimplyConnectedSpace E']
    (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (hE : ActualLocalPathBasis E) (hE' : ActualLocalPathBasis E')
    (U : E ≃ₜ E') (h : ActualDeckConjugating p q U) :
    (∀ a b,p a=p b → q (U a)=q (U b)) ∧
      (∀ a b,q a=q b → p (U.symm a)=p (U.symm b)) := by
  constructor
  · intro a b hab
    obtain ⟨D,hD,_⟩ := actualDeckFiberTransitive hp hE a b hab.symm
    rw [←hD,h.1 D]
  · intro a b hab
    obtain ⟨D,hD,_⟩ := actualDeckFiberTransitive hq hE' a b hab.symm
    rw [←hD,h.2 D]

def actualNormalizerDescends [SimplyConnectedSpace E] [SimplyConnectedSpace E']
    (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (hps : Surjective p) (hqs : Surjective q)
    (hpo : IsOpenMap p) (hqo : IsOpenMap q)
    (hE : ActualLocalPathBasis E) (hE' : ActualLocalPathBasis E')
    (U : E ≃ₜ E') (h : ActualDeckConjugating p q U) : X ≃ₜ X' := by
  let hf := actualDeckConjugatingFibers hp hq hE hE' U h
  let V := actualDeckDescend (q:=q) hps U
  let W := actualDeckDescend (q:=p) hqs U.symm
  have hV := actualDeckDescendOver (q:=q) hps U hf.1
  have hW := actualDeckDescendOver (q:=p) hqs U.symm hf.2
  refine {
    toFun := V,invFun := W,left_inv := ?_,right_inv := ?_,
    continuous_toFun := actualDeckDescendContinuous hps hpo U U.continuous hq.continuous hf.1,
    continuous_invFun := actualDeckDescendContinuous hqs hqo U.symm U.symm.continuous hp.continuous hf.2}
  · intro x
    obtain ⟨a,rfl⟩ := hps x
    unfold W V; rw [hV,hW,U.symm_apply_apply]
  · intro y
    obtain ⟨a,rfl⟩ := hqs y
    unfold W V; rw [hW,hV,U.apply_symm_apply]

theorem actualNormalizerDescendsOver [SimplyConnectedSpace E] [SimplyConnectedSpace E']
    (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (hps : Surjective p) (hqs : Surjective q)
    (hpo : IsOpenMap p) (hqo : IsOpenMap q)
    (hE : ActualLocalPathBasis E) (hE' : ActualLocalPathBasis E')
    (U : E ≃ₜ E') (h : ActualDeckConjugating p q U) (a : E) :
    actualNormalizerDescends hp hq hps hqs hpo hqo hE hE' U h (p a)=q (U a) :=
  actualDeckDescendOver hps U (actualDeckConjugatingFibers hp hq hE hE' U h).1 a

end
end HomogeneousRanders
