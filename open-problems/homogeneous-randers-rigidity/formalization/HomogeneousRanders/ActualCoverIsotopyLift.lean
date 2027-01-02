import HomogeneousRanders.ActualFiniteOrbitCovering

/-! A genuine continuously parameterized base isotopy lifts as one
map of the simply connected parameter-product. Its conjugated lifts
agree at time zero, hence the whole lifted isotopy centralizes decks.
This makes no claim that an arbitrary isolated base homeomorphism
has a centralizing lift. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Topology
open scoped ContinuousMap

variable {E X P : Type*} [TopologicalSpace E] [TopologicalSpace X]
  [TopologicalSpace P] [SimplyConnectedSpace E] [SimplyConnectedSpace (P×E)]
  {p : E → X} (hp : IsCoveringMap p)
  (H : P → X ≃ₜ X) (hH : Continuous (fun z : P×X => H z.1 z.2))
  (s₀ : P) (h₀ : H s₀=Homeomorph.refl X) (a : E)

def actualCoverIsotopyBaseMap : C(P×E,X) :=
  ⟨fun z => H z.1 (p z.2),
    hH.comp (continuous_fst.prodMk (hp.continuous.comp continuous_snd))⟩

def actualCoverIsotopyLift : P×E → E :=
  actualBasedCoverLift hp (actualCoverIsotopyBaseMap hp H hH) (s₀,a)
    ⟨a,mem_singleton_iff.mpr (by change p a=H s₀ (p a); rw [h₀]; rfl)⟩

omit [SimplyConnectedSpace E] in
theorem actualCoverIsotopyLiftContinuous (hPE : ActualLocalPathBasis (P×E)) :
    Continuous (actualCoverIsotopyLift hp H hH s₀ h₀ a) :=
  actualBasedCoverLiftContinuous _ _ _ _ hPE

omit [SimplyConnectedSpace E] in
theorem actualCoverIsotopyOver (z : P×E) :
    p (actualCoverIsotopyLift hp H hH s₀ h₀ a z)=H z.1 (p z.2) :=
  actualBasedCoverLiftOver _ _ _ _ z

theorem actualCoverIsotopyInitial (hPE : ActualLocalPathBasis (P×E)) (x : E) :
    actualCoverIsotopyLift hp H hH s₀ h₀ a (s₀,x)=x := by
  let L := actualCoverIsotopyLift hp H hH s₀ h₀ a
  have hL := actualCoverIsotopyLiftContinuous hp H hH s₀ h₀ a hPE
  have h := actualCoverLiftUnique hp
    (hL.comp (continuous_const.prodMk continuous_id)) continuous_id
    (fun x => by simpa only [h₀,Homeomorph.refl_apply] using actualCoverIsotopyOver hp H hH s₀ h₀ a (s₀,x))
    a (actualBasedCoverLiftAtBase _ _ _ _)
  exact congrFun h x

theorem actualCoverIsotopyCommutes (hPE : ActualLocalPathBasis (P×E))
    (D : ActualDeck p) (s : P) (x : E) :
    actualCoverIsotopyLift hp H hH s₀ h₀ a (s,D.val x)=
      D.val (actualCoverIsotopyLift hp H hH s₀ h₀ a (s,x)) := by
  let L := actualCoverIsotopyLift hp H hH s₀ h₀ a
  have hL := actualCoverIsotopyLiftContinuous hp H hH s₀ h₀ a hPE
  have h := actualCoverLiftUnique hp
    (hL.comp (continuous_fst.prodMk (D.val.continuous.comp continuous_snd)))
    (D.val.continuous.comp hL)
    (fun z => by
      change p (L (z.1,D.val z.2))=p (D.val (L z))
      unfold L
      rw [D.property,actualCoverIsotopyOver hp H hH s₀ h₀ a,actualCoverIsotopyOver hp H hH s₀ h₀ a]
      exact congrArg (H z.1) (D.property z.2))
    (s₀,a) (by simp only [Function.comp_apply,actualCoverIsotopyInitial hp H hH s₀ h₀ a hPE])
  exact congrFun h (s,x)

def actualCoverIsotopyHomeomorph (_hPE : ActualLocalPathBasis (P×E))
    (hE : ActualLocalPathBasis E) (s : P) : E ≃ₜ E :=
  actualUniversalCoverHomeomorph hp hp hE hE (H s) a
    (actualCoverIsotopyLift hp H hH s₀ h₀ a (s,a))
    (actualCoverIsotopyOver hp H hH s₀ h₀ a (s,a))

theorem actualCoverIsotopyHomeomorphEq (hPE : ActualLocalPathBasis (P×E))
    (hE : ActualLocalPathBasis E) (s : P) (x : E) :
    actualCoverIsotopyHomeomorph hp H hH s₀ h₀ a hPE hE s x =
      actualCoverIsotopyLift hp H hH s₀ h₀ a (s,x) := by
  let U := actualCoverIsotopyHomeomorph hp H hH s₀ h₀ a hPE hE s
  let L := actualCoverIsotopyLift hp H hH s₀ h₀ a
  have hL := actualCoverIsotopyLiftContinuous hp H hH s₀ h₀ a hPE
  have h := actualCoverLiftUnique hp U.continuous
    (hL.comp (continuous_const.prodMk continuous_id))
    (fun y => (actualUniversalCoverHomeomorphOver _ _ _ _ _ _ _ _ y).trans
      (actualCoverIsotopyOver hp H hH s₀ h₀ a (s,y)).symm)
    a (actualUniversalCoverHomeomorphBase _ _ _ _ _ _ _ _)
  exact congrFun h x

theorem actualCoverIsotopyHomeomorphCommutes (hPE : ActualLocalPathBasis (P×E))
    (hE : ActualLocalPathBasis E) (s : P) (D : ActualDeck p) (x : E) :
    actualCoverIsotopyHomeomorph hp H hH s₀ h₀ a hPE hE s (D.val x)=
      D.val (actualCoverIsotopyHomeomorph hp H hH s₀ h₀ a hPE hE s x) := by
  rw [actualCoverIsotopyHomeomorphEq,actualCoverIsotopyHomeomorphEq]
  exact actualCoverIsotopyCommutes hp H hH s₀ h₀ a hPE D s x

end
end HomogeneousRanders
