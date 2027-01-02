import HomogeneousRanders.ActualUniversalQuotientSphereIsometry
import HomogeneousRanders.ActualQuotientSmoothDescent
import HomogeneousRanders.ActualNavigationParameterUnique

/-! Optional continuation: classification of genuine quotient local
isometries. No declaration in the frozen development is replaced. -/
namespace HomogeneousRanders
noncomputable section
open Set Function Topology
open scoped ContDiff
variable {n : ℕ}

def ActualQuotientIsometric (Γ Λ : ActualHomeomorphGroup (RoundSphereType n))
    (F G : SphereMetric (Fin (n+1))) : Prop :=
  ∃ V : ActualSphereQuotient Γ ≃ₜ ActualSphereQuotient Λ,
    ActualOrbitLocalIsometry Γ Λ F G V ∧ ActualOrbitLocalIsometry Λ Γ G F V.symm

def ActualDeckIntertwining (Γ Λ : ActualHomeomorphGroup (RoundSphereType n))
    (U : RoundSphereType n ≃ₜ RoundSphereType n) : Prop :=
  ∀ g : RoundSphereType n ≃ₜ RoundSphereType n,
    g∈Γ.carrier ↔ (U.symm.trans g).trans U∈Λ.carrier

theorem actualQuotientLiftDescendIff (hn : 2≤n)
    (Γ Λ : ActualHomeomorphGroup (RoundSphereType n))
    (hfin : Γ.carrier.Finite) (hfin' : Λ.carrier.Finite)
    (hfree : ∀ g∈Γ.carrier,g≠Homeomorph.refl (RoundSphereType n)→∀ x,g x≠x)
    (hfree' : ∀ g∈Λ.carrier,g≠Homeomorph.refl (RoundSphereType n)→∀ x,g x≠x)
    (F G : SphereMetric (Fin (n+1)))
    (hS : ActualSmoothSphereAction F Γ) (hS' : ActualSmoothSphereAction G Λ) :
    ActualQuotientIsometric Γ Λ F G ↔
      ∃ D : SphereDiffeomorphism (Fin (n+1)),ActualMetricIsometryBetween F G D ∧
        ActualDeckIntertwining Γ Λ (actualSphereDiffeomorphismHomeomorph D) := by
  constructor
  · rintro ⟨V,hV,hV'⟩
    let x := collapsedNorthPole n
    obtain ⟨y,hy⟩ := actualOrbitProjectionSurjective Λ (V (actualOrbitProjection Γ x))
    obtain ⟨U,_,_,hC,D,hD,hrep⟩ :=
      actualUniversalQuotientSphereIsometry hn Γ Λ hfin hfin' hfree hfree' F G V hV hV' x y hy
    have he : actualSphereDiffeomorphismHomeomorph D=U :=
      Homeomorph.ext (fun z=>Subtype.ext (hrep z).symm)
    exact ⟨D,hD,he.symm ▸ hC⟩
  · rintro ⟨D,hD,hC⟩
    letI := sphereCoordinateSimplyConnected n hn
    letI := actualCoordinateSphereCompactSpace n
    letI := actualFiniteOrbitQuotientT2 Γ hfin
    letI := actualFiniteOrbitQuotientT2 Λ hfin'
    let U := actualSphereDiffeomorphismHomeomorph D
    let x := collapsedNorthPole n
    have hC' : ActualDeckConjugating (actualOrbitProjection Γ) (actualOrbitProjection Λ) U := by
      constructor
      · intro g z
        have hg := actualFiniteOrbitAllDeck Γ hfin hfree x g
        have hk := (hC g.val).mp hg
        apply ((actualOrbitProjectionFiber Λ (U z) (U (g.val z))).mpr ?_).symm
        refine ⟨(U.symm.trans g.val).trans U,hk,?_⟩
        change U (g.val (U.symm (U z)))=U (g.val z)
        rw [U.symm_apply_apply]
      · intro k z
        have hk := actualFiniteOrbitAllDeck Λ hfin' hfree' x k
        let g := (U.trans k.val).trans U.symm
        have he : (U.symm.trans g).trans U=k.val := Homeomorph.ext (fun w=>by
          change U (U.symm (k.val (U (U.symm w))))=k.val w
          rw [U.apply_symm_apply,U.apply_symm_apply])
        have hg : g∈Γ.carrier := (hC g).mpr (he.symm ▸ hk)
        apply ((actualOrbitProjectionFiber Γ (U.symm z) (U.symm (k.val z))).mpr ?_).symm
        refine ⟨g,hg,?_⟩
        change U.symm (k.val (U (U.symm z)))=U.symm (k.val z)
        rw [U.apply_symm_apply]
    let hp := actualFiniteOrbitCovering Γ hfin hfree
    let hq := actualFiniteOrbitCovering Λ hfin' hfree'
    let hE := actualSphereLocalPathBasis n
    let V := actualNormalizerDescends hp hq
      (actualOrbitProjectionSurjective Γ) (actualOrbitProjectionSurjective Λ)
      (actualOrbitProjectionOpen Γ) (actualOrbitProjectionOpen Λ) hE hE U hC'
    have hV (z : RoundSphereType n) :
        V (actualOrbitProjection Γ z)=actualOrbitProjection Λ (U z) :=
      actualNormalizerDescendsOver hp hq
        (actualOrbitProjectionSurjective Γ) (actualOrbitProjectionSurjective Λ)
        (actualOrbitProjectionOpen Γ) (actualOrbitProjectionOpen Λ) hE hE U hC' z
    let J := actualSphereDiffeomorphismInverse D
    have hUi : actualSphereDiffeomorphismHomeomorph J=U.symm :=
      Homeomorph.ext (fun _=>rfl)
    have hVi (z : RoundSphereType n) :
        actualOrbitProjection Γ (actualSphereDiffeomorphismHomeomorph J z)=
          V.symm (actualOrbitProjection Λ z) := by
      rw [hUi]
      apply V.injective
      rw [V.apply_symm_apply,hV,U.apply_symm_apply]
    exact ⟨V,actualQuotientLocalIsometryDescended Γ Λ hfin' hfree' F G hS' D hD V
      (fun z=>(hV z).symm),
      actualQuotientLocalIsometryDescended Λ Γ hfin hfree G F hS J
        (actualMetricBetweenInverse F G D hD) V.symm hVi⟩

/-- Conjugation of matrix subgroups written as an intertwining relation;
equivalent to R Γ R⁻¹ = Λ for an orthogonal R. -/
def ActualOrthogonalDeckIntertwining (Γ Λ : ActualHomeomorphGroup (RoundSphereType n))
    (R : CWMatrix n) : Prop :=
  (∀ A∈actualDeckMatrixSet Γ,∃ B∈actualDeckMatrixSet Λ,R*A=B*R) ∧
  (∀ B∈actualDeckMatrixSet Λ,∃ A∈actualDeckMatrixSet Γ,R*A=B*R)

theorem actualDeckIntertwiningMatrixIff
    (Γ Λ : ActualHomeomorphGroup (RoundSphereType n))
    (U : RoundSphereType n ≃ₜ RoundSphereType n) (R : CWMatrix n)
    (hR : ∀ x : RoundSphereType n,(U x).val=ambientAct R x.val)
    (hΓ : ∀ g∈Γ.carrier,∃ A∈actualDeckMatrixSet Γ,∀ x : RoundSphereType n,(g x).val=ambientAct A x.val)
    (hΛ : ∀ g∈Λ.carrier,∃ B∈actualDeckMatrixSet Λ,∀ x : RoundSphereType n,(g x).val=ambientAct B x.val) :
    ActualDeckIntertwining Γ Λ U ↔ ActualOrthogonalDeckIntertwining Γ Λ R := by
  have he (g k : RoundSphereType n ≃ₜ RoundSphereType n) (A B : CWMatrix n)
      (hg : ∀ x : RoundSphereType n,(g x).val=ambientAct A x.val)
      (hk : ∀ x : RoundSphereType n,(k x).val=ambientAct B x.val) :
      (U.symm.trans g).trans U=k ↔ R*A=B*R := by
    constructor
    · intro h
      ext i j
      let x : RoundSphereType n := ⟨localBasis j,actualCoordinateBasisSphere j⟩
      have hz : U (g x)=k (U x) := by
        have hh := congrArg (fun f : RoundSphereType n ≃ₜ RoundSphereType n=>f (U x)) h
        change U (g (U.symm (U x)))=k (U x) at hh
        rwa [U.symm_apply_apply] at hh
      have hp := congrArg Subtype.val hz
      rw [hR,hg,hk,hR] at hp
      change matrixAct R (matrixAct A x.val)=matrixAct B (matrixAct R x.val) at hp
      rw [←matrixActMulActual,←matrixActMulActual] at hp
      simpa [x,ambientAct,matrixAct,localBasis,mul_ite] using congrFun hp i
    · intro h
      apply Homeomorph.ext
      intro z
      apply Subtype.ext
      change (U (g (U.symm z))).val=(k z).val
      rw [hR,hg,hk]
      change matrixAct R (matrixAct A (U.symm z).val)=matrixAct B z.val
      rw [←matrixActMulActual,h,matrixActMulActual]
      have hz := hR (U.symm z)
      rw [U.apply_symm_apply] at hz
      change z.val=matrixAct R (U.symm z).val at hz
      rw [←hz]
  constructor
  · intro h
    constructor
    · intro A hA
      obtain ⟨_,g,hg,hgA⟩ := hA
      have hk := (h g).mp hg
      obtain ⟨B,hB,hkB⟩ := hΛ ((U.symm.trans g).trans U) hk
      exact ⟨B,hB,(he g _ A B hgA hkB).mp rfl⟩
    · intro B hB
      obtain ⟨_,k,hk,hkB⟩ := hB
      let g := (U.trans k).trans U.symm
      have hEq : (U.symm.trans g).trans U=k := Homeomorph.ext (fun z=>by
        change U (U.symm (k (U (U.symm z))))=k z
        rw [U.apply_symm_apply,U.apply_symm_apply])
      have hg := (h g).mpr (hEq.symm ▸ hk)
      obtain ⟨A,hA,hgA⟩ := hΓ g hg
      exact ⟨A,hA,(he g k A B hgA hkB).mp hEq⟩
  · intro h g
    constructor
    · intro hg
      obtain ⟨A,hA,hgA⟩ := hΓ g hg
      obtain ⟨B,hB,hAB⟩ := h.1 A hA
      obtain ⟨_,k,hk,hkB⟩ := hB
      exact ((he g k A B hgA hkB).mpr hAB).symm ▸ hk
    · intro hk
      let k := (U.symm.trans g).trans U
      obtain ⟨B,hB,hkB⟩ := hΛ k hk
      obtain ⟨A,hA,hAB⟩ := h.2 B hB
      obtain ⟨_,g',hg',hgA⟩ := hA
      have hEq : (U.symm.trans g').trans U=k := (he g' k A B hgA hkB).mpr hAB
      have hgg : g'=g := Homeomorph.ext (fun x=>by
        have hz := congrArg (fun f : RoundSphereType n ≃ₜ RoundSphereType n=>f (U x)) hEq
        change U (g' (U.symm (U x)))=U (g (U.symm (U x))) at hz
        rw [U.symm_apply_apply] at hz
        exact U.injective hz)
      exact hgg ▸ hg'

theorem actualRoundQuotientIsometryClassification (hn : 2≤n)
    (Γ Λ : ActualHomeomorphGroup (RoundSphereType n))
    (hfin : Γ.carrier.Finite) (hfin' : Λ.carrier.Finite)
    (hfree : ∀ g∈Γ.carrier,g≠Homeomorph.refl (RoundSphereType n)→∀ x,g x≠x)
    (hfree' : ∀ g∈Λ.carrier,g≠Homeomorph.refl (RoundSphereType n)→∀ x,g x≠x)
    (hS : ActualSmoothSphereAction (actualRoundSphereMetric (n+1)) Γ)
    (hS' : ActualSmoothSphereAction (actualRoundSphereMetric (n+1)) Λ) :
    ActualQuotientIsometric Γ Λ (actualRoundSphereMetric (n+1)) (actualRoundSphereMetric (n+1)) ↔
      ∃ R : CWMatrix n,Orthogonal R ∧ ActualOrthogonalDeckIntertwining Γ Λ R := by
  let F := actualRoundSphereMetric (n+1)
  have cover (K : ActualHomeomorphGroup (RoundSphereType n)) (hK : ActualSmoothSphereAction F K) :
      ∀ g∈K.carrier,∃ A∈actualDeckMatrixSet K,∀ x : RoundSphereType n,(g x).val=ambientAct A x.val := by
    intro g hg
    obtain ⟨D,hD,hRep⟩ := hK g hg
    let A := actualSphereImageMatrix D
    have hA := actualSphereImageMatrixOrthogonal (by omega : 1≤n) D hD
    have he (x : RoundSphereType n) : (g x).val=ambientAct A x.val :=
      (hRep x).trans (actualSphereImageMatrixRepresents (by omega : 1≤n) D hD x.val x.property)
    exact ⟨A,⟨hA,g,hg,he⟩,he⟩
  rw [actualQuotientLiftDescendIff hn Γ Λ hfin hfin' hfree hfree' F F hS hS']
  constructor
  · rintro ⟨D,hD,hC⟩
    let R := actualSphereImageMatrix D
    have hR := actualSphereImageMatrixOrthogonal (by omega : 1≤n) D hD
    have he (x : RoundSphereType n) :
        (actualSphereDiffeomorphismHomeomorph D x).val=ambientAct R x.val :=
      actualSphereImageMatrixRepresents (by omega : 1≤n) D hD x.val x.property
    exact ⟨R,hR,(actualDeckIntertwiningMatrixIff Γ Λ _ R he (cover Γ hS) (cover Λ hS')).mp hC⟩
  · rintro ⟨R,hR,hC⟩
    let D := actualMatrixSphereDiffeomorphism R hR
    have hD : MetricIsometry F D :=
      actualMatrixSphereDiffeomorphismIsometry F R hR (fun x y hx hy=>by
        change roundLength (ambientAct R y)=roundLength y
        unfold roundLength
        rw [actualOrthogonalMatrixDot R hR])
    have he (x : RoundSphereType n) :
        (actualSphereDiffeomorphismHomeomorph D x).val=ambientAct R x.val := rfl
    exact ⟨D,hD,(actualDeckIntertwiningMatrixIff Γ Λ _ R he (cover Γ hS) (cover Λ hS')).mpr hC⟩

end
end HomogeneousRanders
