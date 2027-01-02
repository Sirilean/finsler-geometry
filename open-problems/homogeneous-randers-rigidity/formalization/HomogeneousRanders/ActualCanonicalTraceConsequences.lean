import HomogeneousRanders.ActualContactWedgeProbability
import HomogeneousRanders.ActualStandardSphereClassification

/-! The final trace corollary in terms of the original canonical
complete geodesics themselves, rather than an independently
supplied flow or an assumed invariant measure. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open MeasureTheory

def actualCanonicalUnitFlow {n : ℕ} (F : SphereMetric (Fin (n+1)))
    (hAtlas : HasAtlas (ι:=Fin (n+1)) n) : UnitFlow n F := by
  let P := actualUnitFlowFamily F hAtlas
  let f := fun (t : ℝ) (z : UnitTangent F)=>
    (⟨P.flow z.val t,P.unitInvariant z.val z.property t⟩ : UnitTangent F)
  refine ⟨f,?_,?_,?_,?_⟩
  · intro z;exact Subtype.ext (P.initial z.val)
  · intro s t z
    obtain ⟨L,hL⟩ := P.smoothA.lipschitzWith_of_hasCompactSupport P.compactA (by simp)
    have hG := boundaryActualFlowGroupLaw P.A L hL P.flow P.initial P.solution
    apply Subtype.ext
    change P.flow z.val (s+t)=P.flow (P.flow z.val t) s
    rw [hG,add_comm s t]
  · intro z;exact (P.geodesic z.val z.property).1
  · intro z t;exact (P.geodesic z.val z.property).2 t

theorem actualCanonicalGeodesicTraceConsequences {n : ℕ} (hn : 1<n)
    (F : SphereMetric (Fin (n+1))) (Ψ : SphereDiffeomorphism (Fin (n+1)))
    (hEnd : ∀ γ : ℝ→Vec (Fin (n+1)),UnitGeodesic n F γ→γ Real.pi=Ψ.f (γ 0))
    (hNC : ∀ γ : ℝ→Vec (Fin (n+1)),UnitGeodesic n F γ→
       ∀ t,0<t→t<Real.pi→¬ConjugateAt n F γ t) :
    let μ := actualContactProbability F
    (∫ z,stateRicci F z ∂μ)≤((n-1:ℕ):ℝ) ∧
      ((∫ z,stateRicci F z ∂μ)=((n-1:ℕ):ℝ)↔ConstantFlag n F 1) := by
  let fl := actualCanonicalUnitFlow F (actualRoundSphereAtlas n)
  have hE : ∀ z,(fl.flow Real.pi z).val.1=Ψ.f z.val.1 := by
    intro z
    have h := hEnd _ (fl.actualGeodesic z)
    change (fl.flow Real.pi z).val.1=Ψ.f (fl.flow 0 z).val.1 at h
    rwa [fl.initial] at h
  exact actualCanonicalContactTraceCriterion hn F fl Ψ hE
    (fun z=>hNC _ (fl.actualGeodesic z))

theorem actualHomogeneousTraceNavigationReduction
    (hClass : ClassicalSphereActionReductionGoal)
    {n : ℕ} (hn : 1<n) (F : SphereMetric (Fin (n+1)))
    (hH : Homogeneous F) (Ψ : SphereDiffeomorphism (Fin (n+1)))
    (hEnd : ∀ γ : ℝ→Vec (Fin (n+1)),UnitGeodesic n F γ→γ Real.pi=Ψ.f (γ 0))
    (hNC : ∀ γ : ℝ→Vec (Fin (n+1)),UnitGeodesic n F γ→
       ∀ t,0<t→t<Real.pi→¬ConjugateAt n F γ t)
    (hRic : ((n-1:ℕ):ℝ)≤∫ z,stateRicci F z ∂(actualContactProbability F)) :
    ∃ (φ : SphereDiffeomorphism (Fin (n+1)))
      (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (b : ℝ),
      Skew A ∧ ConstantLength A b ∧ 0≤b ∧ b<1 ∧ NavigationSupport (pullbackNorm F φ) A := by
  have h := actualCanonicalGeodesicTraceConsequences hn F Ψ hEnd hNC
  have he := le_antisymm h.1 hRic
  exact actualConstantClassificationReduction hClass n hn F hH (h.2.mp he)

end
end HomogeneousRanders
