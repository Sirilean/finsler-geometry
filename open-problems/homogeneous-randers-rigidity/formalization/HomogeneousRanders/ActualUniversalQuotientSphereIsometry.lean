import HomogeneousRanders.ActualQuotientLengthDistance
import HomogeneousRanders.ActualQuotientIsometryLift
import HomogeneousRanders.ActualSphereDistanceTransport

/-! A genuine quotient isometry lifts to a genuine sphere metric
isometry, and lifts conjugate the actual finite deck actions. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Topology
open scoped ContDiff
variable {n : ℕ}

theorem actualUniversalQuotientSphereIsometry
    (hn : 2≤n)
    (Γ Λ : ActualHomeomorphGroup (RoundSphereType n))
    (hfin : Γ.carrier.Finite) (hfin' : Λ.carrier.Finite)
    (hfree : ∀ g∈Γ.carrier,g≠Homeomorph.refl (RoundSphereType n) → ∀ x,g x≠x)
    (hfree' : ∀ g∈Λ.carrier,g≠Homeomorph.refl (RoundSphereType n) → ∀ x,g x≠x)
    (F G : SphereMetric (Fin (n+1)))
    (V : ActualSphereQuotient Γ ≃ₜ ActualSphereQuotient Λ)
    (hV : ActualOrbitLocalIsometry Γ Λ F G V)
    (hV' : ActualOrbitLocalIsometry Λ Γ G F V.symm)
    (x y : RoundSphereType n)
    (hxy : actualOrbitProjection Λ y=V (actualOrbitProjection Γ x)) :
    ∃ U : RoundSphereType n ≃ₜ RoundSphereType n,
      U x=y ∧ (∀ z,actualOrbitProjection Λ (U z)=V (actualOrbitProjection Γ z)) ∧
      (∀ g : RoundSphereType n ≃ₜ RoundSphereType n,
        g∈Γ.carrier ↔ (U.symm.trans g).trans U∈Λ.carrier) ∧
      ∃ D : SphereDiffeomorphism (Fin (n+1)),
        ActualMetricIsometryBetween F G D ∧ ∀ z,(U z).val=D.f z.val := by
  letI := sphereCoordinateSimplyConnected n hn
  letI := actualCoordinateSphereCompactSpace n
  letI := actualFiniteOrbitQuotientT2 Γ hfin
  letI := actualFiniteOrbitQuotientT2 Λ hfin'
  let p := actualOrbitProjection Γ
  let q := actualOrbitProjection Λ
  have hp := actualFiniteOrbitCovering Γ hfin hfree
  have hq := actualFiniteOrbitCovering Λ hfin' hfree'
  let hE := actualSphereLocalPathBasis n
  let U := actualUniversalCoverHomeomorph hp hq hE hE V x y hxy
  have hUx : U x=y := actualUniversalCoverHomeomorphBase hp hq hE hE V x y hxy
  have hU : ∀ z,q (U z)=V (p z) :=
    actualUniversalCoverHomeomorphOver hp hq hE hE V x y hxy
  have hUi : ∀ z,p (U.symm z)=V.symm (q z) := by
    intro z
    apply V.injective
    rw [←hU (U.symm z),U.apply_symm_apply,V.apply_symm_apply]
  have hc := actualCoverLiftConjugatesDeck U V hU
  obtain ⟨A,hA,hAe,hAM⟩ :=
    actualOrbitLiftSmoothExtension Γ Λ hfin hfin' hfree hfree' F G V hV U hU
  obtain ⟨B,hB,hBe,hBM⟩ :=
    actualOrbitLiftSmoothExtension Λ Γ hfin' hfin hfree' hfree G F V.symm hV' U.symm hUi
  let D : SphereDiffeomorphism (Fin (n+1)) :=
    { f:=A,inv:=B,smoothF:=hA,smoothInv:=hB
      intoSphere:=fun z hz=>by rw [hAe ⟨z,hz⟩];exact (U ⟨z,hz⟩).property
      invIntoSphere:=fun z hz=>by rw [hBe ⟨z,hz⟩];exact (U.symm ⟨z,hz⟩).property
      leftInverse:=fun z hz=>by
        rw [hAe ⟨z,hz⟩,hBe (U ⟨z,hz⟩),U.symm_apply_apply]
      rightInverse:=fun z hz=>by
        rw [hBe ⟨z,hz⟩,hAe (U.symm ⟨z,hz⟩),U.apply_symm_apply] }
  have hcheck : ActualMetricIsometryBetween F G D := fun z w hz hw=>hAM ⟨z,hz⟩ w hw
  refine ⟨U,hUx,hU,?_,D,hcheck,fun z=>(hAe z).symm⟩
  intro g
  constructor
  · intro hg
    let M : ActualDeck p :=
      ⟨g,fun z=>((actualOrbitProjectionFiber Γ z (g z)).mpr ⟨g,hg,rfl⟩).symm⟩
    let N := actualDeckConjugationEquiv U hc M
    exact actualFiniteOrbitAllDeck Λ hfin' hfree' y N
  · intro hg
    let M : ActualDeck q :=
      ⟨(U.symm.trans g).trans U,fun z=>((actualOrbitProjectionFiber Λ z _).mpr ⟨_,hg,rfl⟩).symm⟩
    let N := (actualDeckConjugationEquiv U hc).symm M
    have hN := actualFiniteOrbitAllDeck Γ hfin hfree x N
    have he : N.val=g := by
      apply Homeomorph.ext
      intro z
      change U.symm (U (g (U.symm (U z))))=g z
      simp
    rwa [he] at hN

end
end HomogeneousRanders
