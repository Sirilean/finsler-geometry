import HomogeneousRanders.AbstractActualNormalizedQuotientTransport
import HomogeneousRanders.ActualQuotientSmoothDescent

/-! An actual transitive group of covering isometries centralizing
the deck group descends to smooth quotient homogeneity. Its sphere
conjugates also prove every deck displacement constant directly,
without choosing a linear coordinate representation prematurely. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v w
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
  {E : Type w} [TopologicalSpace E] [T2Space E] [SimplyConnectedSpace E] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I) (p : E→M) (hp : IsCoveringMap p)
local notation "hLocal" => abstractCoveringLocalHomeomorph hp
local notation "B" => abstractPullbackFinslerAtlas A p hLocal
variable (D : AbstractRoundAtlasDiffeomorphism (abstractPullbackFinslerAtlas A p (abstractCoveringLocalHomeomorph hp)))
local notation "F" => abstractActualRoundSphereMetric B D
local notation "Γ" => abstractActualNormalizedDeckAction A p hp D

def AbstractActualCoverCentralizerTransitive : Prop :=
  ∀ x y : E,∃ ψ : AbstractAtlasIsometry B,ψ.base x=y ∧
    ∀ g∈(abstractDeckAction p).carrier,∀ z,ψ.base (g z)=g (ψ.base z)

set_option linter.unusedSectionVars false in
theorem abstractActualNormalizedCentralizerSphereIsometry
    (hT : AbstractActualCoverCentralizerTransitive A p hp)
    (x y : RoundSphereType n) :
    ∃ Q : SphereDiffeomorphism (Fin (n+1)),MetricIsometry F Q ∧
      actualSphereDiffeomorphismHomeomorph Q x=y ∧
      ∀ g∈(Γ).carrier,∀ z,actualSphereDiffeomorphismHomeomorph Q (g z)=
        g (actualSphereDiffeomorphismHomeomorph Q z) := by
  obtain ⟨ψ,hψ,hC⟩ := hT (D.base.symm x) (D.base.symm y)
  obtain ⟨Q,hQ,hRep⟩ := abstractActualRoundAnyIsometryDiffeomorphism B D ψ
  let U := actualSphereDiffeomorphismHomeomorph Q
  have hU (z : RoundSphereType n) : U z=D.base (ψ.base (D.base.symm z)) :=
    Subtype.ext (hRep z)
  refine ⟨Q,hQ,(hU x).trans (by rw [hψ,D.base.apply_symm_apply]),?_⟩
  intro g hg z
  let k := (D.base.trans g).trans D.base.symm
  have hk : k∈(abstractDeckAction p).carrier := by
    intro a
    change p (D.base.symm (g (D.base a)))=p a
    exact (hg (D.base a)).trans (congrArg p (D.base.symm_apply_apply a))
  have hc := hC k hk (D.base.symm z)
  have hEq : k (D.base.symm z)=D.base.symm (g z) := by
    change D.base.symm (g (D.base (D.base.symm z)))=_
    rw [D.base.apply_symm_apply]
  rw [hEq] at hc
  change U (g z)=g (U z)
  calc
    U (g z)=D.base (ψ.base (D.base.symm (g z))) := hU (g z)
    _=D.base (k (ψ.base (D.base.symm z))) := congrArg D.base hc
    _=g (D.base (ψ.base (D.base.symm z))) := D.base.apply_symm_apply _
    _=g (U z) := congrArg g (hU z).symm

theorem abstractActualNormalizedDeckCW
    (hT : AbstractActualCoverCentralizerTransitive A p hp)
    (g : RoundSphereType n≃ₜ RoundSphereType n) (hg : g∈(Γ).carrier) :
    ∃ d : ℝ,∀ x : RoundSphereType n,actualSphereForwardDistance F x (g x)=d := by
  let x₀ := collapsedNorthPole n
  refine ⟨actualSphereForwardDistance F x₀ (g x₀),?_⟩
  intro x
  obtain ⟨Q,hQ,hx,hComm⟩ := abstractActualNormalizedCentralizerSphereIsometry A p hp D hT x₀ x
  let U := actualSphereDiffeomorphismHomeomorph Q
  have h := actualMetricBetweenForwardDistance F F Q hQ x₀.val (g x₀).val x₀.property (g x₀).property
  change actualSphereForwardDistance F (U x₀) (U (g x₀))=
    actualSphereForwardDistance F x₀ (g x₀) at h
  rwa [hComm g hg x₀,hx] at h

theorem abstractActualNormalizedQuotientSmoothHomogeneous
    (hn : 2≤n) (hT : AbstractActualCoverCentralizerTransitive A p hp) :
    ActualOrbitSmoothHomogeneous Γ F := by
  letI := sphereCoordinateSimplyConnected n hn
  letI := actualCoordinateSphereCompactSpace n
  have hfin := abstractActualNormalizedDeckFinite A p hp D
  have hfree := abstractActualNormalizedDeckFree A p hp D
  have hsmooth := abstractActualNormalizedDeckSmooth A p hp D
  intro q r
  obtain ⟨x,rfl⟩ := actualOrbitProjectionSurjective Γ q
  obtain ⟨y,rfl⟩ := actualOrbitProjectionSurjective Γ r
  obtain ⟨Q,hQ,hUy,hC⟩ := abstractActualNormalizedCentralizerSphereIsometry A p hp D hT x y
  let U := actualSphereDiffeomorphismHomeomorph Q
  let V := actualOrbitCentralizerDescends Γ hfin hfree (actualSphereLocalPathBasis n) x U hC
  have hV : ∀ z,V (actualOrbitProjection Γ z)=actualOrbitProjection Γ (U z) :=
    actualOrbitCentralizerDescendsOver Γ hfin hfree (actualSphereLocalPathBasis n) x U hC
  let J := actualSphereDiffeomorphismInverse Q
  have hJ := actualMetricBetweenInverse F F Q hQ
  have hUi : actualSphereDiffeomorphismHomeomorph J=U.symm := Homeomorph.ext (fun z=>rfl)
  have hVi : ∀ z,actualOrbitProjection Γ (actualSphereDiffeomorphismHomeomorph J z)=
      V.symm (actualOrbitProjection Γ z) := by
    intro z
    rw [hUi]
    apply V.injective
    rw [V.apply_symm_apply,hV,U.apply_symm_apply]
  exact ⟨V,by rw [hV,hUy],
    actualQuotientLocalIsometryDescended Γ Γ hfin hfree F F hsmooth Q hQ V (fun z=>(hV z).symm),
    actualQuotientLocalIsometryDescended Γ Γ hfin hfree F F hsmooth J hJ V.symm hVi⟩

end
end HomogeneousRanders
