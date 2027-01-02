import HomogeneousRanders.AbstractActualNormalizedQuotientCW
import HomogeneousRanders.AbstractActualScalarUniversalClassification
import HomogeneousRanders.AbstractScalarCoverConnectedCentralizer

/-! For the original scalar homogeneous manifold, the actual
connected projectable isometry group supplies a transitive
centralizer of the finite deck action. The sphere metric obtained
from the classical group-model classification is genuinely
normalized to curvature one, not merely its coordinates renamed.
The exact finite free smooth quotient and linear deck matrices
are then the ones in the original normalized CW theorem. -/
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

theorem abstractActualScalarCoverCentralizerTransitive [CompactSpace E]
    (G : AbstractActualCompleteFlow (AbstractAtlasGeo B)) (hn : 3≤n)
    (hK : AbstractAtlasScalarFlag B) (T : ℝ) (hT : 0<T)
    (hAll : ∀ z : AbstractManifoldUnitState B,AbstractAtlasFirstConjugateAt B (fun r=>G.flow r z) T)
    (hE : ActualLocalPathBasis E) (hH : AbstractAtlasHomogeneous A) :
    AbstractActualCoverCentralizerTransitive A p hp := by
  letI := abstractScalarIsometryTopologicalGroup B G hn hK T hT hAll
  intro x y
  obtain ⟨g,hg⟩ := abstractScalarConnectedProjectableTransitive A p hLocal G hn hK T hT hAll hp hE hH x y
  let ψ := abstractActualIsometryRepresentative B g.val.val
  have hψ : ψ.base=g.val.val.val := abstractActualIsometryRepresentativeBase B _
  refine ⟨ψ,by rwa [hψ],?_⟩
  intro k hk z
  let τ := abstractCoverActualDeckIsometry A p hLocal (⟨k,hk⟩ : ActualDeck p)
  let d : AbstractActualIsometryGroup B := ⟨k,⟨τ,rfl⟩⟩
  let a : abstractActualCoverDeckSubgroup A p hLocal := ⟨d,hk⟩
  have hC := abstractScalarConnectedProjectableCentralizesDeck A p hLocal G hn hK T hT hAll hp x g a
  have he := congrArg (fun L : AbstractActualIsometryGroup B=>L.val z) hC
  change g.val.val.val (k z)=k (g.val.val.val z) at he
  rw [hψ]
  exact he

variable (D : AbstractRoundAtlasDiffeomorphism (abstractPullbackFinslerAtlas A p (abstractCoveringLocalHomeomorph hp))) (s : ℝ) (hs : 0<s)
local notation "S" => abstractActualRoundSphereMetric B D
local notation "F" => actualScaledSphereMetric S s hs
local notation "Γ" => abstractActualNormalizedDeckAction A p hp D

theorem abstractActualNormalizedScaledDeckSmooth : ActualSmoothSphereAction F Γ := by
  intro g hg
  obtain ⟨Q,hQ,hrep⟩ := abstractActualNormalizedDeckSmooth A p hp D g hg
  exact ⟨Q,(actualMetricIsometryScaleIff S s hs Q).2 hQ,hrep⟩

theorem abstractActualNormalizedScaledQuotientHomogeneous
    (hn : 2≤n) (hT : AbstractActualCoverCentralizerTransitive A p hp) :
    ActualOrbitSmoothHomogeneous Γ F := by
  letI := sphereCoordinateSimplyConnected n hn
  letI := actualCoordinateSphereCompactSpace n
  have hfin := abstractActualNormalizedDeckFinite A p hp D
  have hfree := abstractActualNormalizedDeckFree A p hp D
  have hsmooth := abstractActualNormalizedScaledDeckSmooth A p hp D s hs
  intro q r
  obtain ⟨x,rfl⟩ := actualOrbitProjectionSurjective Γ q
  obtain ⟨y,rfl⟩ := actualOrbitProjectionSurjective Γ r
  obtain ⟨Q,hQ,hUy,hC⟩ := abstractActualNormalizedCentralizerSphereIsometry A p hp D hT x y
  have hQ' := (actualMetricIsometryScaleIff S s hs Q).2 hQ
  let U := actualSphereDiffeomorphismHomeomorph Q
  let V := actualOrbitCentralizerDescends Γ hfin hfree (actualSphereLocalPathBasis n) x U hC
  have hV : ∀ z,V (actualOrbitProjection Γ z)=actualOrbitProjection Γ (U z) :=
    actualOrbitCentralizerDescendsOver Γ hfin hfree (actualSphereLocalPathBasis n) x U hC
  let J := actualSphereDiffeomorphismInverse Q
  have hJ := actualMetricBetweenInverse F F Q hQ'
  have hUi : actualSphereDiffeomorphismHomeomorph J=U.symm := Homeomorph.ext (fun z=>rfl)
  have hVi : ∀ z,actualOrbitProjection Γ (actualSphereDiffeomorphismHomeomorph J z)=
      V.symm (actualOrbitProjection Γ z) := by
    intro z
    rw [hUi]
    apply V.injective
    rw [V.apply_symm_apply,hV,U.apply_symm_apply]
  exact ⟨V,by rw [hV,hUy],
    actualQuotientLocalIsometryDescended Γ Γ hfin hfree F F hsmooth Q hQ' V (fun z=>(hV z).symm),
    actualQuotientLocalIsometryDescended Γ Γ hfin hfree F F hsmooth J hJ V.symm hVi⟩

set_option linter.unusedSectionVars false in
theorem abstractActualNormalizedScaledNavigationSupport
    (W : CWMatrix n)
    (hSup : ∀ x y,OnSphere x→Tangent x y→support (S).F x y=s*(roundLength y+dot y (ambientAct W x))) :
    NavigationSupport (F).F W := by
  intro x y hx hy
  rw [actualSupportMetricScale S s hs x y hx hy,hSup x y hx hy,←mul_assoc,inv_mul_cancel₀ hs.ne',one_mul]

theorem abstractActualNormalizedScalarDeckClassification
    (hn : 2≤n) (hT : AbstractActualCoverCentralizerTransitive A p hp)
    (W : CWMatrix n) (b : ℝ) (hW : Skew W) (hb : ConstantLength W b) (hb0 : 0≤b) (hb1 : b<1)
    (hSup : ∀ x y,OnSphere x→Tangent x y→support (S).F x y=s*(roundLength y+dot y (ambientAct W x))) :
    NavigationSupport (F).F W ∧ ActualOrbitSmoothHomogeneous Γ F ∧
      (actualDeckMatrixSet Γ).Finite ∧ MatrixSubgroup (actualDeckMatrixSet Γ) ∧
      (∀ U∈actualDeckMatrixSet Γ,MatrixCW F U) ∧
      CentralizerTransitive F (actualDeckMatrixSet Γ) := by
  have hNav := abstractActualNormalizedScaledNavigationSupport A p hp D s hs W hSup
  have hH := abstractActualNormalizedScaledQuotientHomogeneous A p hp D s hs hn hT
  have hfin := abstractActualNormalizedDeckFinite A p hp D
  have hfree := abstractActualNormalizedDeckFree A p hp D
  have hsmooth := abstractActualNormalizedScaledDeckSmooth A p hp D s hs
  exact ⟨hNav,hH,actualDeckMatrixSetFinite Γ hfin,actualDeckMatrixSetSubgroup Γ,
    actualHomogeneousNormalizedQuotientMatrixCW hn Γ hfin hfree F W b hW hb hb0 hb1 hNav hH,
    actualHomogeneousNormalizedQuotientCentralizer hn Γ hfin hfree F hsmooth W b hW hb hb0 hb1 hNav hH⟩

end
end HomogeneousRanders
