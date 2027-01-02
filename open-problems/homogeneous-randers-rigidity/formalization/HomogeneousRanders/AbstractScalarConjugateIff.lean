import HomogeneousRanders.AbstractScalarJacobiInitialUniqueness
import HomogeneousRanders.AbstractActualScalarAngularVariation

/-! Actual conjugate predicate for the general atlas: a nontrivial
normal Jacobi field, initially and finally zero. With an actual
nonzero angular field, it is precisely the genuine scalar sine zero. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)

def AbstractAtlasConjugateAt (γ : ℝ→AbstractManifoldUnitState A) (t : ℝ) : Prop :=
  ∃ J : ℝ→AbstractManifoldTangent A,AbstractAtlasNormalJacobi A γ J ∧
    (∃ s,¬abstractNormalJacobiZeroAt A γ J s) ∧
    abstractNormalJacobiZeroAt A γ J 0 ∧ abstractNormalJacobiZeroAt A γ J t

def AbstractAtlasFirstConjugateAt (γ : ℝ→AbstractManifoldUnitState A) (t : ℝ) : Prop :=
  0<t ∧ AbstractAtlasConjugateAt A γ t ∧
    ∀ s,0<s→s<t→¬AbstractAtlasConjugateAt A γ s

theorem abstractAtlasScalarConjugateIff
    (γ : ℝ→AbstractManifoldUnitState A) (hγ : AbstractAtlasGlobalUnitGeodesic A γ)
    (κ f fp g gp : ℝ→ℝ) (hK : AbstractAtlasScalarAlong A γ κ)
    (hf0 : f 0=1) (hfp0 : fp 0=0) (hg0 : g 0=0) (hgp0 : gp 0=1)
    (hf : ∀ t,HasDerivAt f (fp t) t) (hfp : ∀ t,HasDerivAt fp (-κ t*f t) t)
    (hg : ∀ t,HasDerivAt g (gp t) t) (hgp : ∀ t,HasDerivAt gp (-κ t*g t) t)
    (hW : ∀ t,f t*gp t-fp t*g t=1)
    (hAngular : ∃ J : ℝ→AbstractManifoldTangent A,AbstractAtlasNormalJacobi A γ J ∧
      abstractNormalJacobiZeroAt A γ J 0 ∧ ∃ s,¬abstractNormalJacobiZeroAt A γ J s) :
    ∀ t,AbstractAtlasConjugateAt A γ t↔g t=0 := by
  obtain ⟨i,hi⟩ := A.cover (abstractUnitStateBase A (γ 0))
  have hInitNZ (J : ℝ→AbstractManifoldTangent A) (hJ : AbstractAtlasNormalJacobi A γ J)
      (h0 : abstractNormalJacobiZeroAt A γ J 0) (hN : ∃ s,¬abstractNormalJacobiZeroAt A γ J s) :
      deriv (fun r=>abstractTangentCoordinateVelocity A i (J r)) 0≠0 := by
    intro hz
    have hphase : abstractJacobiChartPhase A J i 0=0 := Prod.ext (h0 i hi) hz
    obtain ⟨s,hs⟩ := hN
    exact hs (abstractNormalJacobiZeroPhaseUnique A γ J hγ hJ i 0 hi hphase s)
  intro t
  constructor
  · rintro ⟨J,hJ,hJNZ,h0,ht⟩
    exact (abstractScalarNormalJacobiZeroAndTerminalDerivative A γ J hγ hJ κ f fp g gp hK
      hf0 hfp0 hg0 hgp0 hf hfp hg hgp hW h0 i hi (hInitNZ J hJ h0 hJNZ)).1 t |>.mp ht
  · intro ht
    obtain ⟨J,hJ,h0,hJNZ⟩ := hAngular
    exact ⟨J,hJ,hJNZ,h0,(abstractScalarNormalJacobiZeroAndTerminalDerivative A γ J hγ hJ κ f fp g gp hK
      hf0 hfp0 hg0 hgp0 hf hfp hg hgp hW h0 i hi (hInitNZ J hJ h0 hJNZ)).1 t |>.mpr ht⟩

end
end HomogeneousRanders
