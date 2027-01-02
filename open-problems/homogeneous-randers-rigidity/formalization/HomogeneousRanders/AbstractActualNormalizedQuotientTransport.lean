import HomogeneousRanders.AbstractActualRoundAnyIsometry
import HomogeneousRanders.AbstractActualAtlasMetricScaleFirstTime

/-! The genuine spherical universal cover in smooth normalized
coordinates has its actual finite free deck group transported to
the original sphere. The quotient is identified with the original
base, and every actual covering chart has exactly the original
downstairs norm in the transported sphere coordinates. -/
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

def abstractActualNormalizedDeckConjugation (g : E≃ₜ E) : RoundSphereType n≃ₜ RoundSphereType n :=
  (D.base.symm.trans g).trans D.base

def abstractActualNormalizedDeckAction : ActualHomeomorphGroup (RoundSphereType n) where
  carrier := {g | ∀ x : RoundSphereType n,p (D.base.symm (g x))=p (D.base.symm x)}
  identity := by
    intro x
    rfl
  inverse := by
    intro g hg x
    change ∀ y : RoundSphereType n,p (D.base.symm (g y))=p (D.base.symm y) at hg
    have he := hg (g.symm x)
    rw [g.apply_symm_apply] at he
    exact he.symm
  product := by
    intro g hg h hh x
    change ∀ y : RoundSphereType n,p (D.base.symm (g y))=p (D.base.symm y) at hg
    change ∀ y : RoundSphereType n,p (D.base.symm (h y))=p (D.base.symm y) at hh
    exact (hh (g x)).trans (hg x)

local notation "Γ" => abstractActualNormalizedDeckAction A p hp D

set_option linter.unusedSectionVars false in
theorem abstractActualNormalizedDeckActionImage :
    ((Γ).carrier:Set (RoundSphereType n≃ₜ RoundSphereType n))=
      abstractActualNormalizedDeckConjugation A p hp D '' (abstractDeckAction p).carrier := by
  ext g
  constructor
  · intro hg
    let h := (D.base.trans g).trans D.base.symm
    have hh : h∈(abstractDeckAction p).carrier := by
      intro x
      change p (D.base.symm (g (D.base x)))=p x
      exact (hg (D.base x)).trans (congrArg p (D.base.symm_apply_apply x))
    refine ⟨h,hh,?_⟩
    apply Homeomorph.ext
    intro x
    change D.base (D.base.symm (g (D.base (D.base.symm x))))=g x
    simp
  · rintro ⟨g,hg,rfl⟩
    intro x
    change p (D.base.symm (D.base (g (D.base.symm x))))=_
    rw [D.base.symm_apply_apply]
    exact hg (D.base.symm x)

theorem abstractActualNormalizedDeckFinite : (Γ).carrier.Finite := by
  letI := actualCoordinateSphereCompactSpace n
  letI : CompactSpace E := ⟨by
    rw [←D.base.symm.surjective.range_eq]
    exact isCompact_range D.base.symm.continuous⟩
  rw [abstractActualNormalizedDeckActionImage A p hp D]
  exact (abstractCompactCoverDeckFinite hp (D.base.symm (collapsedNorthPole n))).image _

theorem abstractActualNormalizedDeckFree :
    ∀ g∈(Γ).carrier,g≠Homeomorph.refl (RoundSphereType n)→∀ x,g x≠x := by
  intro g hg hn x hx
  let h := (D.base.trans g).trans D.base.symm
  have hh : h∈(abstractDeckAction p).carrier := by
    intro t
    change p (D.base.symm (g (D.base t)))=p t
    exact (hg (D.base t)).trans (by rw [D.base.symm_apply_apply])
  have hfix : h (D.base.symm x)=D.base.symm x := by
    change D.base.symm (g (D.base (D.base.symm x)))=_
    rw [D.base.apply_symm_apply,hx]
  have hId := abstractCoverDeckFree hp h hh (by
    intro he
    apply hn
    apply Homeomorph.ext
    intro z
    have hAt := congrArg (fun k : E≃ₜ E=>D.base (k (D.base.symm z))) he
    simpa [h] using hAt) (D.base.symm x)
  exact hId hfix

set_option linter.unusedSectionVars false in
theorem abstractActualNormalizedDeckSmooth : ActualSmoothSphereAction F Γ := by
  intro g hg
  let h := (D.base.trans g).trans D.base.symm
  have hh : ∀ x,p (h x)=p x := by
    intro x
    change p (D.base.symm (g (D.base x)))=p x
    exact (hg (D.base x)).trans (by rw [D.base.symm_apply_apply])
  let ψ := abstractCoverActualDeckIsometry A p hLocal (⟨h,hh⟩ : ActualDeck p)
  obtain ⟨Q,hQ,hrep⟩ := abstractActualRoundAnyIsometryDiffeomorphism B D ψ
  refine ⟨Q,hQ,?_⟩
  intro x
  rw [hrep]
  change (g x).val=(D.base (D.base.symm (g (D.base (D.base.symm x))))).val
  simp

def abstractActualNormalizedQuotientToBase : ActualSphereQuotient Γ→M :=
  Quotient.lift (p∘D.base.symm) (fun x y h=>by
    obtain ⟨g,hg,rfl⟩ := h
    exact (hg x).symm)

theorem abstractActualNormalizedQuotientHomeomorph (hps : Surjective p) :
    ∃ Q : ActualSphereQuotient Γ≃ₜ M,∀ x : RoundSphereType n,
      Q (actualOrbitProjection Γ x)=p (D.base.symm x) := by
  letI := actualCoordinateSphereCompactSpace n
  letI := actualFiniteOrbitQuotientT2 Γ (abstractActualNormalizedDeckFinite A p hp D)
  let f := abstractActualNormalizedQuotientToBase A p hp D
  have hc : Continuous f := (hp.continuous.comp D.base.symm.continuous).quotient_lift _
  have hb : Bijective f := by
    constructor
    · intro a b hab
      obtain ⟨x,rfl⟩ := Quotient.exists_rep a
      obtain ⟨y,rfl⟩ := Quotient.exists_rep b
      change p (D.base.symm x)=p (D.base.symm y) at hab
      obtain ⟨h,hh,hxy⟩ := (abstractCoverDeckFiber hp (abstractLocalPathBasisTransfer D.base.symm)
        (D.base.symm x) (D.base.symm y)).mp hab
      let g := abstractActualNormalizedDeckConjugation A p hp D h
      apply Quotient.sound
      refine ⟨g,?_,?_⟩
      · rw [abstractActualNormalizedDeckActionImage A p hp D]
        exact ⟨h,hh,rfl⟩
      · change D.base (h (D.base.symm x))=y
        rw [hxy,D.base.apply_symm_apply]
    · intro x
      obtain ⟨z,hz⟩ := hps x
      exact ⟨Quotient.mk _ (D.base z),by change p (D.base.symm (D.base z))=x;rw [D.base.symm_apply_apply,hz]⟩
  exact ⟨(Equiv.ofBijective f hb).toHomeomorphOfContinuousClosed hc hc.isClosedMap,fun x=>rfl⟩

set_option linter.unusedSectionVars false in
theorem abstractActualNormalizedQuotientChartNorm
    (j : AbstractCoverAtlasIndex A p) (s : ℝ) (hs : s*s=1)
    (q v : Vec (Fin n)) (hq : q∈abstractRoundPulledDomain B D j s) :
    let C := abstractRoundPulledSphereChart B D j s hs
    p (D.base.symm ⟨C.X q,C.sphereImage q hq⟩)=(A.chart j.i).symm q ∧
      (F).F (C.X q) (fderiv ℝ C.X q v)=A.norm j.i q v := by
  let C := abstractRoundPulledSphereChart B D j s hs
  have he : (⟨C.X q,C.sphereImage q hq⟩ : RoundSphereType n)=D.base (((B).chart j).symm q) :=
    Subtype.ext (abstractRoundPulledXFormula B D j s hs q hq)
  refine ⟨?_,abstractRoundPulledGauge B D j s hs q v hq⟩
  rw [he,D.base.symm_apply_apply]
  exact abstractCoverAtlasChartBase A p j q hq.1

end
end HomogeneousRanders
