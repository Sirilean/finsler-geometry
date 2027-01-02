import HomogeneousRanders.AbstractActualDeckQuotientFromFlow
import HomogeneousRanders.ActualCoverIsotopyLift

/-! The actual smooth structure upstairs is the covering atlas.
Every lifted downstairs isometry, including all genuine deck
transformations, preserves the actual pulled-back Finsler norm.
Smoothness follows directly from the identical downstairs chart
formula, with no smoothness of an arbitrary topological sphere
identification required. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v w
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  {E : Type w} [TopologicalSpace E] [T2Space E]
  (p : E→M) (hLocal : IsLocalHomeomorph p)
local notation "B" => abstractPullbackFinslerAtlas A p hLocal

theorem abstractCoverLiftCoordinateNear (D : M≃ₜ M) (L : E≃ₜ E)
    (hL : ∀ z,p (L z)=D (p z)) (i j : AbstractCoverAtlasIndex A p)
    (q : Vec (Fin n)) (hq : q∈((B).chart i).target) :
    abstractIsometryCoordinateMap B L i j=ᶠ[nhds q]
      abstractIsometryCoordinateMap A D i.i j.i := by
  filter_upwards [((B).chart i).open_target.mem_nhds hq] with r hr
  change abstractCoverAtlasChart A p j (L ((abstractCoverAtlasChart A p i).symm r))=
    A.chart j.i (D ((A.chart i.i).symm r))
  rw [abstractCoverAtlasChartForward,hL,abstractCoverAtlasChartBase A p i r hr]

theorem abstractCoverLiftCoordinateSource (D : M≃ₜ M) (L : E≃ₜ E)
    (hL : ∀ z,p (L z)=D (p z)) (i j : AbstractCoverAtlasIndex A p)
    (q : Vec (Fin n)) (hq : q∈((B).chart i).target)
    (hj : L (((B).chart i).symm q)∈((B).chart j).source) :
    D ((A.chart i.i).symm q)∈(A.chart j.i).source := by
  rw [←abstractCoverAtlasChartBase A p i q hq,←hL,congrFun j.over (L ((abstractCoverAtlasChart A p i).symm q))]
  exact hj.2

def abstractCoverActualIsometryLift (D : AbstractAtlasIsometry A) (L : E≃ₜ E)
    (hL : ∀ z,p (L z)=D.base (p z)) : AbstractAtlasIsometry B where
  base := L
  smoothF := by
    intro i j q hq hj
    exact (D.smoothF i.i j.i q (abstractCoverAtlasChartTarget A p i q hq)
      (abstractCoverLiftCoordinateSource A p hLocal D.base L hL i j q hq hj)).congr_of_eventuallyEq
        (abstractCoverLiftCoordinateNear A p hLocal D.base L hL i j q hq)
  smoothInv := by
    have hLinv : ∀ z,p (L.symm z)=D.base.symm (p z) := by
      intro z
      apply D.base.injective
      rw [D.base.apply_symm_apply,←hL,L.apply_symm_apply]
    intro i j q hq hj
    exact (D.smoothInv i.i j.i q (abstractCoverAtlasChartTarget A p i q hq)
      (abstractCoverLiftCoordinateSource A p hLocal D.base.symm L.symm hLinv i j q hq hj)).congr_of_eventuallyEq
        (abstractCoverLiftCoordinateNear A p hLocal D.base.symm L.symm hLinv i j q hq)
  normPreserving := by
    intro i j q w hq hj
    have he := abstractCoverLiftCoordinateNear A p hLocal D.base L hL i j q hq
    change A.norm j.i (abstractIsometryCoordinateMap B L i j q)
      (fderiv ℝ (abstractIsometryCoordinateMap B L i j) q w)=A.norm i.i q w
    rw [he.eq_of_nhds,he.fderiv_eq]
    exact D.normPreserving i.i j.i q w (abstractCoverAtlasChartTarget A p i q hq)
      (abstractCoverLiftCoordinateSource A p hLocal D.base L hL i j q hq hj)

def abstractAtlasIdentityIsometry : AbstractAtlasIsometry A where
  base := Homeomorph.refl M
  smoothF := fun i j q hq hj=>A.transitionSmooth i j q hq hj
  smoothInv := fun i j q hq hj=>A.transitionSmooth i j q hq hj
  normPreserving := fun i j q w hq hj=>A.normTransition i j q w hq hj

def abstractCoverActualDeckIsometry (D : ActualDeck p) : AbstractAtlasIsometry B :=
  abstractCoverActualIsometryLift A p hLocal (abstractAtlasIdentityIsometry A) D.val D.property

theorem abstractActualCoverIsotopyIsometryCommuting [SimplyConnectedSpace E]
    {P : Type*} [TopologicalSpace P] [SimplyConnectedSpace (P×E)]
    (hp : IsCoveringMap p) (D : P→AbstractAtlasIsometry A)
    (hD : Continuous (fun z : P×M=>(D z.1).base z.2))
    (s₀ : P) (h₀ : (D s₀).base=Homeomorph.refl M) (a : E)
    (hPE : ActualLocalPathBasis (P×E)) (hE : ActualLocalPathBasis E) (s : P) :
    ∃ K : AbstractAtlasIsometry B,
      (∀ x,p (K.base x)=(D s).base (p x)) ∧
      ∀ d : ActualDeck p,∀ x,K.base (d.val x)=d.val (K.base x) := by
  let H := fun s=>(D s).base
  let L := actualCoverIsotopyHomeomorph hp H hD s₀ h₀ a hPE hE s
  have hL : ∀ x,p (L x)=(D s).base (p x) := by
    intro x
    exact (congrArg p (actualCoverIsotopyHomeomorphEq hp H hD s₀ h₀ a hPE hE s x)).trans (actualCoverIsotopyOver hp H hD s₀ h₀ a (s,x))
  refine ⟨abstractCoverActualIsometryLift A p hLocal (D s) L hL,hL,?_⟩
  exact fun d x=>actualCoverIsotopyHomeomorphCommutes hp H hD s₀ h₀ a hPE hE s d x

end
end HomogeneousRanders
