import HomogeneousRanders.AbstractScalarBillerCoverInput
import HomogeneousRanders.AbstractScalarSmoothGroupOrbit
import HomogeneousRanders.AbstractActualRoundIsometryTransport
import HomogeneousRanders.ActualStandardSphereClassification

/-! The remaining external sphere-action theorem is formulated purely
for the genuine compact connected effective group on the topological
sphere. No Finsler metric, curvature, Randers conclusion or unknown
geometric premise occurs in this classical input. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u
variable {n : ℕ}

def actualLinearActionContains {G : Type u} (R : G→Vec (Fin (n+1))→L[ℝ]Vec (Fin (n+1)))
    {ι : Type*} [Fintype ι] (e : Fin (n+1)≃ι) (L : Vec ι→Vec ι) : Prop :=
  ∃ g : G,∀ x,actualVecReindex e (R g x)=L (actualVecReindex e x)

def ActualStandardLinearActionRange {G : Type u}
    (n : ℕ) (R : G→Vec (Fin (n+1))→L[ℝ]Vec (Fin (n+1))) : Prop :=
  (∃ H : Matrix (Fin (n+1)) (Fin (n+1)) ℝ→Prop,ActualRoundIsotropyAction H ∧
    ∀ M,H M→actualLinearActionContains R (Equiv.refl _) M.mulVec) ∨
  (∃ k : ℕ,1≤k ∧ n=4*k-1 ∧ ∃ e : Fin (n+1)≃QIndex k,
    ∀ M : QMat k,IsSp M→actualLinearActionContains R e (spAct M)) ∨
  (∃ l : ℕ,2≤l ∧ n=2*l-1 ∧ ∃ special : Bool,(special=true→3≤l) ∧
    ∃ e : Fin (n+1)≃CIndex l,∀ M : Matrix (Fin l) (Fin l) ℂ,ComplexUnitaryMatrix M→
      (special=true→M.det=1)→actualLinearActionContains R e (complexMatrixAct M)) ∨
  (n=15 ∧ ∃ e : Fin (n+1)≃Spin9Index,∀ a b : Vec (Fin 9),
    dot a a=1→dot b b=1→dot a b=0→∀ t : ℝ,
      actualLinearActionContains R e (spin9SimpleRotation a b t).mulVec)

private abbrev billerLinearEndMonoid (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Monoid (E →L[ℝ] E) := inferInstance

local instance actualBillerLinearEndMonoid (m : ℕ) :
    Monoid (Vec (Fin (m+1)) →L[ℝ] Vec (Fin (m+1))) := billerLinearEndMonoid (Vec (Fin (m+1)))

structure ActualBillerLinearModel (G : Type u) [Group G] [TopologicalSpace G]
    (n : ℕ) [MulAction G (RoundSphereType n)] where
  C : RoundSphereType n≃ₜRoundSphereType n
  φ : G→* (Vec (Fin (n+1))→L[ℝ]Vec (Fin (n+1)))ˣ
  continuous : Continuous φ
  faithful : Injective φ
  equivariant : ∀ g x,(C (g • x)).val=(φ g).val (C x).val
  standard : ActualStandardLinearActionRange n (fun g=>(φ g).val)

/-- The precise remaining external classical action classification,
in the form actually used by the smooth equivariant upgrade. -/
def ClassicalBillerLinearModelGoal : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] (n : ℕ) [MulAction G (RoundSphereType n)],
    1<n→ActualBillerSphereInput.{u,0} G n→Nonempty (ActualBillerLinearModel G n)

theorem actualLinearActionContains_reindexInvariant {G : Type u}
    (F : SphereMetric (Fin (n+1))) (R : G→Vec (Fin (n+1))→L[ℝ]Vec (Fin (n+1)))
    (hF : ∀ g x y,OnSphere x→Tangent x y→F.F (R g x) (R g y)=F.F x y)
    {ι : Type*} [Fintype ι] (e : Fin (n+1)≃ι) (L : Vec ι→Vec ι)
    (hL : actualLinearActionContains R e L) :
    ∀ x y,OnSphere x→Tangent x y→
      (actualReindexedMetric F e).F (L x) (L y)=(actualReindexedMetric F e).F x y := by
  obtain ⟨g,hg⟩ := hL
  intro x y hx hy
  let E := actualVecReindex e
  have hx' : OnSphere (E.symm x) := by
    unfold OnSphere at *
    have h := actualVecReindexDot e (E.symm x) (E.symm x)
    simpa only [E,ContinuousLinearEquiv.apply_symm_apply,hx] using h.symm
  have hy' : Tangent (E.symm x) (E.symm y) := by
    unfold Tangent at *
    have h := actualVecReindexDot e (E.symm x) (E.symm y)
    simpa only [E,ContinuousLinearEquiv.apply_symm_apply,hy] using h.symm
  have he (z : Vec ι) : E.symm (L z)=R g (E.symm z) := by
    apply E.injective
    simpa only [ContinuousLinearEquiv.apply_symm_apply,E] using (hg (E.symm z)).symm
  change F.F (E.symm (L x)) (E.symm (L y))=F.F (E.symm x) (E.symm y)
  rw [he,he]
  exact hF g _ _ hx' hy'

theorem actualStandardLinearRange_metricPresentation {G : Type u}
    (F : SphereMetric (Fin (n+1))) (R : G→Vec (Fin (n+1))→L[ℝ]Vec (Fin (n+1)))
    (hF : ∀ g x y,OnSphere x→Tangent x y→F.F (R g x) (R g y)=F.F x y)
    (hR : ActualStandardLinearActionRange n R) : ActualStandardSpherePresentation n F := by
  rcases hR with ⟨H,hH,hR⟩|⟨k,hk,hn,e,hR⟩|⟨l,hl,hn,b,hb,e,hR⟩|⟨hn,e,hR⟩
  · refine Or.inl ⟨H,hH,?_⟩
    intro M hM x y hx hy
    obtain ⟨g,hg⟩ := hR M hM
    have he (z : Vec (Fin (n+1))) : R g z=M.mulVec z := by
      simpa [actualVecReindex] using hg z
    rw [←he,←he]
    exact hF g x y hx hy
  · exact Or.inr (Or.inl ⟨k,hk,hn,e,fun M hM=>actualLinearActionContains_reindexInvariant F R hF e _ (hR M hM)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨l,hl,hn,b,hb,e,fun M hM hD=>actualLinearActionContains_reindexInvariant F R hF e _ (hR M hM hD)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hn,e,fun a b ha hb hab t=>actualLinearActionContains_reindexInvariant F R hF e _ (hR a b ha hb hab t)⟩))

end
end HomogeneousRanders
