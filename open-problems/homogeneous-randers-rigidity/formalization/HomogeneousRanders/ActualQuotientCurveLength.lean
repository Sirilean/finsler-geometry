import HomogeneousRanders.ActualQuotientSmoothCurves

/-! The speed of a locally represented quotient path is independent
of the sheet. On each genuine piece, a lifted curve is obtained by an
actual metric-isometric sphere diffeomorphism. Its speed agrees
pointwise away from the finitely many partition nodes. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Topology Filter MeasureTheory unitInterval
open scoped ContDiff
variable {n : ℕ}
  (Γ : ActualHomeomorphGroup (RoundSphereType n))
  {q r : ActualSphereQuotient Γ} (c : ActualQuotientChartCurve Γ q r)

def actualQuotientPieceInterior (i : Fin (c.count+1)) : Set ℝ :=
  Ioo (c.partition i.castSucc) (c.partition i.succ)

theorem actualQuotientPieceInteriorUnique (i j : Fin (c.count+1)) (t : ℝ)
    (hi : t∈actualQuotientPieceInterior Γ c i)
    (hj : t∈actualQuotientPieceInterior Γ c j) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · have hh : i.succ≤j.castSucc := by
      exact_mod_cast (show i.val+1≤j.val by omega)
    exact (not_lt_of_ge ((c.partitionStrict.monotone hh).trans hj.1.le) hi.2).elim
  · exact h
  · have hh : j.succ ≤ i.castSucc := by
      exact_mod_cast (show j.val+1 ≤ i.val by omega)
    exact (not_lt_of_ge ((c.partitionStrict.monotone hh).trans hi.1.le) hj.2).elim

theorem actualQuotientPieceInteriorExists (t : ℝ) (ht : t∈Ioo (0:ℝ) 1)
    (hn : t∉range c.partition) : ∃ i,t∈actualQuotientPieceInterior Γ c i := by
  classical
  have haux (j : ℕ) (hj : j≤c.count+1)
      (htj : t<c.partition ⟨j,by omega⟩) :
      ∃ i : Fin (c.count+1),t∈actualQuotientPieceInterior Γ c i := by
    induction j with
    | zero =>
      have he : (⟨0,by omega⟩ : Fin (c.count+2))=0 := rfl
      rw [he,c.partitionStart] at htj
      exact (not_lt_of_ge ht.1.le htj).elim
    | succ j ih =>
      let i : Fin (c.count+1) := ⟨j,by omega⟩
      by_cases h : t<c.partition i.castSucc
      · exact ih (by omega) h
      · have hne : t≠c.partition i.castSucc := fun e=>hn ⟨i.castSucc,e.symm⟩
        exact ⟨i,lt_of_le_of_ne (le_of_not_gt h) hne.symm,htj⟩
  have he : (⟨c.count+1,by omega⟩ : Fin (c.count+2))=Fin.last (c.count+1) := rfl
  exact haux (c.count+1) le_rfl (by rw [he,c.partitionEnd];exact ht.2)

open scoped Classical in
def actualQuotientCurveSpeed (F : SphereMetric (Fin (n+1))) (t : ℝ) : ℝ :=
  if h : ∃ i,t∈actualQuotientPieceInterior Γ c i then
    F.F (c.rep (Classical.choose h) t) (deriv (c.rep (Classical.choose h)) t)
  else 0

theorem actualQuotientCurveSpeedPiece (F : SphereMetric (Fin (n+1)))
    (i : Fin (c.count+1)) (t : ℝ) (ht : t∈actualQuotientPieceInterior Γ c i) :
    actualQuotientCurveSpeed Γ c F t=F.F (c.rep i t) (deriv (c.rep i) t) := by
  unfold actualQuotientCurveSpeed
  split
  · rename_i h
    rw [actualQuotientPieceInteriorUnique Γ c _ i t (Classical.choose_spec h) ht]
  · rename_i h
    exact (h ⟨i,ht⟩).elim

def actualQuotientCurveLength (F : SphereMetric (Fin (n+1))) : ℝ :=
  ∫ t in (0:ℝ)..1,actualQuotientCurveSpeed Γ c F t

theorem actualQuotientRepresentativeTangent (i : Fin (c.count+1)) (t : ℝ)
    (ht : t∈actualQuotientPieceInterior Γ c i) :
    Tangent (c.rep i t) (deriv (c.rep i) t) := by
  have hd : DifferentiableAt ℝ (c.rep i) t :=
    ((c.repSmooth i).contDiffAt
      (mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self)).differentiableAt (by simp)
  have hh := dotCurveDerivativeActual (c.rep i) (c.rep i) t _ _ hd.hasDerivAt hd.hasDerivAt
  have he : (fun s=>dot (c.rep i s) (c.rep i s))=ᶠ[nhds t](fun _=>(1:ℝ)) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact c.repOnSphere i s ⟨hs.1.le,hs.2.le⟩
  have hz := (hh.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const t (1:ℝ))
  rw [dotComm (deriv (c.rep i) t) (c.rep i t)] at hz
  change dot (c.rep i t) (deriv (c.rep i) t)=0
  linarith

section LiftLength
variable [CompactSpace (RoundSphereType n)]
  (hfin : Γ.carrier.Finite)
  (hfree : ∀ g∈Γ.carrier,g≠Homeomorph.refl (RoundSphereType n) → ∀ x,g x≠x)
  (a : RoundSphereType n) (F : SphereMetric (Fin (n+1)))
  (hsmooth : ActualSmoothSphereAction F Γ)
  (L : CoverPathLift (actualOrbitProjection Γ) c.path a)

include hfin hfree hsmooth in
theorem actualQuotientLiftSpeedPiece (i : Fin (c.count+1)) (t : ℝ)
    (ht : t∈actualQuotientPieceInterior Γ c i) :
    F.F (L.path.extend t).val (deriv (fun s => (L.path.extend s).val) t)=
      actualQuotientCurveSpeed Γ c F t := by
  obtain ⟨g,hg,hEq⟩ := actualQuotientLiftPiece Γ hfin hfree c a L i
  obtain ⟨D,hD,hRep⟩ := hsmooth g hg
  have hbase : (L.path.extend t).val=D.f (c.rep i t) := by
    rw [hEq t ⟨ht.1.le,ht.2.le⟩,hRep]
  have he : (fun s => (L.path.extend s).val)=ᶠ[nhds t](D.f ∘ c.rep i) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    change (L.path.extend s).val=D.f (c.rep i s)
    rw [hEq s ⟨hs.1.le,hs.2.le⟩,hRep]
  have hdiff : DifferentiableAt ℝ (c.rep i) t :=
    ((c.repSmooth i).contDiffAt
      (mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self)).differentiableAt (by simp)
  have hd := ((D.smoothF.differentiable (by simp) (c.rep i t)).hasFDerivAt.comp_hasDerivAt t
    hdiff.hasDerivAt).congr_of_eventuallyEq he
  rw [hbase,hd.deriv,actualQuotientCurveSpeedPiece Γ c F i t ht]
  exact hD _ _ (c.repOnSphere i t ⟨ht.1.le,ht.2.le⟩)
    (actualQuotientRepresentativeTangent Γ c i t ht)

theorem actualQuotientLiftLength :
    curveLength F (actualQuotientSmoothLift Γ hfin hfree c a F hsmooth L)=
      actualQuotientCurveLength Γ c F := by
  unfold curveLength actualQuotientCurveLength
  apply intervalIntegral.integral_congr_ae'
  · have hn : ∀ᵐ t : ℝ,t∉range c.partition := by
      rw [ae_iff]
      simpa using (Set.finite_range c.partition).measure_zero (μ:=volume)
    filter_upwards [hn] with t ht hi
    have ht1 : t≠1 := fun h=>ht ⟨Fin.last (c.count+1),by rw [c.partitionEnd,h]⟩
    obtain ⟨i,h⟩ := actualQuotientPieceInteriorExists Γ c t
      ⟨hi.1,lt_of_le_of_ne hi.2 ht1⟩ ht
    exact actualQuotientLiftSpeedPiece Γ c hfin hfree a F hsmooth L i t h
  · exact Eventually.of_forall (fun t ht=>(by linarith [ht.1,ht.2] : False).elim)

end LiftLength
end
end HomogeneousRanders
