import HomogeneousRanders.ActualSphereDistanceTransport
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! Basic finite-partition integral facts for the actual
PiecewiseCurve type. A C¹ closed-piece derivative has a
continuous within-piece representative and agrees with the
ordinary derivative in the open piece. Endpoints carry zero
Lebesgue measure. Gluing is by the actual finite partition. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Set Filter Topology MeasureTheory
variable {ι : Type*} [Fintype ι]

theorem actualPiecewisePartitionBounds {x y : Vec ι} (p : PiecewiseCurve x y)
    (i : Fin (p.partitionCount+2)) : p.partition i∈Icc (0:ℝ) 1 := by
  constructor
  · rw [←p.partitionStart];exact p.partitionStrict.monotone (Fin.zero_le i)
  · rw [←p.partitionEnd];exact p.partitionStrict.monotone (Fin.le_last i)

theorem actualPiecewiseAdjacentLT {x y : Vec ι} (p : PiecewiseCurve x y)
    (i : Fin (p.partitionCount+1)) :
    p.partition i.castSucc<p.partition i.succ :=
  p.partitionStrict (by exact_mod_cast Nat.lt_succ_self i.val)

theorem actualPiecewiseInteriorDifferentiable {x y : Vec ι} (p : PiecewiseCurve x y)
    (i : Fin (p.partitionCount+1)) (t : ℝ)
    (ht : t∈Ioo (p.partition i.castSucc) (p.partition i.succ)) :
    DifferentiableAt ℝ p.γ t :=
  ((p.differentiablePieces i).contDiffAt
    (mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self)).differentiableAt (by simp)

theorem actualPiecewiseAdjacentDerivativeRepresentative {x y : Vec ι} (p : PiecewiseCurve x y)
    (i : Fin (p.partitionCount+1)) :
    ∃ v : ℝ→Vec ι,
      ContinuousOn v (Icc (p.partition i.castSucc) (p.partition i.succ)) ∧
      ∀ t∈Ioo (p.partition i.castSucc) (p.partition i.succ),v t=deriv p.γ t := by
  let a := p.partition i.castSucc
  let b := p.partition i.succ
  let w := fun t=>fderivWithin ℝ p.γ (Icc a b) t (1:ℝ)
  have hab : a<b := actualPiecewiseAdjacentLT p i
  have hC := (p.differentiablePieces i).continuousOn_fderivWithin
    (uniqueDiffOn_Icc hab) (by simp)
  refine ⟨w,hC.clm_apply continuousOn_const,?_⟩
  intro t ht
  have hn : Icc a b∈nhds t := mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self
  rw [show w t=fderivWithin ℝ p.γ (Icc a b) t (1:ℝ) from rfl,fderivWithin_of_mem_nhds hn]
  rfl

theorem actualIntervalIntegrableFromRepresentative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a<b) (f g : ℝ→E)
    (hg : ContinuousOn g (Icc a b)) (he : ∀ t∈Ioo a b,f t=g t) :
    IntervalIntegrable f volume a b := by
  have hgi : IntervalIntegrable g volume a b := hg.intervalIntegrable_of_Icc hab.le
  apply hgi.congr_ae
  rw [uIoc_of_le hab.le]
  have hne : ∀ᵐ t : ℝ, t≠b := by rw [ae_iff];simp
  have hne' := ae_restrict_of_ae (s:=Ioc a b) hne
  filter_upwards [ae_restrict_mem measurableSet_Ioc,hne'] with t ht htb
  exact (he t ⟨ht.1,lt_of_le_of_ne ht.2 htb⟩).symm

/-- A continuous function of the phase state is integrable when
composed with the actual piecewise derivative. -/
theorem actualPiecewiseAdjacentPhaseIntegrable {x y : Vec ι}
    (p : PiecewiseCurve x y) (i : Fin (p.partitionCount+1))
    (L : Vec ι×Vec ι→ℝ) (hL : Continuous L) :
    IntervalIntegrable (fun t=>L (p.γ t,deriv p.γ t)) volume
      (p.partition i.castSucc) (p.partition i.succ) := by
  obtain ⟨w,hw,he⟩ := actualPiecewiseAdjacentDerivativeRepresentative p i
  have hγ := (p.differentiablePieces i).continuousOn
  apply actualIntervalIntegrableFromRepresentative (actualPiecewiseAdjacentLT p i)
    (fun t=>L (p.γ t,deriv p.γ t)) (fun t=>L (p.γ t,w t))
    (hL.comp_continuousOn (hγ.prodMk hw))
  intro t ht
  rw [he t ht]

theorem actualPiecewiseGlueIntegrals {x y : Vec ι} (p : PiecewiseCurve x y)
    (f speed : ℝ→ℝ)
    (hI : ∀ i : Fin (p.partitionCount+1),
      IntervalIntegrable speed volume (p.partition i.castSucc) (p.partition i.succ))
    (hbound : ∀ i : Fin (p.partitionCount+1),
      f (p.partition i.succ)-f (p.partition i.castSucc)≤
        ∫ t in p.partition i.castSucc..p.partition i.succ,speed t) :
    IntervalIntegrable speed volume 0 1 ∧
      f 1-f 0≤∫ t in (0:ℝ)..1,speed t := by
  have haux (j : ℕ) (hj : j≤p.partitionCount+1) :
      ∃ i : Fin (p.partitionCount+2),i.val=j ∧
        IntervalIntegrable speed volume 0 (p.partition i) ∧
        f (p.partition i)-f 0≤∫ t in (0:ℝ)..p.partition i,speed t := by
    induction j with
    | zero =>
      exact ⟨0,rfl,by rw [p.partitionStart],by rw [p.partitionStart];simp⟩
    | succ j ih =>
      obtain ⟨i,hi,hint,hb⟩ := ih (by omega)
      let k : Fin (p.partitionCount+1) := ⟨j,by omega⟩
      have hie : i=k.castSucc := Fin.ext hi
      rw [hie] at hint hb
      refine ⟨k.succ,rfl,hint.trans (hI k),?_⟩
      rw [←intervalIntegral.integral_add_adjacent_intervals hint (hI k)]
      linarith [hbound k]
  obtain ⟨i,hi,hint,hb⟩ := haux (p.partitionCount+1) le_rfl
  have hie : i=Fin.last (p.partitionCount+1) := Fin.ext hi
  rw [hie,p.partitionEnd] at hint hb
  exact ⟨hint,hb⟩

end
end HomogeneousRanders
