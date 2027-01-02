import HomogeneousRanders.ActualLiouvilleTraceAveraging
import HomogeneousRanders.ActualScalarPhaseTrace

/-! The manuscript's invariant-probability trace inequality and
rigidity, with the common endpoint and absence of earlier conjugacy
exactly as in the original goal. The existence of a normalized
contact measure, when desired, is a separate geometric statement. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set MeasureTheory
open scoped Interval BigOperators ContDiff

theorem actualConstantFlagStateRicci {n : ℕ} (hn : 1<n)
    (F : SphereMetric (Fin (n+1))) (hK : ConstantFlag n F 1)
    (z : UnitTangent F) : stateRicci F z=((n-1:ℕ):ℝ) := by
  obtain ⟨C,q,hq,hC⟩ := hK.1 z.val.1 z.property.1
  obtain ⟨v,hv,_⟩ := C.tangentBijective q hq z.val.2
    (by rw [hC];exact z.property.2.1)
  obtain ⟨γ,hγ,hγ0,hγd⟩ := actualGlobalUnitGeodesic F hK.1 z.val.1 z.val.2
    z.property.1 z.property.2.1 z.property.2.2
  have hi : γ 0∈C.X '' C.U := ⟨q,hq,hC.trans hγ0.symm⟩
  let a := fun t=>C.Y (γ t)
  let b := deriv a
  obtain ⟨ha,hsm,hvel,hbn⟩ := geodesicChartVelocity F C γ hγ 0 hi
  have ha0 : a 0=q := by dsimp [a];rw [hγ0,←hC,C.leftInverse q hq]
  have hb0 : b 0=v := by
    change deriv a 0=v
    dsimp only at hvel
    rw [show C.Y (γ 0)=q from ha0,hγd] at hvel
    exact chartTangentInjective C q hq (hvel.trans hv.symm)
  have had : HasDerivAt a (b 0) 0 := (hsm.differentiableAt (by simp)).hasDerivAt
  have hbd : HasDerivAt b ((-2:ℝ) • spray (chartEnergy F C) (a 0) (b 0)) 0 := by
    have hbs : ContDiffAt ℝ ∞ b 0 := (hsm.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
    have eq : deriv b 0 = (-2:ℝ) • spray (chartEnergy F C) (a 0) (b 0) := hγ.2.2 C 0 hi
    rw [←eq]; exact (hbs.differentiableAt (by simp)).hasDerivAt
  have hR := actualCanonicalRadialCurvatureAlongGeodesic F C a b 0 ha hbn had hbd
  have hN := actualUnitFlagNormalOperator F C γ hγ 1 hK 0 hi
  have hG := actualChartMatrixPositive F C (a 0) (b 0) (b 0) ha hbn hbn
  have hTrace := scalarNormalTrace (gMatrix (chartEnergy F C) (a 0) (b 0))
    (curvatureMatrix (chartEnergy F C) (a 0) (b 0)) (b 0) 1 hG.ne' hR hN
  rw [ha0,hb0,mul_one] at hTrace
  rw [actualStateRicciRegistration F hK.1 z C q v hq hC hv]
  unfold RicciTrace
  rw [hTrace,Nat.cast_sub (by omega : 1≤n),Nat.cast_one]

theorem actualLiouvilleTraceCriterion : LiouvilleTraceCriterionGoal := by
  intro n hn F fl Ψ μ hμ hfull hp hgI hEnd hNC
  let hAtlas := actualRoundSphereAtlas n
  letI : CompactSpace (UnitTangent F) :=
    isCompact_iff_compactSpace.mp (actualFinslerUnitTangentCompact F)
  have hcont := actualUnitFlowJointContinuous F hAtlas fl
  have hf : Continuous (fun p : ℝ×UnitTangent F=>fl.flow p.1 p.2) :=
    hcont.comp (continuous_snd.prodMk continuous_fst)
  have hg := actualStateRicciContinuous F hAtlas
  have hIndex := actualUnitFlowTraceIndex hn F hAtlas fl Ψ hEnd hNC
  have hAvg := continuousInvariantTraceAverage fl.flow hf (stateRicci F) hg μ hμ hfull hp
    ((n-1:ℕ):ℝ) (fun z=>(hIndex z).1)
  refine ⟨hAvg.1,⟨?_,?_⟩⟩
  · intro h
    apply actualAllFlowInteriorFlagToConstant F hAtlas fl
    intro z
    exact (hIndex z).2 (hAvg.2 h z)
  · intro h
    have he : stateRicci F=(fun _ : UnitTangent F=>((n-1:ℕ):ℝ)) := by
      funext z
      exact actualConstantFlagStateRicci hn F h z
    rw [he,integral_const,measureReal_def,hμ]
    simp

end
end HomogeneousRanders
