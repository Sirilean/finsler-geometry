import HomogeneousRanders.ActualContactShellMeasureInvariance

/-! Finiteness of the actual shell volume: each assigned chart
domain lies in the compact image of a closed hemisphere shell
under its regular inverse phase chart. The actual positive fibre
Hessian density is bounded there. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set MeasureTheory
open scoped ENNReal BigOperators ContDiff

def contactClosedHemisphere {n : ℕ} (i : Bool) : Set (Vec (Fin (n+1))) :=
  if i then {x|0≤x 0} else {x|x 0≤0}

theorem contactClosedHemisphereClosed {n : ℕ} (i : Bool) :
    IsClosed (contactClosedHemisphere (n:=n) i) := by
  cases i
  · exact isClosed_le (continuous_apply 0) continuous_const
  · exact isClosed_le continuous_const (continuous_apply 0)

theorem contactTagInClosedHemisphere {n : ℕ} (x : Vec (Fin (n+1))) (i : Bool)
    (h : contactHemisphereTag x=i) : x∈contactClosedHemisphere i := by
  cases i
  · have hh : ¬0<x 0 := by simpa [contactHemisphereTag] using h
    exact le_of_not_gt hh
  · have hh : 0<x 0 := by simpa [contactHemisphereTag] using h
    exact hh.le

theorem contactClosedHemisphereChart {n : ℕ} (i : Bool)
    (x : Vec (Fin (n+1))) (hx : OnSphere x) (hi : x∈contactClosedHemisphere i) :
    x∈(contactShellChart n i).X '' (contactShellChart n i).U := by
  cases i
  · change x∈actualStereoX 1 '' univ
    rw [actualStereoXImage 1 (by norm_num)]
    refine ⟨?_,hx⟩
    change x 0≤0 at hi
    change (1:ℝ)*x 0≠1
    linarith
  · change x∈actualStereoX (-1) '' univ
    rw [actualStereoXImage (-1) (by norm_num)]
    refine ⟨?_,hx⟩
    change 0≤x 0 at hi
    change (-1:ℝ)*x 0≠1
    linarith

def contactCompactChartDomain {n : ℕ} (F : SphereMetric (Fin (n+1))) (i : Bool) :
    Set (ChartPhase n) :=
  actualChartPhaseRead (contactShellChart n i) ''
    (actualContactShellLocus F ∩ (Prod.fst ⁻¹' contactClosedHemisphere i))

theorem contactCompactChartDomainCompact {n : ℕ} (F : SphereMetric (Fin (n+1))) (i : Bool) :
    IsCompact (contactCompactChartDomain F i) := by
  apply IsCompact.image_of_continuousOn
  · exact (actualContactShellCompact F).inter_right
      ((contactClosedHemisphereClosed i).preimage continuous_fst)
  · intro z hz
    exact (actualChartPhaseReadSmooth _ z
      (contactClosedHemisphereChart i z.1 hz.1.1.1 hz.2)).continuousAt.continuousWithinAt

theorem contactShellChartDomainSubsetCompact {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (i : Bool) :
    contactShellChartDomain F i⊆contactCompactChartDomain F i := by
  intro z hz
  let C := contactShellChart n i
  refine ⟨actualContactChartWrite C z,⟨hz.1,contactTagInClosedHemisphere _ i hz.2⟩,?_⟩
  exact actualContactChartReadWrite C z (by cases i <;> exact mem_univ _)

theorem contactCompactDomainSlit {n : ℕ} (F : SphereMetric (Fin (n+1))) (i : Bool)
    (z : ChartPhase n) (hz : z∈contactCompactChartDomain F i) : z.2≠0 := by
  rcases hz with ⟨y,hy,rfl⟩
  let C := contactShellChart n i
  have hyC := contactClosedHemisphereChart i y.1 hy.1.1.1 hy.2
  have hq := chartInverseInDomain C _ hyC
  have hbase := C.rightInverse _ hyC
  have ht : Tangent (C.X (C.Y y.1)) y.2 := by rw [hbase];exact hy.1.1.2.1
  have hv := chartDifferentialInverseOnTangent C _ y.2 hq ht
  intro h
  change fderiv ℝ C.Y y.1 y.2=0 at h
  rw [hbase,h,map_zero] at hv
  exact hy.1.1.2.2 hv.symm

theorem contactCompactDensityBound {n : ℕ} (F : SphereMetric (Fin (n+1))) (i : Bool) :
    ∃ M : ℝ,∀ z∈contactCompactChartDomain F i,
      |(gMatrix (chartEnergy F (contactShellChart n i)) z.1 z.2).det|≤M := by
  let C := contactShellChart n i
  let K := contactCompactChartDomain F i
  let ρ := fun z : ChartPhase n=>|(gMatrix (chartEnergy F C) z.1 z.2).det|
  have hρ : ContinuousOn ρ K := by
    intro z hz
    have hq : z.1∈C.U := by cases i <;> exact mem_univ _
    have hv := contactCompactDomainSlit F i z hz
    have hE := actualChartEnergyJointSmooth F C z.1 z.2 hq hv
    exact (smoothMatrixDet (fun z : ChartPhase n=>gMatrix (chartEnergy F C) z.1 z.2) z
      (localGMatrixEntriesSmooth _ z.1 z.2 hE)).continuousAt.abs.continuousWithinAt
  obtain ⟨M,hM⟩ := (contactCompactChartDomainCompact F i).bddAbove_image hρ
  exact ⟨M,fun z hz=>hM ⟨z,hz,rfl⟩⟩

theorem contactChartShellDensityFinite {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (i : Bool) :
    (∫⁻ z in contactShellChartDomain F i,
      actualChartSymplecticDensity F (contactShellChart n i) z)<⊤ := by
  obtain ⟨M,hM⟩ := contactCompactDensityBound F i
  let K := contactCompactChartDomain F i
  have hsub := contactShellChartDomainSubsetCompact F i
  have hK := contactCompactChartDomainCompact F i
  have hle : (∫⁻ z in contactShellChartDomain F i,
      actualChartSymplecticDensity F (contactShellChart n i) z)≤
      ENNReal.ofReal M * volume K := by
    calc
      _ ≤ ∫⁻ z in K,actualChartSymplecticDensity F (contactShellChart n i) z :=
        lintegral_mono_set hsub
      _ ≤ ∫⁻ _z in K,ENNReal.ofReal M := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ:=volume) hK.isClosed.measurableSet] with z hz
        exact ENNReal.ofReal_le_ofReal (hM z hz)
      _ = _ := by simp
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top)

theorem contactShellAmbientMeasureFinite {n : ℕ}
    (F : SphereMetric (Fin (n+1))) :
    contactShellAmbientMeasure F univ<⊤ := by
  rw [contactShellAmbientMeasureApply F univ MeasurableSet.univ]
  simp only [preimage_univ,inter_univ]
  exact ENNReal.sum_lt_top.mpr (fun i _=>contactChartShellDensityFinite F i)

end
end HomogeneousRanders
