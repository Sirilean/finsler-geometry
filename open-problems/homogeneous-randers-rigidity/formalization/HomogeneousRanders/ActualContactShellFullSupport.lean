import HomogeneousRanders.ActualContactShellLocalMass

/-! Positive local mass of every open set of unit states. A state
is lifted to the strictly interior shell radius 3/2; continuity
and strict positivity of the genuine Hessian determinant give an
ordinary positive-volume chart neighborhood. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set MeasureTheory
open scoped ENNReal ContDiff

def contactUnitNormalizedPreimage {n : ℕ} (F : SphereMetric (Fin (n+1)))
    (U : Set (UnitTangent F)) : Set (Vec (Fin (n+1))×Vec (Fin (n+1))) :=
  Subtype.val '' (actualContactShellNormalize F ⁻¹' U)

theorem contactUnitNormalizedPreimageMeasurable {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (U : Set (UnitTangent F)) (hU : MeasurableSet U) :
    MeasurableSet (contactUnitNormalizedPreimage F U) := by
  exact (MeasurableEmbedding.subtype_coe (actualContactShellCompact F).isClosed.measurableSet).measurableSet_image'
    ((actualContactShellNormalizeContinuous F).measurable hU)

theorem contactShellPositiveNeighborhood {n : ℕ} (F : SphereMetric (Fin (n+1)))
    (U : Set (UnitTangent F)) (hU : IsOpen U) (hUN : U.Nonempty) :
    0<contactShellAmbientMeasure F (contactUnitNormalizedPreimage F U) := by
  classical
  obtain ⟨u,hu⟩ := hUN
  let a := u.val
  let y := actualContactRadialExpand (3/2:ℝ) a
  have hrad : actualContactRadius F y=3/2 := by
    change F.F a.1 ((3/2:ℝ) • a.2)=3/2
    rw [F.posHomogeneous _ _ _ u.property.1 u.property.2.1 (by norm_num),u.property.2.2,mul_one]
  have hnorm := actualContactNormalizeRadialExpand F a u.property (3/2) (by norm_num)
  have han : a.2≠0 := by
    intro h
    have hf := u.property.2.2
    rw [show u.val.2=0 from h,F.zero _ u.property.1] at hf
    norm_num at hf
  have hy : y∈actualContactShellLocus F :=
    ⟨⟨u.property.1,tangentScaled _ _ _ u.property.2.1,smul_ne_zero (by norm_num) han⟩,
      by rw [hrad];norm_num⟩
  have hyU : actualContactShellNormalize F ⟨y,hy⟩∈U := by
    have he : actualContactShellNormalize F ⟨y,hy⟩=u := Subtype.ext hnorm
    rwa [he]
  let i := contactHemisphereTag y.1
  let C := contactShellChart n i
  let W := actualContactChartWrite C
  have hyC := contactHemisphereChartCovers y.1 hy.1.1
  let p := actualChartPhaseRead C y
  have hpW : W p=y := actualContactChartWriteRead C y hyC hy.1.2.1
  have hpq : p.1∈C.U := by dsimp [p,C];cases i <;> exact mem_univ _
  have hpv : p.2≠0 := by
    intro h
    have hv := congrArg Prod.snd hpW
    change fderiv ℝ C.X p.1 p.2=y.2 at hv
    rw [h,map_zero] at hv
    exact hy.1.2.2 hv.symm
  let A := contactUnitNormalizedPreimage F U
  have hA := contactUnitNormalizedPreimageMeasurable F U hU.measurableSet
  have hW := contactShellChartWriteContinuous (n:=n) i
  have hR : ContinuousAt (fun z=>actualContactRadius F (W z)) p := by
    exact (actualContactRadiusSmooth F (W p) (by rw [hpW];exact hy.1)).continuousAt.comp
      hW.continuousAt
  obtain ⟨O,hO,hOeq⟩ := isOpen_induced_iff.mp hU
  have hAO : a∈O := by rw [←hOeq] at hu;exact hu
  have hNO : ContinuousAt (fun z=>actualContactUnitNormalize F (W z)) p :=
    (actualContactUnitNormalizeSmooth F (W p) (by rw [hpW];exact hy.1)).continuousAt.comp
      hW.continuousAt
  have hnormp : actualContactUnitNormalize F (W p)∈O := by rw [hpW,hnorm];exact hAO
  have hnear : ∀ᶠ z in nhds p,z.1∈C.U ∧ z.2≠0 ∧ W z∈actualContactShellLocus F ∧ W z∈A := by
    have hR0 : actualContactRadius F (W p)∈Ioo (1:ℝ) 2 := by rw [hpW,hrad];norm_num
    filter_upwards [continuous_fst.continuousAt.eventually (C.openU.mem_nhds hpq),
      continuous_snd.continuousAt.eventually_ne hpv,
      hR.eventually (isOpen_Ioo.mem_nhds hR0),hNO.eventually (hO.mem_nhds hnormp)] with z hzq hzv hzr hzO
    have hs := actualContactChartWriteSlit C z.1 z.2 hzq hzv
    have hz : W z∈actualContactShellLocus F := ⟨hs,hzr.1.le,hzr.2.le⟩
    refine ⟨hzq,hzv,hz,⟨⟨W z,hz⟩,?_,rfl⟩⟩
    rw [←hOeq]
    exact hzO
  let d := |(gMatrix (chartEnergy F C) p.1 p.2).det|
  have hd : 0<d := abs_pos.mpr (actualChartMatrixDet F C p.1 p.2 hpq hpv)
  have hdet := (smoothMatrixDet (fun z : ChartPhase n=>gMatrix (chartEnergy F C) z.1 z.2) p
    (localGMatrixEntriesSmooth _ p.1 p.2 (actualChartEnergyJointSmooth F C p.1 p.2 hpq hpv))).continuousAt.abs
  have hpositive : ∀ᶠ z in nhds p,d/2 < |(gMatrix (chartEnergy F C) z.1 z.2).det| :=
    hdet.eventually (isOpen_Ioi.mem_nhds (show d ∈ Ioi (d/2) from half_lt_self hd))
  obtain ⟨V,hV,hopen,hVp⟩ := mem_nhds_iff.mp (Filter.inter_mem hnear hpositive)
  have hvol : 0<(volume : Measure (ChartPhase n)) V :=
    hopen.measure_pos volume ⟨p,hVp⟩
  have hmass := contactShellLocalMassLower F C V hopen.measurableSet A hA hW
    (fun z hz=>(hV hz).1)
  have hl : ENNReal.ofReal (d/2)*volume V≤
      ∫⁻ z in V,actualChartSymplecticDensity F C z := by
    rw [←setLIntegral_const (s:=V)]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz
    exact ENNReal.ofReal_le_ofReal (hV hz).2.le
  exact ((ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (half_pos hd)).ne' hvol.ne').trans_le hl).trans_le hmass

end
end HomogeneousRanders
