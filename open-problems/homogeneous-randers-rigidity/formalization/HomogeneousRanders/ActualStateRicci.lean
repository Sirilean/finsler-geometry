import HomogeneousRanders.ActualRicciUnitChartInvariant

/-! Canonical Ricci trace registration and continuity on the
actual Finsler unit tangent space, with no scalar curvature
hypothesis. The chart trace definition is shown to be a singleton,
not treated as an arbitrary supremum. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set
open scoped BigOperators ContDiff

theorem actualUnitRicciAtCharts {n : ℕ} (F : SphereMetric (Fin (n+1)))
    (hAtlas : HasAtlas (ι:=Fin (n+1)) n)
    (x y : Vec (Fin (n+1))) (hx : OnSphere x) (hy : Tangent x y) (hunit : F.F x y=1)
    (C D : SphereChart (Fin (n+1)) n) (q v r w : Vec (Fin n))
    (hq : q∈C.U) (hr : r∈D.U) (hC : C.X q=x) (hD : D.X r=x)
    (hv : fderiv ℝ C.X q v=y) (hw : fderiv ℝ D.X r w=y) :
    RicciTrace (chartEnergy F C) q v=RicciTrace (chartEnergy F D) r w := by
  obtain ⟨γ,hγ,hγ0,hγd⟩ := actualGlobalUnitGeodesic F hAtlas x y hx hy hunit
  have hct : γ 0∈C.X '' C.U := ⟨q,hq,hC.trans hγ0.symm⟩
  have hdt : γ 0∈D.X '' D.U := ⟨r,hr,hD.trans hγ0.symm⟩
  have hq0 : C.Y (γ 0)=q := by rw [hγ0,←hC,C.leftInverse q hq]
  have hr0 : D.Y (γ 0)=r := by rw [hγ0,←hD,D.leftInverse r hr]
  have hqv := (geodesicChartVelocity F C γ hγ 0 hct).2.2.1
  have hrv := (geodesicChartVelocity F D γ hγ 0 hdt).2.2.1
  dsimp only at hqv hrv
  rw [hq0,hγd] at hqv
  rw [hr0,hγd] at hrv
  have hv' : deriv (fun t=>C.Y (γ t)) 0=v :=
    chartTangentInjective C q hq (hqv.trans hv.symm)
  have hw' : deriv (fun t=>D.Y (γ t)) 0=w :=
    chartTangentInjective D r hr (hrv.trans hw.symm)
  have h := actualUnitRicciTraceInvariant F hAtlas γ hγ C D hct hdt
  rwa [hq0,hr0,hv',hw'] at h

theorem actualStateRicciRegistration {n : ℕ} (F : SphereMetric (Fin (n+1)))
    (hAtlas : HasAtlas (ι:=Fin (n+1)) n)
    (z : UnitTangent F) (C : SphereChart (Fin (n+1)) n) (q v : Vec (Fin n))
    (hq : q∈C.U) (hx : C.X q=z.val.1) (hv : fderiv ℝ C.X q v=z.val.2) :
    stateRicci F z=RicciTrace (chartEnergy F C) q v := by
  unfold stateRicci
  have hSet : {s : ℝ | ∃ (D : SphereChart (Fin (n+1)) n) (r w : Vec (Fin n)),
      r∈D.U ∧ D.X r=z.val.1 ∧ fderiv ℝ D.X r w=z.val.2 ∧
      s=RicciTrace (chartEnergy F D) r w}=
      {RicciTrace (chartEnergy F C) q v} := by
    ext s
    constructor
    · rintro ⟨D,r,w,hr,hD,hw,rfl⟩
      exact Set.mem_singleton_iff.mpr (actualUnitRicciAtCharts F hAtlas z.val.1 z.val.2
        z.property.1 z.property.2.1 z.property.2.2 D C r w q v hr hq hD hx hw hv)
    · intro hs
      have h := Set.mem_singleton_iff.mp hs
      exact ⟨C,q,v,hq,hx,hv,h⟩
  rw [hSet,csSup_singleton]

theorem actualStateRicciContinuous {n : ℕ} (F : SphereMetric (Fin (n+1)))
    (hAtlas : HasAtlas (ι:=Fin (n+1)) n) : Continuous (stateRicci F) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨C,q,hq,hC⟩ := hAtlas z.val.1 z.property.1
  obtain ⟨v,hv,_⟩ := C.tangentBijective q hq z.val.2 (by rw [hC];exact z.property.2.1)
  have hvN : v≠0 := by
    intro h
    rw [h,map_zero] at hv
    have hunit := z.property.2.2
    rw [←hv,F.zero _ z.property.1] at hunit
    norm_num at hunit
  let f := fun z : UnitTangent F=>RicciTrace (chartEnergy F C) (C.Y z.val.1)
      (fderiv ℝ C.Y z.val.1 z.val.2)
  have hq' : C.Y z.val.1=q := by rw [←hC,C.leftInverse q hq]
  have hv' : fderiv ℝ C.Y z.val.1 z.val.2=v := by
    rw [←hC,←hv,chartDifferentialLeftInverse C q v hq]
  have hi : z.val.1∈C.X '' C.U := ⟨q,hq,hC⟩
  have hY := C.smoothY.contDiffAt (C.YdomainOpen.mem_nhds (C.imageInYdomain hi))
  have hstate : ContDiffAt ℝ ∞ (fun w : Vec (Fin (n+1))×Vec (Fin (n+1))=>
      (C.Y w.1,fderiv ℝ C.Y w.1 w.2)) z.val :=
    (hY.comp z.val contDiffAt_fst).prodMk
      (((hY.fderiv_right (by simp)).comp z.val contDiffAt_fst).clm_apply contDiffAt_snd)
  have hf : ContinuousAt f z := by
    have h := ContDiffAt.sum (s:=Finset.univ) (fun i hi=>
      (actualCurvatureEntriesSmooth F C (C.Y z.val.1) (fderiv ℝ C.Y z.val.1 z.val.2)
        (by rwa [hq']) (by rwa [hv']) i i).comp z.val hstate)
    exact h.continuousAt.comp continuous_subtype_val.continuousAt
  obtain ⟨U,hU,himage⟩ := C.relativelyOpen
  have hzU : z.val.1∈U := by rw [himage] at hi;exact hi.1
  have heq : stateRicci F=ᶠ[nhds z] f := by
    filter_upwards [(continuous_fst.comp continuous_subtype_val).continuousAt.eventually (hU.mem_nhds hzU)] with p hp
    have hI : p.val.1∈C.X '' C.U := by rw [himage];exact ⟨hp,p.property.1⟩
    have hQ := chartInverseInDomain C _ hI
    have hX := C.rightInverse _ hI
    obtain ⟨w,hw,_⟩ := C.tangentBijective (C.Y p.val.1) hQ p.val.2
      (by rw [hX];exact p.property.2.1)
    have hw' : fderiv ℝ C.Y p.val.1 p.val.2=w := by
      rw [←hX,←hw,chartDifferentialLeftInverse C _ _ hQ]
    unfold f
    rw [hw']
    exact actualStateRicciRegistration F hAtlas p C _ w hQ hX hw
  exact hf.congr_of_eventuallyEq heq

end
end HomogeneousRanders
