import HomogeneousRanders.ActualContactSlitFlowChart

/-! The actual radial-extension flow preserves the one-form in every
overlapping pair of genuine slit phase charts. Combining this with
the already proved exterior derivative and determinant transfer
produces the local Jacobian identity needed for the invariant measure. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set
open scoped ContDiff

theorem actualContactSlitFlowChartHilbert {ι : Type*} [Fintype ι] {n : ℕ}
    {F : SphereMetric ι} {hAtlas : HasAtlas (ι:=ι) n}
    (P : ActualUnitFlowFamily F hAtlas) (C D : SphereChart ι n) (t : ℝ)
    (q v : Vec (Fin n)) (u : ChartPhase n) (hq : q∈C.U) (hv : v≠0)
    (hD : (actualContactSlitFlow P t (actualContactChartWrite C (q,v))).1∈D.X '' D.U) :
    actualChartHilbertCLM (chartEnergy F C) (q,v) u=
      actualChartHilbertCLM (chartEnergy F D) (actualContactChartSlitFlow P C D t (q,v))
        (fderiv ℝ (actualContactChartSlitFlow P C D t) (q,v) u) := by
  let p := (q,v)
  let W := actualContactChartWrite C
  let c := fun s : ℝ=>W (p+s • u)
  let z := W p
  let k := fderiv ℝ W p u
  let N := actualContactUnitNormalize F
  let a := N z
  let b := fderiv ℝ N z k
  let S := actualContactSlitFlow P t
  let y := S z
  let l := fderiv ℝ S z k
  let B := actualContactChartSlitFlow P C D t
  have hp : z∈actualContactSlitLocus := actualContactChartWriteSlit C q v hq hv
  have hline : HasDerivAt (fun s : ℝ=>p+s • u) u 0 := by
    simpa only [one_smul,zero_add] using (hasDerivAt_const (0:ℝ) p).add ((hasDerivAt_id (0:ℝ)).smul_const u)
  have hc0 : c 0=z := by simp [c,z]
  have hW := (actualContactChartWriteSmooth C q v hq).differentiableAt (by simp)
  have hc : HasDerivAt c k 0 := by
    have hW' : HasFDerivAt W (fderiv ℝ W p) (p+(0:ℝ) • u) := by rw [zero_smul,add_zero];exact hW.hasFDerivAt
    exact hW'.comp_hasDerivAt 0 hline
  have hcK : ∀ᶠ s in nhds 0,c s∈actualContactSlitLocus := by
    have hQ : Continuous (fun s : ℝ=>q+s • u.1) := by fun_prop
    have hV : Continuous (fun s : ℝ=>v+s • u.2) := by fun_prop
    filter_upwards [hQ.continuousAt.eventually (C.openU.mem_nhds (by simpa using hq)),
      hV.continuousAt.eventually_ne (by simpa using hv)] with s hsQ hsV
    exact actualContactChartWriteSlit C _ _ hsQ hsV
  have hN := (actualContactUnitNormalizeSmooth F z hp).differentiableAt (by simp)
  have hcn : HasDerivAt (fun s=>N (c s)) b 0 := by
    have hN' : HasFDerivAt N (fderiv ℝ N z) (c 0) := by
      rw [hc0];exact hN.hasFDerivAt
    exact hN'.comp_hasDerivAt 0 hc
  have hcn0 : N (c 0)=a := by rw [hc0]
  have ha := actualContactNormalizeUnit F z hp
  have hcnK : ∀ᶠ s in nhds 0,N (c s)∈finslerUnitTangentLocus F := by
    filter_upwards [hcK] with s hs
    exact actualContactNormalizeUnit F (c s) hs
  have hS := (actualContactSlitFlowSmooth P t z hp).differentiableAt (by simp)
  have hSd : HasDerivAt (fun s=>S (c s)) l 0 := by
    have hS' : HasFDerivAt S (fderiv ℝ S z) (c 0) := by
      rw [hc0];exact hS.hasFDerivAt
    exact hS'.comp_hasDerivAt 0 hc
  have hSd1 : HasDerivAt (fun s=>(actualContactSlitFlow P t (c s)).1) l.1 0 := hSd.fst
  have hvar := actualFamilyVariationFromCurve P a b _ hcn0 hcn t
  have huVar := (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp_hasDerivAt 0 hvar
  have hl1 : l.1=(actualFamilyVariation P a b t).1 := hSd1.unique huVar
  have hlt : Tangent y.1 l.1 := by
    rw [hl1]
    exact actualFamilyVariationTangent P a b ha _ hcn0 hcn hcnK t
  have hy := actualContactSlitFlowInvariant P t z hp
  have hr : D.Y y.1∈D.U := chartInverseInDomain D _ hD
  have hbase : D.X (D.Y y.1)=y.1 := D.rightInverse _ hD
  have htan : Tangent (D.X (D.Y y.1)) y.2 := by rw [hbase];exact hy.2.1
  have htan' : Tangent (D.X (D.Y y.1)) l.1 := by rw [hbase];exact hlt
  have hyV := chartDifferentialInverseOnTangent D _ y.2 hr htan
  have hyU := chartDifferentialInverseOnTangent D _ l.1 hr htan'
  rw [hbase] at hyV hyU
  have hBd : fderiv ℝ B p u=fderiv ℝ (actualChartPhaseRead D) y l := by
    have hh := (actualChartPhaseReadSmooth D y hD).differentiableAt (by simp)
    have he := (hh.hasFDerivAt.comp p (hS.hasFDerivAt.comp p hW.hasFDerivAt)).fderiv
    -- The two fixed coordinate differentials compose as actual maps.
    exact congrArg (fun J : ChartPhase n→L[ℝ]ChartPhase n=>J u) he
  have hB1 : (fderiv ℝ B p u).1=fderiv ℝ D.Y y.1 l.1 := by
    rw [hBd]
    exact actualChartPhaseReadFirstDerivative D y l hD
  have hz1 : k.1=fderiv ℝ C.X q u.1 := actualContactChartWriteDerivativeFirst C q v u hq
  have hcontact := actualContactSlitFlowOnCurve P c hcK k b hc hcn t
  rw [hc0,hSd1.deriv] at hcontact
  have hinput : actualChartHilbertCLM (chartEnergy F C) p u=actualHilbertForm F z k := by
    rw [actualChartHilbertCLMRead]
    unfold actualChartHilbert
    change (∑ i,dY (chartEnergy F C) q v i * u.1 i)=_
    rw [chartMomentumPairingActual F C q v u.1 hq hv]
    change _=fderiv ℝ (energy F.F (C.X q)) (fderiv ℝ C.X q v) k.1
    rw [hz1]
  have hdv : fderiv ℝ D.Y y.1 y.2≠0 := by
    intro h
    rw [h,map_zero] at hyV
    exact hy.2.2 hyV.symm
  have houtput : actualChartHilbertCLM (chartEnergy F D) (B p) (fderiv ℝ B p u)=
      actualHilbertForm F y l := by
    rw [actualChartHilbertCLMRead]
    unfold actualChartHilbert
    change (∑ i,dY (chartEnergy F D) (D.Y y.1) (fderiv ℝ D.Y y.1 y.2) i*
        (fderiv ℝ B p u).1 i)=_
    rw [chartMomentumPairingActual F D _ _ _ hr hdv,hB1,hyV,hyU,hbase]
    rfl
  rw [hinput,houtput]
  exact hcontact.symm

theorem actualContactSlitFlowExterior {ι : Type*} [Fintype ι] {n : ℕ}
    {F : SphereMetric ι} {hAtlas : HasAtlas (ι:=ι) n}
    (P : ActualUnitFlowFamily F hAtlas) (C D : SphereChart ι n) (t : ℝ)
    (q v : Vec (Fin n)) (u w : ChartPhase n) (hq : q∈C.U) (hv : v≠0)
    (hD : (actualContactSlitFlow P t (actualContactChartWrite C (q,v))).1∈D.X '' D.U) :
    let B := actualContactChartSlitFlow P C D t
    actualOneFormExterior (actualChartHilbertCLM (chartEnergy F C)) (q,v) u w=
      actualOneFormExterior (actualChartHilbertCLM (chartEnergy F D)) (B (q,v))
        (fderiv ℝ B (q,v) u) (fderiv ℝ B (q,v) w) := by
  let S := actualContactSlitFlow P t
  let W := actualContactChartWrite C
  let y := S (W (q,v))
  let B := actualContactChartSlitFlow P C D t
  have hy := actualContactSlitFlowInvariant P t _ (actualContactChartWriteSlit C q v hq hv)
  have hr : D.Y y.1∈D.U := chartInverseInDomain D _ hD
  have hbase : D.X (D.Y y.1)=y.1 := D.rightInverse _ hD
  have htan : Tangent (D.X (D.Y y.1)) y.2 := by rw [hbase];exact hy.2.1
  have hyV := chartDifferentialInverseOnTangent D _ y.2 hr htan
  rw [hbase] at hyV
  have hdv : fderiv ℝ D.Y y.1 y.2≠0 := by
    intro h
    rw [h,map_zero] at hyV
    exact hy.2.2 hyV.symm
  apply actualOneFormExteriorPullback
  · exact (actualChartHilbertCLMSmooth F C q v hq hv).differentiableAt (by simp)
  · exact (actualChartHilbertCLMSmooth F D _ _ hr hdv).differentiableAt (by simp)
  · exact actualContactChartSlitFlowSmooth P C D t q v hq hv hD
  · intro a
    obtain ⟨V,hV,himage⟩ := D.relativelyOpen
    have hyV' : y.1∈V := by rw [himage] at hD;exact hD.1
    have hS := (actualContactSlitFlowSmooth P t _ (actualContactChartWriteSlit C q v hq hv)).comp
      (q,v) (actualContactChartWriteSmooth C q v hq)
    have hcont := hS.fst.continuousAt
    filter_upwards [continuous_fst.continuousAt.eventually (C.openU.mem_nhds hq),
      continuous_snd.continuousAt.eventually_ne hv,hcont.eventually (hV.mem_nhds hyV')] with p hp hpn hpV
    have ht : (S (W p)).1∈D.X '' D.U := by
      rw [himage]
      exact ⟨hpV,(actualContactSlitFlowInvariant P t _ (actualContactChartWriteSlit C p.1 p.2 hp hpn)).1⟩
    exact actualContactSlitFlowChartHilbert P C D t p.1 p.2 a hp hpn ht

theorem actualContactSlitFlowDensity {ι : Type*} [Fintype ι] {n : ℕ}
    {F : SphereMetric ι} {hAtlas : HasAtlas (ι:=ι) n}
    (P : ActualUnitFlowFamily F hAtlas) (C D : SphereChart ι n) (t : ℝ)
    (q v : Vec (Fin n)) (hq : q∈C.U) (hv : v≠0)
    (hD : (actualContactSlitFlow P t (actualContactChartWrite C (q,v))).1∈D.X '' D.U) :
    let B := actualContactChartSlitFlow P C D t
    let A := phaseLinearMatrix (fderiv ℝ B (q,v))
    let r := B (q,v)
    |A.det| * |(gMatrix (chartEnergy F D) r.1 r.2).det|=
      |(gMatrix (chartEnergy F C) q v).det| := by
  let y := actualContactSlitFlow P t (actualContactChartWrite C (q,v))
  let B := actualContactChartSlitFlow P C D t
  let r := B (q,v)
  let A := fderiv ℝ B (q,v)
  have hy := actualContactSlitFlowInvariant P t _ (actualContactChartWriteSlit C q v hq hv)
  have hr : r.1∈D.U := chartInverseInDomain D _ hD
  have hbase : D.X r.1=y.1 := D.rightInverse _ hD
  have htan : Tangent (D.X r.1) y.2 := by rw [hbase];exact hy.2.1
  have hv' := chartDifferentialInverseOnTangent D _ y.2 hr htan
  rw [hbase] at hv'
  have hrn : r.2≠0 := by
    intro h
    change fderiv ℝ D.Y y.1 y.2=0 at h
    rw [h,map_zero] at hv'
    exact hy.2.2 hv'.symm
  have hform : ∀ u w,actualChartContactTwoForm (chartEnergy F D) r.1 r.2
      (A u).1 (A u).2 (A w).1 (A w).2=
      actualChartContactTwoForm (chartEnergy F C) q v u.1 u.2 w.1 w.2 := by
    intro u w
    have h := actualContactSlitFlowExterior P C D t q v u w hq hv hD
    change actualOneFormExterior (actualChartHilbertCLM (chartEnergy F C)) (q,v) u w=actualOneFormExterior (actualChartHilbertCLM (chartEnergy F D)) (r.1,r.2) (A u) (A w) at h
    rw [actualChartExteriorReadout F C q v u w hq hv,
      actualChartExteriorReadout F D r.1 r.2 (A u) (A w) hr hrn] at h
    exact h.symm
  exact actualSymplecticDensityChange (chartEnergy F C) (chartEnergy F D)
    q v r.1 r.2 (phaseLinearMatrix A)
    (actualPhaseJacobianCongruence _ _ _ _ _ _ A hform)

end
end HomogeneousRanders
