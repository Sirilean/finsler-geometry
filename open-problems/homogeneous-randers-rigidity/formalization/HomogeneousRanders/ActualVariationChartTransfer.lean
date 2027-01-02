import HomogeneousRanders.ActualGlobalVariationalFlow

/-! Natural transformation of the true first variation.
The equality of the two fields is required only along actual
nearby initial-data trajectories in the unit locus. Its
directional derivative is justified by the actual initial
curve; equality on an ambient open set is not assumed. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

theorem actualDirectionalVariationTransform
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : E→E) (B : G→G) (ψ : E→G)
    (z W : ℝ→E) (c : ℝ→E) (t : ℝ)
    (hz : HasDerivAt z (A (z t)) t)
    (hW : HasDerivAt W (fderiv ℝ A (z t) (W t)) t)
    (hc0 : c 0=z t) (hc : HasDerivAt c (W t) 0)
    (hA : DifferentiableAt ℝ A (z t))
    (hB : DifferentiableAt ℝ B (ψ (z t)))
    (hψ : ContDiffAt ℝ ∞ ψ (z t))
    (hEq : (fun s => fderiv ℝ ψ (c s) (A (c s)))
      =ᶠ[nhds 0] (fun s => B (ψ (c s)))) :
    HasDerivAt (fun r => fderiv ℝ ψ (z r) (W r))
      (fderiv ℝ B (ψ (z t)) (fderiv ℝ ψ (z t) (W t))) t := by
  have hDψ := (show ContDiffAt ℝ ∞ (fderiv ℝ ψ) (z t) from hψ.fderiv_right (by simp)).differentiableAt (by simp)
  have ht := (hDψ.hasFDerivAt.comp_hasDerivAt t hz).clm_apply hW
  have hcA : HasDerivAt (fun s => A (c s))
      (fderiv ℝ A (z t) (W t)) 0 := by
    rw [←hc0] at hA
    simpa [hc0] using hA.hasFDerivAt.comp_hasDerivAt 0 hc
  have hd1 : HasDerivAt (fun s => fderiv ℝ ψ (c s) (A (c s)))
      ((fderiv ℝ (fderiv ℝ ψ) (z t) (W t)) (A (z t))+
        fderiv ℝ ψ (z t) (fderiv ℝ A (z t) (W t))) 0 := by
    have hDψ' := hDψ
    rw [←hc0] at hDψ'
    simpa [hc0] using (hDψ'.hasFDerivAt.comp_hasDerivAt 0 hc).clm_apply hcA
  have hdψ : HasDerivAt (fun s=>ψ (c s)) (fderiv ℝ ψ (z t) (W t)) 0 := by
    have h := hψ.differentiableAt (by simp)
    rw [←hc0] at h ⊢
    exact h.hasFDerivAt.comp_hasDerivAt 0 hc
  have hd2 : HasDerivAt (fun s => B (ψ (c s)))
      (fderiv ℝ B (ψ (z t)) (fderiv ℝ ψ (z t) (W t))) 0 := by
    rw [←hc0] at hB ⊢
    simpa [hc0] using hB.hasFDerivAt.comp_hasDerivAt 0 hdψ
  have he := (hd1.congr_of_eventuallyEq hEq.symm).unique hd2
  have hsym := hψ.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))
    (A (z t)) (W t)
  unfold Function.comp at ht
  rw [hsym,he] at ht
  exact ht

def actualChartPhaseRead {ι : Type*} [Fintype ι] {n : ℕ}
    (C : SphereChart ι n) (z : Vec ι×Vec ι) : Vec (Fin n)×Vec (Fin n) :=
  (C.Y z.1,fderiv ℝ C.Y z.1 z.2)

def actualChartPhaseField {n : ℕ} (L : LocalL n) (p : Vec (Fin n)×Vec (Fin n)) :
    Vec (Fin n)×Vec (Fin n) :=
  (p.2,(-2:ℝ) • spray L p.1 p.2)

theorem actualChartPhaseReadSmooth {ι : Type*} [Fintype ι] {n : ℕ}
    (C : SphereChart ι n) (z : Vec ι×Vec ι) (hz : z.1∈C.X '' C.U) :
    ContDiffAt ℝ ∞ (actualChartPhaseRead C) z := by
  have hY := C.smoothY.contDiffAt (C.YdomainOpen.mem_nhds (C.imageInYdomain hz))
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ C.Y) z.1 := hY.fderiv_right (by simp)
  exact (hY.comp z contDiffAt_fst).prodMk ((hD.comp z contDiffAt_fst).clm_apply contDiffAt_snd)

theorem actualChartPhasePushforward {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hAtlas : HasAtlas (ι:=ι) n) (C : SphereChart ι n)
    (z : Vec ι×Vec ι) (hz : z∈finslerUnitTangentLocus F)
    (hchart : z.1∈C.X '' C.U) :
    fderiv ℝ (actualChartPhaseRead C) z (intrinsicAmbientField F hAtlas z)=
      actualChartPhaseField (chartEnergy F C) (actualChartPhaseRead C z) := by
  let q := C.Y z.1
  let v := fderiv ℝ C.Y z.1 z.2
  have hq : q∈C.U := chartInverseInDomain C _ hchart
  have hbase : C.X q=z.1 := C.rightInverse _ hchart
  obtain ⟨Q,V,hQ0,hV0,ε,hε,hlocal⟩ := actualLocalUnitGeodesic F C q z.1 z.2
    hq hbase hz.2.1 hz.2.2
  let W := fun t=> (C.X (Q t),fderiv ℝ C.X (Q t) (V t))
  have h0 : (0:ℝ)∈Set.Ioo (-ε) ε := ⟨by linarith,hε⟩
  obtain ⟨hqt,hvt,hQd,hVd,hmem,hXd⟩ := hlocal 0 h0
  have hW0 : W 0=z := by unfold W;rw [hQ0,hbase,hV0]
  have hWd := hXd.prodMk (chartAmbientVelocityDerivative F C Q V 0 hqt hQd hVd)
  have hd : HasDerivAt W (intrinsicAmbientField F hAtlas z) 0 := by
    rw [intrinsicAmbientFieldOnChart F hAtlas C z hz hchart]
    change HasDerivAt W (z.2,chartAmbientAcceleration F C q v) 0
    have hv0 : V 0=v := by
      have h := congrArg (fderiv ℝ C.Y (C.X q)) hV0
      rw [chartDifferentialLeftInverse C q _ hq,hbase] at h
      exact h
    rw [hv0] at hV0
    simpa [W,hQ0,hV0,hv0] using hWd
  have hψ := (actualChartPhaseReadSmooth C z hchart).differentiableAt (by simp)
  have hdψ : HasDerivAt (fun t=>actualChartPhaseRead C (W t))
    (fderiv ℝ (actualChartPhaseRead C) z (intrinsicAmbientField F hAtlas z)) 0 := by
    rw [←hW0] at hψ
    simpa [hW0] using hψ.hasFDerivAt.comp_hasDerivAt 0 hd
  have he : (fun t=>actualChartPhaseRead C (W t))=ᶠ[nhds 0] (fun t=>(Q t,V t)) := by
    filter_upwards [Ioo_mem_nhds h0.1 h0.2] with t ht
    have hq' := (hlocal t ht).1
    change (C.Y (C.X (Q t)),fderiv ℝ C.Y (C.X (Q t)) (fderiv ℝ C.X (Q t) (V t)))=_
    rw [C.leftInverse _ hq',chartDifferentialLeftInverse C _ _ hq']
  have hh := (hdψ.congr_of_eventuallyEq he.symm).unique (hQd.prodMk hVd)
  change _=(V 0,(-2:ℝ) • spray (chartEnergy F C) (Q 0) (V 0)) at hh
  have hv0 : V 0=v := by
    have h := congrArg (fderiv ℝ C.Y (C.X q)) hV0
    rw [chartDifferentialLeftInverse C q _ hq,hbase] at h
    exact h
  simpa [actualChartPhaseRead,actualChartPhaseField,q,v,hQ0,hv0] using hh

end
end HomogeneousRanders
