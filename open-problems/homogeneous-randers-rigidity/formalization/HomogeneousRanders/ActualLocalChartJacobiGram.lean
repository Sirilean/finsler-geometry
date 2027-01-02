import HomogeneousRanders.ActualLocalScalarCurvature

/-! The common local scalar Gram for every genuine normal Jacobi
field along one geodesic. The common interval is chosen before
the pair of Jacobi fields, from the chart and scalar ODE only. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology

theorem eventuallyAtZeroSymmetricInterval (p : ℝ → Prop)
    (h : ∀ᶠ t in nhds (0:ℝ), p t) :
    ∃ ε>0, ∀ t∈Set.Ioo (-ε) ε, p t := by
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨ε,hε,?_⟩
  intro t ht
  apply he
  simpa [Real.dist_eq,abs_lt] using ht

theorem eventuallyAtZeroRightInterval (p : ℝ → Prop)
    (h : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), p t) :
    ∃ ε>0, ∀ t∈Set.Ioo 0 ε, p t := by
  have he : ∀ᶠ t in nhds (0:ℝ), t∈Set.Ioi 0 → p t :=
    eventually_nhdsWithin_iff.mp h
  obtain ⟨ε,hε,h0⟩ := eventuallyAtZeroSymmetricInterval _ he
  exact ⟨ε,hε,fun t ht => h0 t ⟨by linarith [ht.1],ht.2⟩ ht.1⟩

theorem actualLocalAllChartJacobiGram {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (hn : 2≤n)
    (γ : ℝ → Vec ι) (hγ : UnitGeodesic n F γ)
    (hflag : ScalarFlag n F) (ht : γ 0∈C.X '' C.U) :
    let q := fun r => C.Y (γ r)
    let v := deriv q
    let L := chartEnergy F C
    let G := fun r => gMatrix L (q r) (v r)
    ∃ s : ℝ → ℝ, ∃ δ>0,
      (∀ t∈Set.Ioo 0 δ, 0<s t) ∧
      ∀ J K : ℝ → Vec ι, NormalJacobi n F γ J → NormalJacobi n F γ K →
      J 0=0 → K 0=0 →
      let j := fun r => fderiv ℝ C.Y (γ r) (J r)
      let k := fun r => fderiv ℝ C.Y (γ r) (K r)
      ∀ t∈Set.Ioo 0 δ, γ t∈C.X '' C.U ∧
        bilinear (G t) (j t) (k t)=s t^2*bilinear (G 0) (deriv j 0) (deriv k 0) := by
  let q := fun r => C.Y (γ r)
  let v := deriv q
  let L := chartEnergy F C
  let G := fun r => gMatrix L (q r) (v r)
  let N := fun r => sprayVerticalMatrix L (q r) (v r)
  obtain ⟨κ,hκ,hscalar⟩ := actualLocalScalarCurvature F C hn γ hγ hflag ht
  obtain ⟨s,d,hs0,hd0,ε0,hε0,hode⟩ := localScalarJacobiSolution κ hκ
  obtain ⟨W,hW,himage⟩ := C.relativelyOpen
  have h0W : γ 0∈W := by rw [himage] at ht; exact ht.1
  have hnear : ∀ᶠ t in nhds 0, γ t∈C.X '' C.U := by
    filter_upwards [hγ.1.continuous.continuousAt.eventually (hW.mem_nhds h0W)] with t htw
    rw [himage]
    exact ⟨htw,(hγ.2.1 t).1⟩
  obtain ⟨ε1,hε1,hlocal⟩ := eventuallyAtZeroSymmetricInterval _
      (hnear.and hscalar)
  let ε := min ε0 ε1
  have hε : 0<ε := lt_min hε0 hε1
  have hε0' : ε≤ε0 := min_le_left _ _
  have hε1' : ε≤ε1 := min_le_right _ _
  have hI : ∀ t∈Set.Ioo (-ε) ε, t∈Set.Ioo (-ε0) ε0 ∧
      t∈Set.Ioo (-ε1) ε1 := by
    intro t ht
    exact ⟨⟨by linarith [ht.1],ht.2.trans_le hε0'⟩,
      ⟨by linarith [ht.1],ht.2.trans_le hε1'⟩⟩
  have hsz : HasDerivAt s 1 0 := by
    simpa [hd0] using (hode 0 ⟨by linarith,hε0⟩).1
  obtain ⟨δ0,hδ0,hspos⟩ := eventuallyAtZeroRightInterval _
    (initialScalarJacobiPositive s hsz hs0)
  let δ := min ε δ0
  have hδ : 0<δ := lt_min hε hδ0
  have hδε : δ≤ε := min_le_left _ _
  have hδ0' : δ≤δ0 := min_le_right _ _
  have hpos : ∀ t∈Set.Ioo 0 δ, 0<s t :=
    fun t ht => hspos t ⟨ht.1,ht.2.trans_le hδ0'⟩
  have hchart : ∀ t∈Set.Ioo (-ε) ε, γ t∈C.X '' C.U :=
    fun t ht => (hlocal t (hI t ht).2).1
  have hG : ∀ t∈Set.Ioo (-ε) ε, ∀ i j,
      HasDerivAt (fun r => G r i j) (((N t).transpose*G t+G t*N t) i j) t := by
    intro t ht i j
    have hct := hchart t ht
    obtain ⟨hqt,hqS,_,hvt⟩ := geodesicChartVelocity F C γ hγ t hct
    have hq : HasDerivAt q (v t) t := (hqS.differentiableAt (by simp)).hasDerivAt
    have hv : HasDerivAt v ((-2:ℝ) • spray L (q t) (v t)) t := by
      have hd : ContDiffAt ℝ (⊤ : ℕ∞) v t := (hqS.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
      have he : deriv v t = (-2:ℝ) • spray L (q t) (v t) := hγ.2.2 C t hct
      rw [←he]
      exact (hd.differentiableAt (by simp)).hasDerivAt
    have h := chartMetricEntryAlongGeodesic L q v t i j hq hv
      (actualChartEnergyJointSmooth F C (q t) (v t) hqt hvt)
    rw [←actualCanonicalMetricAlongGeodesic F C q v t hqt hvt hq hv] at h
    exact h
  have hGpos : ∀ t∈Set.Ioo (-ε) ε, ∀ u, u≠0 → 0<bilinear (G t) u u := by
    intro t ht u hu
    obtain ⟨hqt,_,_,hvt⟩ := geodesicChartVelocity F C γ hγ t (hchart t ht)
    exact actualChartMatrixPositive F C (q t) (v t) u hqt hvt hu
  have hfield : ∀ J : ℝ → Vec ι, NormalJacobi n F γ J →
      let j := fun r => fderiv ℝ C.Y (γ r) (J r)
      (∀ t∈Set.Ioo (-ε) ε, HasDerivAt j (deriv j t) t) ∧
      (∀ t∈Set.Ioo (-ε) ε, HasDerivAt (covariantFieldValue N j)
        (-matrixAct (N t) (covariantFieldValue N j t)-κ t • j t) t) := by
    intro J hJ
    let j := fun r => fderiv ℝ C.Y (γ r) (J r)
    constructor
    · intro t ht
      exact ((actualChartJacobiSmooth F C γ J hγ hJ t (hchart t ht)).differentiableAt
        (by simp)).hasDerivAt
    · intro t ht
      have h := actualCanonicalJacobiCovariantDerivative F C γ J hγ hJ t (hchart t ht)
      have hn := actualChartJacobiNormal F C γ J hγ hJ t (hchart t ht)
      have hr := (hlocal t (hI t ht).2).2 (j t) hn
      dsimp only [j] at hr
      dsimp only at h
      rwa [hr] at h
  refine ⟨s,δ,hδ,hpos,?_⟩
  intro J K hJ hK hJ0 hK0
  let j := fun r => fderiv ℝ C.Y (γ r) (J r)
  let k := fun r => fderiv ℝ C.Y (γ r) (K r)
  have hj0 : j 0=0 := by simp [j,hJ0]
  have hk0 : k 0=0 := by simp [k,hK0]
  obtain ⟨hj,hDj⟩ := hfield J hJ
  obtain ⟨hk,hDk⟩ := hfield K hK
  have hgram := localScalarGramFactor G N j k s d κ ε δ hδ hδε hj0 hk0 hs0 hd0
    hG hGpos hj hk hDj hDk (fun t ht => (hode t (hI t ht).1).1)
    (fun t ht => (hode t (hI t ht).1).2) hpos
  dsimp only
  intro t ht
  exact ⟨hchart t ⟨by linarith [ht.1],ht.2.trans_le hδε⟩,hgram t ht⟩

end
end HomogeneousRanders
