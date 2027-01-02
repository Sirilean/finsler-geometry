import HomogeneousRanders.ActualZeroInitialJacobi

/-! Exact equivalence of scalar sine zeros and true conjugate
times along a geodesic with a nonzero normal Jacobi field.
The reverse direction is furnished by the actual zero-initial
field just constructed, not by adding a definition of zeros. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

theorem actualScalarSineZeroImpliesConjugate {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (γ J : ℝ → Vec ι) (hγ : UnitGeodesic n F γ)
    (hJ : NormalJacobi n F γ J) (hAtlas : HasAtlas (ι:=ι) n) (hJ0 : J 0≠0)
    (κ g gp : ℝ → ℝ) (hκs : ContDiff ℝ ∞ κ)
    (hg : ∀ t, HasDerivAt g (gp t) t) (hgp : ∀ t, HasDerivAt gp (-κ t*g t) t)
    (hg0 : g 0=0) (hgp0 : gp 0=1)
    (hκ : ∀ C : SphereChart ι n, ∀ t, γ t∈C.X '' C.U →
      let q := fun r => C.Y (γ r)
      let v := deriv q
      let L := chartEnergy F C
      ∀ w, bilinear (gMatrix L (q t) (v t)) (v t) w=0 →
        matrixAct (curvatureMatrix L (q t) (v t)) w=κ t • w)
    (T : ℝ) (hT : g T=0) : ConjugateAt n F γ T := by
  let Z := actualZeroInitialJacobiField F γ J hγ hAtlas g gp
  have hZ := actualZeroInitialJacobiFieldSpec F γ J hγ hJ hAtlas κ g gp hκs hg hgp hκ
  obtain ⟨hZ0,hZd0⟩ := actualZeroInitialJacobiInitial F γ J hγ hJ hAtlas κ g gp hκs hg hgp hg0 hgp0
  have hZT : Z T=0 := by simp [Z,actualZeroInitialJacobiField,hT]
  exact ⟨Z,hZ,hZ0,hZT,by rwa [hZd0]⟩

theorem actualScalarConjugateIff {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (γ J : ℝ → Vec ι) (hγ : UnitGeodesic n F γ)
    (hJ : NormalJacobi n F γ J) (hAtlas : HasAtlas (ι:=ι) n) (hJ0 : J 0≠0)
    (κ f fp g gp : ℝ → ℝ) (hκs : ContDiff ℝ ∞ κ)
    (hκ : ∀ C : SphereChart ι n, ∀ t, γ t∈C.X '' C.U →
       let q := fun r => C.Y (γ r)
       let v := deriv q
       let L := chartEnergy F C
       ∀ u, bilinear (gMatrix L (q t) (v t)) (v t) u=0 →
       matrixAct (curvatureMatrix L (q t) (v t)) u=κ t • u)
    (hf0 : f 0=1) (hfp0 : fp 0=0) (hg0 : g 0=0) (hgp0 : gp 0=1)
    (hf : ∀ t, HasDerivAt f (fp t) t)
    (hfp : ∀ t, HasDerivAt fp (-κ t*f t) t)
    (hg : ∀ t, HasDerivAt g (gp t) t)
    (hgp : ∀ t, HasDerivAt gp (-κ t*g t) t)
    (hW : ∀ t, f t*gp t-fp t*g t=1) (T : ℝ) :
    ConjugateAt n F γ T ↔ g T=0 := by
  exact ⟨actualScalarConjugateImpliesSineZero F γ hγ hAtlas κ f fp g gp hκ
    hf0 hfp0 hg0 hgp0 hf hfp hg hgp hW T,
    actualScalarSineZeroImpliesConjugate F γ J hγ hJ hAtlas hJ0 κ g gp hκs hg hgp hg0 hgp0 hκ T⟩

theorem scalarFirstZeroPositive (g gp : ℝ → ℝ) (T : ℝ)
    (hT : 0<T) (hg0 : g 0=0) (hgp0 : gp 0=1)
    (hg : ∀ t, HasDerivAt g (gp t) t)
    (hno : ∀ t, 0<t → t<T → g t≠0) :
    ∀ t, 0<t → t<T → 0<g t := by
  have _ := hT.ne'
  have hpos := initialScalarJacobiPositive g (by simpa [hgp0] using hg 0) hg0
  intro t ht htT
  obtain ⟨r,hr,hnear⟩ := Metric.mem_nhdsWithin_iff.mp hpos
  let s := min (r/2) (t/2)
  have hs : 0<s := lt_min (by positivity) (by positivity)
  have hst : s<t := (min_le_right _ _).trans_lt (by linarith)
  have hsball : s∈Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hs]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hgs : 0<g s := hnear ⟨hsball,hs⟩
  by_contra! h
  have hgC : Continuous g := continuous_iff_continuousAt.mpr (fun r => (hg r).continuousAt)
  have him := intermediate_value_Icc' hst.le hgC.continuousOn (show (0:ℝ)∈Set.Icc (g t) (g s) from ⟨h,hgs.le⟩)
  obtain ⟨u,hu,hgu⟩ := him
  exact hno u (hs.trans_le hu.1) (hu.2.trans_lt htT) hgu

end
end HomogeneousRanders
