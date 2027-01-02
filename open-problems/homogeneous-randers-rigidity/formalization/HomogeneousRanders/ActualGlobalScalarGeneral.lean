import HomogeneousRanders.ActualNormalBaseJacobi
import HomogeneousRanders.ActualGlobalScalarCurvature
import HomogeneousRanders.ActualScalarConjugateEquivalence
import HomogeneousRanders.GlobalScalarJacobiSolution

/-! The genuine scalar curvature along any original geodesic,
without a preselected globally nonvanishing Killing field.
At each time a genuine locally nonzero normal Jacobi field is
produced by the actual initial-base variation. Uniqueness of
the scalar eigenvalue and chart invariance register this
coefficient globally. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

theorem actualChartScalarFieldIndependent {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (γ J K : ℝ→Vec ι)
    (hγ : UnitGeodesic n F γ) (hJ : NormalJacobi n F γ J) (hK : NormalJacobi n F γ K)
    (hflag : ScalarFlag n F) (t : ℝ) (ht : γ t∈C.X '' C.U) (hJn : J t≠0) (hKn : K t≠0) :
    actualChartCurvatureAlongField F C γ J t=actualChartCurvatureAlongField F C γ K t := by
  let j := fderiv ℝ C.Y (γ t) (J t)
  have hjn : j≠0 := by
    intro h
    have hJ' := chartJacobiLiftActual F C γ J hJ t ht
    change fderiv ℝ C.X (C.Y (γ t)) j=J t at hJ'
    rw [h,map_zero] at hJ'
    exact hJn hJ'.symm
  have hn := actualChartJacobiNormal F C γ J hγ hJ t ht
  have h1 := actualChartCurvatureAlongFieldSpec F C γ J hγ hJ hflag t ht hJn j hn
  have h2 := actualChartCurvatureAlongFieldSpec F C γ K hγ hK hflag t ht hKn j hn
  exact (smul_left_injective ℝ hjn) (h1.symm.trans h2)

def actualChosenNormalJacobi {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hflag : ScalarFlag n F) (hn : 2≤n)
    (γ : ℝ→Vec ι) (hγ : UnitGeodesic n F γ) (t : ℝ) : ℝ→Vec ι :=
  Classical.choose (actualNormalJacobiNonzeroAtAnyTime F hflag.1 hn γ hγ t)

theorem actualChosenNormalJacobiSpec {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hflag : ScalarFlag n F) (hn : 2≤n)
    (γ : ℝ→Vec ι) (hγ : UnitGeodesic n F γ) (t : ℝ) :
    NormalJacobi n F γ (actualChosenNormalJacobi F hflag hn γ hγ t) ∧
      actualChosenNormalJacobi F hflag hn γ hγ t t≠0 :=
  Classical.choose_spec (actualNormalJacobiNonzeroAtAnyTime F hflag.1 hn γ hγ t)

def actualGlobalScalarGeneral {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hflag : ScalarFlag n F) (hn : 2≤n)
    (γ : ℝ→Vec ι) (hγ : UnitGeodesic n F γ) (t : ℝ) : ℝ :=
  actualChartCurvatureAlongField F
    (actualCurveChosenChart hflag.1 γ (fun t=>(hγ.2.1 t).1) t)
    γ (actualChosenNormalJacobi F hflag hn γ hγ t) t

theorem actualGlobalScalarGeneralSpec {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hflag : ScalarFlag n F) (hn : 2≤n)
    (γ J : ℝ→Vec ι) (hγ : UnitGeodesic n F γ) (hJ : NormalJacobi n F γ J)
    (C : SphereChart ι n) (t : ℝ) (ht : γ t∈C.X '' C.U) (hJn : J t≠0) :
    actualGlobalScalarGeneral F hflag hn γ hγ t=actualChartCurvatureAlongField F C γ J t := by
  let D := actualCurveChosenChart hflag.1 γ (fun t=>(hγ.2.1 t).1) t
  let K := actualChosenNormalJacobi F hflag hn γ hγ t
  obtain ⟨hK,hKn⟩ := actualChosenNormalJacobiSpec F hflag hn γ hγ t
  have hd := actualCurveChosenChartMember hflag.1 γ (fun t=>(hγ.2.1 t).1) t
  unfold actualGlobalScalarGeneral
  exact (actualChartCurvatureAlongFieldEq F D C γ K hγ hK hflag t hd ht hKn).trans
    (actualChartScalarFieldIndependent F C γ K J hγ hK hJ hflag t ht hKn hJn)

theorem actualGlobalScalarGeneralSmooth {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hflag : ScalarFlag n F) (hn : 2≤n)
    (γ : ℝ→Vec ι) (hγ : UnitGeodesic n F γ) :
    ContDiff ℝ ∞ (actualGlobalScalarGeneral F hflag hn γ hγ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  let C := actualCurveChosenChart hflag.1 γ (fun t=>(hγ.2.1 t).1) t
  have hC := actualCurveChosenChartMember hflag.1 γ (fun t=>(hγ.2.1 t).1) t
  let J := actualChosenNormalJacobi F hflag hn γ hγ t
  obtain ⟨hJ,hJn⟩ := actualChosenNormalJacobiSpec F hflag hn γ hγ t
  have hs := actualChartCurvatureAlongFieldSmooth F C γ J hγ hJ t hC hJn
  obtain ⟨V,hV,himage⟩ := C.relativelyOpen
  have htV : γ t∈V := by rw [himage] at hC;exact hC.1
  have hnear : actualChartCurvatureAlongField F C γ J =ᶠ[nhds t]
      actualGlobalScalarGeneral F hflag hn γ hγ := by
    filter_upwards [hγ.1.continuous.continuousAt.eventually (hV.mem_nhds htV),
      hJ.1.continuous.continuousAt.eventually_ne hJn] with r hr hj
    have hrC : γ r∈C.X '' C.U := by rw [himage];exact ⟨hr,(hγ.2.1 r).1⟩
    exact (actualGlobalScalarGeneralSpec F hflag hn γ J hγ hJ C r hrC hj).symm
  exact hs.congr_of_eventuallyEq hnear.symm

theorem actualGlobalScalarNormalOperatorGeneral {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hflag : ScalarFlag n F) (hn : 2≤n)
    (γ : ℝ→Vec ι) (hγ : UnitGeodesic n F γ) (C : SphereChart ι n)
    (t : ℝ) (ht : γ t∈C.X '' C.U) :
    let q := fun r=>C.Y (γ r)
    let v := deriv q
    let L := chartEnergy F C
    ∀ u,bilinear (gMatrix L (q t) (v t)) (v t) u=0 →
      matrixAct (curvatureMatrix L (q t) (v t)) u=actualGlobalScalarGeneral F hflag hn γ hγ t • u := by
  let J := actualChosenNormalJacobi F hflag hn γ hγ t
  obtain ⟨hJ,hJn⟩ := actualChosenNormalJacobiSpec F hflag hn γ hγ t
  dsimp only;intro u hu
  rw [actualGlobalScalarGeneralSpec F hflag hn γ J hγ hJ C t ht hJn]
  exact actualChartCurvatureAlongFieldSpec F C γ J hγ hJ hflag t ht hJn u hu

theorem actualGeneralScalarFundamental {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hflag : ScalarFlag n F) (hn : 2≤n)
    (γ : ℝ→Vec ι) (hγ : UnitGeodesic n F γ) :
    ∃ f fp g gp : ℝ→ℝ,
      let κ := actualGlobalScalarGeneral F hflag hn γ hγ
      f 0=1 ∧ fp 0=0 ∧ g 0=0 ∧ gp 0=1 ∧
      (∀ t,HasDerivAt f (fp t) t) ∧ (∀ t,HasDerivAt fp (-κ t*f t) t) ∧
      (∀ t,HasDerivAt g (gp t) t) ∧ (∀ t,HasDerivAt gp (-κ t*g t) t) ∧
      (∀ t,f t*gp t-fp t*g t=1) ∧
      (∀ t,ConjugateAt n F γ t ↔ g t=0) := by
  let κ := actualGlobalScalarGeneral F hflag hn γ hγ
  have hs := actualGlobalScalarGeneralSmooth F hflag hn γ hγ
  obtain ⟨f,fp,g,gp,hf0,hfp0,hg0,hgp0,hf,hfp,hg,hgp,hW⟩ :=
    actualGlobalScalarJacobiFundamentalPair κ hs.continuous
  obtain ⟨J,hJ,hJ0⟩ := actualNormalJacobiNonzeroAtAnyTime F hflag.1 hn γ hγ 0
  have hκ := actualGlobalScalarNormalOperatorGeneral F hflag hn γ hγ
  exact ⟨f,fp,g,gp,hf0,hfp0,hg0,hgp0,hf,hfp,hg,hgp,hW,
    fun t=>actualScalarConjugateIff F γ J hγ hJ hflag.1 hJ0 κ f fp g gp hs hκ
      hf0 hfp0 hg0 hgp0 hf hfp hg hgp hW t⟩

end
end HomogeneousRanders
