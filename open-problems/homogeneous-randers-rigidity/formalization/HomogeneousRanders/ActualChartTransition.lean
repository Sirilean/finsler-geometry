import HomogeneousRanders.CrossChartELTransformation

/-! Actual transition maps of the supplied sphere charts, including
their tangent lift identity and exact energy equality. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

def sphereChartTransition {ι : Type*} [Fintype ι] {n : ℕ}
    (C D : SphereChart ι n) : Vec (Fin n) → Vec (Fin n) :=
  fun q => D.Y (C.X q)

theorem chartTransitionNearOverlap {ι : Type*} [Fintype ι] {n : ℕ}
    (C D : SphereChart ι n) (q : Vec (Fin n))
    (hq : q∈C.U) (ht : C.X q∈D.X '' D.U) :
    ∀ᶠ p in nhds q, p∈C.U ∧ C.X p∈D.X '' D.U := by
  obtain ⟨W,hW,himage⟩ := D.relativelyOpen
  have hXW : C.X q∈W := by rw [himage] at ht; exact ht.1
  have hcont := (C.smoothX.contDiffAt (C.openU.mem_nhds hq)).continuousAt
  filter_upwards [C.openU.mem_nhds hq,hcont.eventually (hW.mem_nhds hXW)] with p hp hpW
  exact ⟨hp,by rw [himage]; exact ⟨hpW,C.sphereImage p hp⟩⟩

theorem actualChartTransitionSmooth {ι : Type*} [Fintype ι] {n : ℕ}
    (C D : SphereChart ι n) (q : Vec (Fin n))
    (hq : q∈C.U) (ht : C.X q∈D.X '' D.U) :
    ContDiffAt ℝ ∞ (sphereChartTransition C D) q := by
  exact (D.smoothY.contDiffAt (D.YdomainOpen.mem_nhds (D.imageInYdomain ht))).comp q
    (C.smoothX.contDiffAt (C.openU.mem_nhds hq))

theorem actualChartTransitionTangentLift {ι : Type*} [Fintype ι] {n : ℕ}
    (C D : SphereChart ι n) (q v : Vec (Fin n))
    (hq : q∈C.U) (ht : C.X q∈D.X '' D.U) :
    let a := sphereChartTransition C D
    fderiv ℝ D.X (a q) (fderiv ℝ a q v)=fderiv ℝ C.X q v := by
  let a := sphereChartTransition C D
  have ha := (actualChartTransitionSmooth C D q hq ht).differentiableAt (by simp)
  have hD := (D.smoothX.contDiffAt (D.openU.mem_nhds
    (chartInverseInDomain D (C.X q) ht))).differentiableAt (by simp)
  have hd := hD.hasFDerivAt.comp q ha.hasFDerivAt
  have he : (fun p => D.X (a p))=ᶠ[nhds q] C.X := by
    filter_upwards [chartTransitionNearOverlap C D q hq ht] with p hp
    exact D.rightInverse (C.X p) hp.2
  have hde := (hd.congr_of_eventuallyEq he.symm).fderiv
  exact (congrArg (fun A : Vec (Fin n) →L[ℝ] Vec ι => A v) hde).symm

theorem actualChartTransitionDerivativeSurjective {ι : Type*} [Fintype ι] {n : ℕ}
    (C D : SphereChart ι n) (q : Vec (Fin n))
    (hq : q∈C.U) (ht : C.X q∈D.X '' D.U) :
    Function.Surjective (fderiv ℝ (sphereChartTransition C D) q) := by
  let a := sphereChartTransition C D
  have hDq : a q∈D.U := chartInverseInDomain D (C.X q) ht
  have hbase : D.X (a q)=C.X q := D.rightInverse _ ht
  intro w
  have htang : Tangent (C.X q) (fderiv ℝ D.X (a q) w) := by
    rw [←hbase]
    exact D.tangentImage _ hDq _
  obtain ⟨v,hv,_⟩ := C.tangentBijective q hq _ htang
  refine ⟨v,?_⟩
  have he := actualChartTransitionTangentLift C D q v hq ht
  rw [hv] at he
  have h := congrArg (fderiv ℝ D.Y (D.X (a q))) he
  simpa only [a,chartDifferentialLeftInverse D (sphereChartTransition C D q) _ hDq] using h

theorem actualChartTransitionDerivativeInjective {ι : Type*} [Fintype ι] {n : ℕ}
    (C D : SphereChart ι n) (q : Vec (Fin n))
    (hq : q∈C.U) (ht : C.X q∈D.X '' D.U) :
    Function.Injective (fderiv ℝ (sphereChartTransition C D) q) := by
  intro u v he
  have hu := actualChartTransitionTangentLift C D q u hq ht
  have hv := actualChartTransitionTangentLift C D q v hq ht
  dsimp only at hu hv
  rw [he,hv] at hu
  have hh := congrArg (fderiv ℝ C.Y (C.X q)) hu
  simpa only [chartDifferentialLeftInverse C q _ hq] using hh.symm

theorem actualChartTransitionEnergy {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C D : SphereChart ι n) (q v : Vec (Fin n))
    (hq : q∈C.U) (ht : C.X q∈D.X '' D.U) :
    let a := sphereChartTransition C D
    chartEnergy F D (a q) (fderiv ℝ a q v)=chartEnergy F C q v := by
  dsimp only
  have he : D.X (sphereChartTransition C D q) = C.X q := D.rightInverse (C.X q) ht
  have hl := actualChartTransitionTangentLift C D q v hq ht
  dsimp only at hl
  unfold chartEnergy
  rw [he,hl]

end
end HomogeneousRanders
