import HomogeneousRanders.ActualChartPhaseFieldLinearization

/-! Bundle the derived actual smooth unit flow with its proved
initial-value derivatives. The bundle is produced without any
extra geometric hypotheses beyond the actual atlas; it makes
the later angular and endpoint arguments refer to one and the
same flow and variation. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology Set

structure ActualUnitFlowFamily {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hAtlas : HasAtlas (ι:=ι) n) where
  A : (Vec ι×Vec ι)→Vec ι×Vec ι
  flow : (Vec ι×Vec ι)→ℝ→Vec ι×Vec ι
  smoothA : ContDiff ℝ ∞ A
  compactA : HasCompactSupport A
  registerA : EqOn (intrinsicAmbientField F hAtlas) A (finslerUnitTangentLocus F)
  initial : ∀ z,flow z 0=z
  solution : ∀ z t,HasDerivAt (flow z) (A (flow z t)) t
  unitInvariant : ∀ z∈finslerUnitTangentLocus F,∀ t,flow z t∈finslerUnitTangentLocus F
  initialSmooth : ∀ t,ContDiff ℝ 1 (fun z=>flow z t)
  variation : ∀ z u t,
    let J := fun r=>fderiv ℝ (fun y=>flow y r) z u
    HasDerivAt J (fderiv ℝ A (flow z t) (J t)) t
  geodesic : ∀ z∈finslerUnitTangentLocus F,
    UnitGeodesic n F (fun t=>(flow z t).1) ∧
    (∀ t,deriv (fun r=>(flow z r).1) t=(flow z t).2)

theorem actualUnitFlowFamilyExists {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hAtlas : HasAtlas (ι:=ι) n) :
    Nonempty (ActualUnitFlowFamily F hAtlas) := by
  obtain ⟨A,flow,hA,hK,hEq,h0,hD,hunit,hFwd⟩ := actualSmoothUnitFlowFamily F hAtlas
  refine ⟨⟨A,flow,hA,hK,hEq,h0,hD,hunit,
    actualAllTimeInitialDerivative A hA hK flow h0 hD hFwd,
    actualGlobalDirectionalVariation A hA hK flow h0 hD hFwd,?_⟩⟩
  exact actualSmoothFlowProjectsUnitGeodesic F hAtlas A hA hK hEq flow h0 hD

def actualUnitFlowFamily {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hAtlas : HasAtlas (ι:=ι) n) : ActualUnitFlowFamily F hAtlas :=
  Classical.choice (actualUnitFlowFamilyExists F hAtlas)

def actualFamilyVariation {ι : Type*} [Fintype ι] {n : ℕ}
    {F : SphereMetric ι} {hAtlas : HasAtlas (ι:=ι) n}
    (P : ActualUnitFlowFamily F hAtlas) (z u : Vec ι×Vec ι) (t : ℝ) : Vec ι×Vec ι :=
  fderiv ℝ (fun y=>P.flow y t) z u

theorem actualFamilyVariationInitial {ι : Type*} [Fintype ι] {n : ℕ}
    {F : SphereMetric ι} {hAtlas : HasAtlas (ι:=ι) n}
    (P : ActualUnitFlowFamily F hAtlas) (z u : Vec ι×Vec ι) :
    actualFamilyVariation P z u 0=u :=
  actualGlobalDirectionalVariationInitial P.flow P.initial z u

theorem actualFamilyVariationFromCurve {ι : Type*} [Fintype ι] {n : ℕ}
    {F : SphereMetric ι} {hAtlas : HasAtlas (ι:=ι) n}
    (P : ActualUnitFlowFamily F hAtlas) (z u : Vec ι×Vec ι) (c : ℝ→Vec ι×Vec ι)
    (h0 : c 0=z) (hc : HasDerivAt c u 0) (t : ℝ) :
    HasDerivAt (fun s=>P.flow (c s) t) (actualFamilyVariation P z u t) 0 := by
  have h := ((P.initialSmooth t).differentiable (by norm_num) z).hasFDerivAt
  rw [←h0] at h
  simpa [h0,actualFamilyVariation] using h.comp_hasDerivAt 0 hc

theorem actualFamilyVariationSmooth {ι : Type*} [Fintype ι] {n : ℕ}
    {F : SphereMetric ι} {hAtlas : HasAtlas (ι:=ι) n}
    (P : ActualUnitFlowFamily F hAtlas) (z u : Vec ι×Vec ι) :
    ContDiff ℝ ∞ (actualFamilyVariation P z u) := by
  have hdiff : Differentiable ℝ (P.flow z) := fun t=>(P.solution z t).differentiableAt
  have hfinite : ∀ m : ℕ,ContDiff ℝ m (P.flow z) := by
    intro m
    induction m with
    | zero => simpa using hdiff.continuous
    | succ m ih =>
      have hC : ContDiff ℝ m (fun t=>P.A (P.flow z t)) :=
        (contDiff_infty.mp P.smoothA m).comp ih
      have he : deriv (P.flow z)=(fun t=>P.A (P.flow z t)) := funext (fun t=>(P.solution z t).deriv)
      exact contDiff_succ_iff_deriv.mpr ⟨hdiff,by simp,he.symm ▸ hC⟩
  exact actualGlobalDirectionalVariationSmooth P.A P.smoothA (P.flow z)
    (actualFamilyVariation P z u) (contDiff_infty.mpr hfinite) (P.variation z u)

end
end HomogeneousRanders
