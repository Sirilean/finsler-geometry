import HomogeneousRanders.AbstractActualHomogeneousScalarUniversalCover
import HomogeneousRanders.ActualMetricRescaling

/-! Constant positive rescaling of the actual arbitrary manifold
atlas. Its charts and smooth transition maps are literally unchanged;
the genuine energy and fundamental tensor scale by s², so the
strongly convex metric and original isometries persist. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I) (s : ℝ) (hs : 0<s)

theorem abstractScaledCoordinateEnergy (N : LocalL n) :
    abstractCoordinateEnergy (fun q v=>s*N q v)=(fun q v=>s^2*abstractCoordinateEnergy N q v) := by
  funext q v
  unfold abstractCoordinateEnergy
  ring

def abstractActualScaledAtlas : AbstractSmoothFinslerAtlas n M I where
  chart := A.chart
  cover := A.cover
  transitionSmooth := A.transitionSmooth
  norm := fun i q v=>s*A.norm i q v
  normContinuous := fun i=>continuousOn_const.mul (A.normContinuous i)
  normSlitSmooth := fun i q v hq hv=>contDiffAt_const.mul (A.normSlitSmooth i q v hq hv)
  normZero := by intro i q hq;rw [A.normZero i q hq,mul_zero]
  normPositive := fun i q v hq hv=>mul_pos hs (A.normPositive i q v hq hv)
  normHomogeneous := by intro i q w r hq hr;rw [A.normHomogeneous i q w r hq hr];ring
  strongConvex := by
    intro i q w a hq hw ha
    rw [abstractScaledCoordinateEnergy s (A.norm i),
      chartGMetricScale _ _ (pow_ne_zero 2 hs.ne'),bilinearMetricScale]
    exact mul_pos (sq_pos_of_pos hs) (A.strongConvex i q w a hq hw ha)
  normTransition := by intro i j q w hq hj;rw [A.normTransition i j q w hq hj]

local notation "B" => abstractActualScaledAtlas A s hs

set_option linter.unusedSectionVars false in
theorem abstractActualScaledAtlasEnergy (i : I) :
    abstractAtlasEnergy B i=(fun q v=>s^2*abstractAtlasEnergy A i q v) :=
  abstractScaledCoordinateEnergy s (A.norm i)

theorem abstractActualScaledAtlasSpray (i : I) (q v : Vec (Fin n))
    (hq : q∈(A.chart i).target) (hv : v≠0) :
    spray (abstractAtlasEnergy B i) q v=spray (abstractAtlasEnergy A i) q v := by
  let c := s^2
  have hc : c≠0 := pow_ne_zero 2 hs.ne'
  let L := abstractAtlasEnergy A i
  have hdet : IsUnit (gMatrix L q v).det := isUnit_iff_ne_zero.mpr (abstractAtlasHessianDet A i q v hq hv)
  let k : ℝˣ := Units.mk0 c hc
  have hInv : (c • gMatrix L q v)⁻¹=c⁻¹ • (gMatrix L q v)⁻¹ := by
    simpa [k,Units.smul_def] using (gMatrix L q v).inv_smul' k hdet
  rw [abstractActualScaledAtlasEnergy A s hs i]
  change spray (fun q v=>c*L q v) q v=spray L q v
  funext j
  unfold spray
  rw [chartGMetricScale L c hc,chartForceMetricScale L c hc,hInv]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [Matrix.smul_apply,Pi.smul_apply,smul_eq_mul]
  field_simp [hc]

theorem abstractActualScaledAtlasCurvature (i : I) (q v : Vec (Fin n))
    (hq : q∈(A.chart i).target) (hv : v≠0) :
    curvatureMatrix (abstractAtlasEnergy B i) q v=curvatureMatrix (abstractAtlasEnergy A i) q v := by
  let L := abstractAtlasEnergy A i
  let R := abstractAtlasEnergy B i
  have hS : ∀ p∈(A.chart i).target,∀ w≠0,spray R p w=spray L p w :=
    fun p hp w hw=>abstractActualScaledAtlasSpray A s hs i p w hp hw
  have hX (a b : Fin n) : dX (sprayComp R a) q v b=dX (sprayComp L a) q v b := by
    unfold dX sprayComp
    have he : (fun p=>spray R p v a)=ᶠ[nhds q](fun p=>spray L p v a) := by
      filter_upwards [(A.chart i).open_target.mem_nhds hq] with p hp
      exact congrFun (hS p hp v hv) a
    rw [he.fderiv_eq]
  have hY (p : Vec (Fin n)) (hp : p∈(A.chart i).target) (w : Vec (Fin n)) (hw : w≠0)
      (a b : Fin n) : dY (sprayComp R a) p w b=dY (sprayComp L a) p w b := by
    unfold dY sprayComp
    have he : (fun z=>spray R p z a)=ᶠ[nhds w](fun z=>spray L p z a) := by
      filter_upwards [continuousAt_id.eventually_ne hw] with z hz
      exact congrFun (hS p hp z hz) a
    rw [he.fderiv_eq]
  have hXY (a b c : Fin n) : dX (fun p w=>dY (sprayComp R a) p w b) q v c=
      dX (fun p w=>dY (sprayComp L a) p w b) q v c := by
    unfold dX
    have he : (fun p=>dY (sprayComp R a) p v b)=ᶠ[nhds q](fun p=>dY (sprayComp L a) p v b) := by
      filter_upwards [(A.chart i).open_target.mem_nhds hq] with p hp
      exact hY p hp v hv a b
    rw [he.fderiv_eq]
  have hYY (a b c : Fin n) : dY (fun p w=>dY (sprayComp R a) p w b) q v c=
      dY (fun p w=>dY (sprayComp L a) p w b) q v c := by
    have he : (fun w=>dY (sprayComp R a) q w b)=ᶠ[nhds v](fun w=>dY (sprayComp L a) q w b) := by
      filter_upwards [continuousAt_id.eventually_ne hv] with w hw
      exact hY q hq w hw a b
    change (fderiv ℝ (fun w => dY (sprayComp R a) q w b) v) (localBasis c) =
      (fderiv ℝ (fun w => dY (sprayComp L a) q w b) v) (localBasis c)
    rw [he.fderiv_eq]
  change curvatureMatrix R q v=curvatureMatrix L q v
  ext a b
  unfold curvatureMatrix
  simp only [hX,hY q hq v hv,hXY,hYY,hS q hq v hv]

theorem abstractActualScaledAtlasFlagIff (i : I) (q v : Vec (Fin n))
    (hq : q∈(A.chart i).target) (hv : v≠0) (κ : ℝ) :
    FlagEquation (abstractAtlasEnergy B i) q v κ↔FlagEquation (abstractAtlasEnergy A i) q v (s^2*κ) := by
  let L := abstractAtlasEnergy A i
  have hL := congrFun (congrFun (abstractActualScaledAtlasEnergy A s hs i) q) v
  have hG : gMatrix (abstractAtlasEnergy B i) q v=s^2 • gMatrix L q v := by
    rw [abstractActualScaledAtlasEnergy A s hs i,chartGMetricScale _ _ (pow_ne_zero 2 hs.ne')]
  have hR := abstractActualScaledAtlasCurvature A s hs i q v hq hv
  unfold FlagEquation
  simp only [hG,hR,hL,bilinearMetricScale]
  have hc : s^2≠0 := pow_ne_zero 2 hs.ne'
  constructor
  · intro h u hu
    have hh := h u (by rw [hu,mul_zero])
    apply mul_left_cancel₀ hc
    nlinarith [hh]
  · intro h u hu
    have hu' : bilinear (gMatrix L q v) v u=0 := (mul_eq_zero.mp hu).resolve_left hc
    rw [h u hu']
    ring

theorem abstractActualScaledAtlasConstantFlagIff (κ : ℝ) :
    AbstractAtlasConstantFlag B κ↔AbstractAtlasConstantFlag A (s^2*κ) := by
  constructor <;> intro h i q v hq hv
  · exact (abstractActualScaledAtlasFlagIff A s hs i q v hq hv κ).1 (h i q v hq hv)
  · exact (abstractActualScaledAtlasFlagIff A s hs i q v hq hv κ).2 (h i q v hq hv)

theorem abstractActualScaledAtlasScalarFlag (hK : AbstractAtlasScalarFlag A) :
    AbstractAtlasScalarFlag B := by
  intro i q v hq hv
  obtain ⟨κ,hκ⟩ := hK i q v hq hv
  refine ⟨κ/s^2,(abstractActualScaledAtlasFlagIff A s hs i q v hq hv (κ/s^2)).2 ?_⟩
  rwa [mul_comm (s^2) (κ/s^2), div_mul_cancel₀ _ (pow_ne_zero 2 hs.ne')]

def abstractActualScaledAtlasIsometry (ψ : AbstractAtlasIsometry A) : AbstractAtlasIsometry B where
  base := ψ.base
  smoothF := ψ.smoothF
  smoothInv := ψ.smoothInv
  normPreserving := by
    intro i j q w hq hj
    change s*A.norm j (abstractIsometryCoordinateMap A ψ.base i j q)
      (fderiv ℝ (abstractIsometryCoordinateMap A ψ.base i j) q w)=s*A.norm i q w
    rw [ψ.normPreserving i j q w hq hj]

set_option linter.unusedSectionVars false in
theorem abstractActualScaledAtlasHomogeneous (hH : AbstractAtlasHomogeneous A) :
    AbstractAtlasHomogeneous B := by
  intro x y
  obtain ⟨ψ,hψ⟩ := hH x y
  exact ⟨abstractActualScaledAtlasIsometry A s hs ψ,hψ⟩

end
end HomogeneousRanders
