import HomogeneousRanders.ActualContactExteriorPower

/-! The actual Hilbert form in cotangent coordinates is the sum
p_i dq_i, with exterior derivative sum dp_i∧dq_i. Positive
degree-one momentum gives dp_i(radial)=p_i; dq_i(radial)=0.
The proved exterior-power contraction is therefore the literal
contact-volume identity on this true chart, not a coefficient
certificate. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set
open scoped ContDiff BigOperators

abbrev PhaseCovector (n : ℕ) := Module.Dual ℝ (ChartPhase n)

def actualContactDq {n : ℕ} (i : Fin n) : PhaseCovector n :=
  ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)).toLinearMap

def actualContactDp {n : ℕ} (L : LocalL n) (q v : Vec (Fin n)) (i : Fin n) :
    PhaseCovector n :=
  (fderiv ℝ (fun z : ChartPhase n=>dY L z.1 z.2 i) (q,v)).toLinearMap

def actualRadialEvaluation {n : ℕ} (v : Vec (Fin n)) :
    Module.Dual ℝ (PhaseCovector n) where
  toFun p := p (0,v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem actualContactRadialDq {n : ℕ} (v : Vec (Fin n)) (i : Fin n) :
    actualRadialEvaluation v (actualContactDq i)=0 := rfl

theorem actualContactRadialDp {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q v : Vec (Fin n))
    (hq : q∈C.U) (hv : v≠0) (i : Fin n) :
    actualRadialEvaluation v (actualContactDp (chartEnergy F C) q v i)=
      dY (chartEnergy F C) q v i := by
  let L := chartEnergy F C
  let φ := fun z : ChartPhase n=>dY L z.1 z.2 i
  have hφ := (localSmoothPartialY L q v (actualChartEnergyJointSmooth F C q v hq hv) i).differentiableAt (by simp)
  have hline : HasDerivAt (fun t : ℝ=>(q,(1+t) • v)) (0,v) 0 := by
    simpa using (hasDerivAt_const (0:ℝ) q).prodMk (((hasDerivAt_id (0:ℝ)).const_add 1).smul_const v)
  have hφ' : HasFDerivAt φ (fderiv ℝ φ (q,v)) (q,(1+(0:ℝ)) • v) := by
    simpa using hφ.hasFDerivAt
  have hleft := hφ'.comp_hasDerivAt 0 hline
  have hright : HasDerivAt (fun t : ℝ=>(1+t)*dY L q v i) (dY L q v i) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).const_add 1).mul_const (dY L q v i))
  have he : (fun t : ℝ=>φ (q,(1+t) • v))=ᶠ[nhds 0](fun t=>(1+t)*dY L q v i) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (-1:ℝ)<0)] with t ht
    exact chartDYScale F C q v hq hv (1+t) (by change -1 < t at ht; linarith) i
  exact hleft.unique (hright.congr_of_eventuallyEq he)

def actualHilbertExteriorOne {n : ℕ} (L : LocalL n) (q v : Vec (Fin n)) :
    ContactExterior (PhaseCovector n) :=
  ∑ i,dY L q v i • contactExteriorInclusion (actualContactDq i)

def actualHilbertExteriorTwo {n : ℕ} (L : LocalL n) (q v : Vec (Fin n)) :
    ContactExterior (PhaseCovector n) :=
  contactExteriorTwoSum (actualContactDp L q v) actualContactDq

theorem actualContactExteriorOneRegistration {n : ℕ} (L : LocalL n) (q v : Vec (Fin n))
    (u : ChartPhase n) :
    (∑ i,dY L q v i*actualContactDq i u)=
      actualChartHilbertCLM L (q,v) u := by
  rw [actualChartHilbertCLMRead]
  rfl

theorem actualContactExteriorPowerContraction {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q v : Vec (Fin n))
    (hq : q∈C.U) (hv : v≠0) (k : ℕ) :
    contactInterior (actualRadialEvaluation v) ((actualHilbertExteriorTwo (chartEnergy F C) q v)^(k+1))=
      ((k+1:ℕ):ℝ) • (actualHilbertExteriorOne (chartEnergy F C) q v*
        (actualHilbertExteriorTwo (chartEnergy F C) q v)^k) := by
  unfold actualHilbertExteriorTwo
  rw [contactInteriorTwoPower (actualRadialEvaluation v)
    (actualContactDp (chartEnergy F C) q v) actualContactDq
    (actualContactRadialDq v) k]
  unfold contactExteriorOneSum actualHilbertExteriorOne
  simp_rw [actualContactRadialDp F C q v hq hv]

theorem actualContactDpReadout {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q v : Vec (Fin n))
    (hq : q∈C.U) (hv : v≠0) (u : ChartPhase n) (i : Fin n) :
    actualContactDp (chartEnergy F C) q v i u=
      (matrixAct (mixedXY (chartEnergy F C) q v) u.1+
        matrixAct (gMatrix (chartEnergy F C) q v) u.2) i := by
  let L := chartEnergy F C
  let φ := fun z : ChartPhase n=>dY L z.1 z.2 i
  have hφ := (localSmoothPartialY L q v (actualChartEnergyJointSmooth F C q v hq hv) i).differentiableAt (by simp)
  unfold actualContactDp
  change fderiv ℝ φ (q,v) (u.1,u.2)=_
  rw [splitProductDerivative φ q v u.1 u.2 hφ,derivativeCoordinateExpansion,derivativeCoordinateExpansion]
  simp [φ,L,mixedXY,gMatrix,matrixAct,mul_comm]

theorem actualContactExteriorTwoRegistration {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q v : Vec (Fin n))
    (hq : q∈C.U) (hv : v≠0) (u w : ChartPhase n) :
    (∑ i,(actualContactDp (chartEnergy F C) q v i u*actualContactDq i w-
      actualContactDp (chartEnergy F C) q v i w*actualContactDq i u))
      =actualOneFormExterior (actualChartHilbertCLM (chartEnergy F C)) (q,v) u w := by
  rw [actualChartExteriorReadout F C q v u w hq hv]
  unfold actualChartContactTwoForm actualChartHilbertDerivative
  rw [Finset.sum_sub_distrib]
  simp_rw [actualContactDpReadout F C q v hq hv]
  rfl

theorem actualContactTopVolumeContraction {ι : Type*} [Fintype ι] {n : ℕ}
    (hn : 1≤n) (F : SphereMetric ι) (C : SphereChart ι n) (q v : Vec (Fin n))
    (hq : q∈C.U) (hv : v≠0) :
    contactInterior (actualRadialEvaluation v) ((actualHilbertExteriorTwo (chartEnergy F C) q v)^n)=
      (n:ℝ) • (actualHilbertExteriorOne (chartEnergy F C) q v*
        (actualHilbertExteriorTwo (chartEnergy F C) q v)^(n-1)) := by
  have h := actualContactExteriorPowerContraction F C q v hq hv (n-1)
  rwa [show n-1+1=n by omega] at h

end
end HomogeneousRanders
