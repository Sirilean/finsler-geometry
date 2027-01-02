import HomogeneousRanders.ActualSphereActionFourDimensionalFluxBoundary
import HomogeneousRanders.ActualSU2AreaFlowAveraging
import Mathlib.MeasureTheory.Constructions.Pi

/-! Actual cube integrals of a single coordinate derivative.
The fixed Mathlib finite-product measure-preserving coordinate
insertion equivalence gives Fubini in any chosen coordinate;
the inner integral is the ordinary fundamental theorem of calculus.
There is no appeal to a manifold Stokes theorem. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal

abbrev ActualCubeInterval (R:ℝ):=Set.Icc (-R) R
abbrev ActualCube (R:ℝ) (m:ℕ):=Fin m→ActualCubeInterval R

def actualCubeMeasure (R:ℝ):Measure (ActualCubeInterval R):=
  Measure.comap (Subtype.val:ActualCubeInterval R→ℝ) volume

instance actualCubeIntervalCompact (R:ℝ):CompactSpace (ActualCubeInterval R):=
  isCompact_iff_compactSpace.mp isCompact_Icc

instance actualCubeMeasureFinite (R:ℝ):IsFiniteMeasure (actualCubeMeasure R):=⟨by
  unfold actualCubeMeasure
  rw [(MeasurableEmbedding.subtype_coe (measurableSet_Icc : MeasurableSet (Icc (-R) R))).comap_apply volume univ]
  rw [Set.image_univ,Subtype.range_coe]
  exact isCompact_Icc.measure_lt_top⟩

def actualCubeProductMeasure (R:ℝ) (m:ℕ):Measure (ActualCube R m):=
  Measure.pi (fun _=>actualCubeMeasure R)

instance actualCubeProductMeasureFinite (R:ℝ) (m:ℕ):
    IsFiniteMeasure (actualCubeProductMeasure R m):=by unfold actualCubeProductMeasure;infer_instance

def actualCubeVec {R:ℝ} {m:ℕ} (x:ActualCube R m):Vec (Fin m):=fun i=>(x i).val

theorem actualCubeVec_continuous {R:ℝ} {m:ℕ}:Continuous (actualCubeVec (R:=R) (m:=m)):=by
  apply continuous_pi
  intro i
  exact continuous_subtype_val.comp (continuous_apply i)

def actualFourCubeSlice (i:Fin 4) (t:ℝ) (v:Vec (Fin 3)):ActualV4:=i.insertNth t v

theorem actualFourCubeSlice_affine (i:Fin 4) (t:ℝ) (v:Vec (Fin 3)):
    actualFourCubeSlice i t v=actualFourCubeSlice i 0 v+t • localBasis i:=by
  funext j
  revert j
  refine i.forall_iff_succAbove.mpr ?_
  constructor
  · simp [actualFourCubeSlice,localBasis]
  · intro k
    simp [actualFourCubeSlice,localBasis,Fin.succAbove_ne]

theorem actualFourCubeSlice_continuous (i:Fin 4):
    Continuous (fun p:ℝ×Vec (Fin 3)=>actualFourCubeSlice i p.1 p.2):=by
  apply continuous_pi
  refine i.forall_iff_succAbove.mpr ⟨?_,?_⟩
  · simpa [actualFourCubeSlice] using (continuous_fst:Continuous (Prod.fst:ℝ×Vec (Fin 3)→ℝ))
  · intro j
    simpa [actualFourCubeSlice] using ((continuous_apply j).comp continuous_snd:
      Continuous (fun p:ℝ×Vec (Fin 3)=>p.2 j))

theorem actualFourCubeSlice_eq {R:ℝ} (i:Fin 4) (t:ActualCubeInterval R)
    (v:ActualCube R 3):
    actualCubeVec ((MeasurableEquiv.piFinSuccAbove (fun _:Fin 4=>ActualCubeInterval R) i).symm
      (t,v))=actualFourCubeSlice i t.val (actualCubeVec v):=by
  funext j
  revert j
  refine i.forall_iff_succAbove.mpr ?_
  constructor
  · simp [actualCubeVec,actualFourCubeSlice,MeasurableEquiv.piFinSuccAbove]
  · intro k
    simp [actualCubeVec,actualFourCubeSlice,MeasurableEquiv.piFinSuccAbove]

def actualCoordinateDerivative (g:ActualV4→ℝ) (i:Fin 4) (x:ActualV4):ℝ:=
  fderiv ℝ g x (localBasis i)

theorem actualCoordinateDerivative_continuous (g:ActualV4→ℝ) (hg:ContDiff ℝ 1 g)
    (i:Fin 4):Continuous (actualCoordinateDerivative g i):=
  (hg.continuous_fderiv (by simp)).clm_apply continuous_const

theorem actualFourCubeSlice_derivative (g:ActualV4→ℝ) (hg:ContDiff ℝ 1 g)
    (i:Fin 4) (v:Vec (Fin 3)) (t:ℝ):
    HasDerivAt (fun s=>g (actualFourCubeSlice i s v))
      (actualCoordinateDerivative g i (actualFourCubeSlice i t v)) t:=by
  have hs:HasDerivAt (fun s:ℝ=>actualFourCubeSlice i 0 v+s • localBasis i) (localBasis i) t:=by
    simpa only [zero_add,one_smul] using (hasDerivAt_const t (actualFourCubeSlice i 0 v)).add
      ((hasDerivAt_id t).smul_const (localBasis i))
  have he:(fun s:ℝ=>actualFourCubeSlice i 0 v+s • localBasis i)=fun s=>actualFourCubeSlice i s v:=
    funext (fun s=>(actualFourCubeSlice_affine i s v).symm)
  rw [he] at hs
  exact (hg.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t hs

theorem actualFourCubeFtc (R:ℝ) (hR:0≤R)
    (g:ActualV4→ℝ) (hg:ContDiff ℝ 1 g) (i:Fin 4):
    (∫ x:ActualCube R 4,actualCoordinateDerivative g i (actualCubeVec x) ∂actualCubeProductMeasure R 4)=
      ∫ y:ActualCube R 3,
        (g (actualFourCubeSlice i R (actualCubeVec y))-
         g (actualFourCubeSlice i (-R) (actualCubeVec y))) ∂actualCubeProductMeasure R 3:=by
  let J:=ActualCubeInterval R
  let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin 4=>J) i
  let μ:=actualCubeMeasure R
  let ν:=actualCubeProductMeasure R 3
  let f:=fun p:J×ActualCube R 3=>actualCoordinateDerivative g i
    (actualFourCubeSlice i p.1.val (actualCubeVec p.2))
  have hf:Continuous f:=(actualCoordinateDerivative_continuous g hg i).comp
    ((actualFourCubeSlice_continuous i).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (actualCubeVec_continuous.comp continuous_snd)))
  have hI:Integrable f (μ.prod ν):=hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hm:MeasurePreserving e (actualCubeProductMeasure R 4) (μ.prod ν):=
    measurePreserving_piFinSuccAbove (fun _=>μ) i
  have he:∀ x:ActualCube R 4,f (e x)=actualCoordinateDerivative g i (actualCubeVec x):=by
    intro x
    have h:=actualFourCubeSlice_eq i (e x).1 (e x).2
    rw [e.symm_apply_apply] at h
    exact congrArg (actualCoordinateDerivative g i) h.symm
  have hComp:=actualPreservingIntegralComp (actualCubeProductMeasure R 4) (μ.prod ν)
    e hm f hf.measurable
  simp_rw [he] at hComp
  rw [hComp,integral_prod_symm _ hI]
  apply integral_congr_ae
  filter_upwards [] with y
  let L:=fun t:ℝ=>actualCoordinateDerivative g i (actualFourCubeSlice i t (actualCubeVec y))
  have hL:Continuous L:=(actualCoordinateDerivative_continuous g hg i).comp
    ((actualFourCubeSlice_continuous i).comp (continuous_id.prodMk continuous_const))
  have hInt:IntervalIntegrable L volume (-R) R:=hL.intervalIntegrable _ _
  have hFTC:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:= -R) (b:=R) (fun t _=>actualFourCubeSlice_derivative g hg i (actualCubeVec y) t) hInt
  change (∫ t:J,L t.val ∂μ)=_
  rw [show (∫ t:J,L t.val ∂μ)=∫ t in Icc (-R) R,L t from integral_subtype_comap measurableSet_Icc _]
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith)]
  exact hFTC

end
end HomogeneousRanders
