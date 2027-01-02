import HomogeneousRanders.ActualSphereActionAdjointRepresentation
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral

/-! Construct a positive definite adjoint-invariant real
bilinear form on the actual compact group's Lie directions by
averaging a coordinate Euclidean inner product over Haar.
Inverse adjoint in the integrand means only left invariance
is required. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped BigOperators

section
variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G]

def actualMatrixGroupBaseForm (D:ActualFiniteMatrixEmbedding G)
    (x y:actualMatrixGroupDirections D):ℝ:=
  ∑ i:Fin (Module.finrank ℝ (actualMatrixGroupDirections D)),
    (Module.finBasis ℝ (actualMatrixGroupDirections D)).repr x i*
    (Module.finBasis ℝ (actualMatrixGroupDirections D)).repr y i

end

theorem actualMatrixGroupBaseForm_add {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (D:ActualFiniteMatrixEmbedding G)
    (x y z:actualMatrixGroupDirections D):
    actualMatrixGroupBaseForm D (x+y) z=
      actualMatrixGroupBaseForm D x z+actualMatrixGroupBaseForm D y z:=by
  simp [actualMatrixGroupBaseForm,add_mul,Finset.sum_add_distrib]

theorem actualMatrixGroupBaseForm_smul {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (D:ActualFiniteMatrixEmbedding G)
    (r:ℝ) (x y:actualMatrixGroupDirections D):
    actualMatrixGroupBaseForm D (r • x) y=r*actualMatrixGroupBaseForm D x y:=by
  simp [actualMatrixGroupBaseForm,mul_assoc,Finset.mul_sum]

theorem actualMatrixGroupBaseForm_symm {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (D:ActualFiniteMatrixEmbedding G)
    (x y:actualMatrixGroupDirections D):
    actualMatrixGroupBaseForm D x y=actualMatrixGroupBaseForm D y x:=by
  simp only [actualMatrixGroupBaseForm,mul_comm]

theorem actualMatrixGroupBaseForm_nonneg {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (D:ActualFiniteMatrixEmbedding G)
    (x:actualMatrixGroupDirections D):0≤actualMatrixGroupBaseForm D x x:=by
  apply Finset.sum_nonneg
  intro i hi
  exact mul_self_nonneg _

theorem actualMatrixGroupBaseForm_pos {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (D:ActualFiniteMatrixEmbedding G)
    (x:actualMatrixGroupDirections D) (hx:x≠0):0<actualMatrixGroupBaseForm D x x:=by
  let b:=Module.finBasis ℝ (actualMatrixGroupDirections D)
  obtain ⟨i,hi⟩:∃ i,b.repr x i≠0:=by
    by_contra hn
    push_neg at hn
    apply hx
    apply b.repr.injective
    ext i
    simpa using hn i
  apply lt_of_le_of_ne (actualMatrixGroupBaseForm_nonneg D x)
  intro he
  have hle:(b.repr x i)^2≤actualMatrixGroupBaseForm D x x:=by
    rw [pow_two]
    exact Finset.single_le_sum (fun j _=>mul_self_nonneg (b.repr x j)) (Finset.mem_univ i)
  rw [←he] at hle
  exact hi (by nlinarith)

theorem actualMatrixGroupBaseForm_continuous {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (D:ActualFiniteMatrixEmbedding G):
    Continuous (fun p:actualMatrixGroupDirections D×actualMatrixGroupDirections D=>
      actualMatrixGroupBaseForm D p.1 p.2):=by
  let b:=Module.finBasis ℝ (actualMatrixGroupDirections D)
  exact continuous_finset_sum _ (fun i _=>
    ((b.coord i).toContinuousLinearMap.continuous.comp continuous_fst).mul
      ((b.coord i).toContinuousLinearMap.continuous.comp continuous_snd))

section
variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G]

def actualMatrixGroupAveragedForm (D:ActualFiniteMatrixEmbedding G) (μ:Measure G)
    (x y:actualMatrixGroupDirections D):ℝ:=
  ∫ g:G,actualMatrixGroupBaseForm D (actualMatrixGroupAd D g⁻¹ x) (actualMatrixGroupAd D g⁻¹ y) ∂μ

end

theorem actualMatrixGroupAveragedForm_integrandContinuous {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (D:ActualFiniteMatrixEmbedding G)
    (x y:actualMatrixGroupDirections D):
    Continuous (fun g:G=>actualMatrixGroupBaseForm D (actualMatrixGroupAd D g⁻¹ x)
      (actualMatrixGroupAd D g⁻¹ y)):=
  by
    have hx : Continuous (fun g:G=>actualMatrixGroupAd D g⁻¹ x) := (actualMatrixGroupAd_continuous D x).comp continuous_inv
    have hy : Continuous (fun g:G=>actualMatrixGroupAd D g⁻¹ y) := (actualMatrixGroupAd_continuous D y).comp continuous_inv
    have hpair := (actualMatrixGroupBaseForm_continuous D).comp (hx.prodMk hy)
    simpa only [Function.comp_def] using hpair

theorem actualMatrixGroupAveragedForm_integrable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (D:ActualFiniteMatrixEmbedding G)
    (μ:Measure G) [IsFiniteMeasure μ] (x y:actualMatrixGroupDirections D):
    Integrable (fun g:G=>actualMatrixGroupBaseForm D (actualMatrixGroupAd D g⁻¹ x)
      (actualMatrixGroupAd D g⁻¹ y)) μ:=
  (actualMatrixGroupAveragedForm_integrandContinuous D x y).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem actualMatrixGroupAveragedForm_add {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (D:ActualFiniteMatrixEmbedding G)
    (μ:Measure G) [IsFiniteMeasure μ] (x y z:actualMatrixGroupDirections D):
    actualMatrixGroupAveragedForm D μ (x+y) z=
      actualMatrixGroupAveragedForm D μ x z+actualMatrixGroupAveragedForm D μ y z:=by
  unfold actualMatrixGroupAveragedForm
  simp only [map_add,actualMatrixGroupBaseForm_add]
  exact integral_add (actualMatrixGroupAveragedForm_integrable D μ x z)
    (actualMatrixGroupAveragedForm_integrable D μ y z)

theorem actualMatrixGroupAveragedForm_smul {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (D:ActualFiniteMatrixEmbedding G)
    (μ:Measure G) (r:ℝ) (x y:actualMatrixGroupDirections D):
    actualMatrixGroupAveragedForm D μ (r • x) y=r*actualMatrixGroupAveragedForm D μ x y:=by
  unfold actualMatrixGroupAveragedForm
  simp only [map_smul,actualMatrixGroupBaseForm_smul,integral_const_mul]

theorem actualMatrixGroupAveragedForm_symm {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (D:ActualFiniteMatrixEmbedding G)
    (μ:Measure G) (x y:actualMatrixGroupDirections D):
    actualMatrixGroupAveragedForm D μ x y=actualMatrixGroupAveragedForm D μ y x:=by
  unfold actualMatrixGroupAveragedForm
  congr with g
  exact actualMatrixGroupBaseForm_symm D _ _

theorem actualMatrixGroupAveragedForm_pos {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (D:ActualFiniteMatrixEmbedding G)
    (μ:Measure G) [IsProbabilityMeasure μ] [IsOpenPosMeasure μ]
    (x:actualMatrixGroupDirections D) (hx:x≠0):
    0<actualMatrixGroupAveragedForm D μ x x:=by
  let f:=fun g:G=>actualMatrixGroupBaseForm D (actualMatrixGroupAd D g⁻¹ x)
    (actualMatrixGroupAd D g⁻¹ x)
  have hn:∀ g,0≤f g:=fun g=>actualMatrixGroupBaseForm_nonneg D _
  have hf:Continuous f:=actualMatrixGroupAveragedForm_integrandContinuous D x x
  have hp:0<f 1:=by
    apply actualMatrixGroupBaseForm_pos D
    simpa [actualMatrixGroupAd_one] using hx
  have hi:Integrable f μ:=actualMatrixGroupAveragedForm_integrable D μ x x
  exact (integral_pos_iff_support_of_nonneg hn hi).2
    (hf.isOpen_support.measure_pos μ ⟨1,hp.ne'⟩)

theorem actualMatrixGroupAveragedForm_invariant {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (D:ActualFiniteMatrixEmbedding G)
    (μ:Measure G) [IsMulLeftInvariant μ] (h:G) (x y:actualMatrixGroupDirections D):
    actualMatrixGroupAveragedForm D μ (actualMatrixGroupAd D h x) (actualMatrixGroupAd D h y)=
      actualMatrixGroupAveragedForm D μ x y:=by
  unfold actualMatrixGroupAveragedForm
  let f:=fun g:G=>actualMatrixGroupBaseForm D (actualMatrixGroupAd D g⁻¹ x)
    (actualMatrixGroupAd D g⁻¹ y)
  have he:(fun g:G=>actualMatrixGroupBaseForm D
    (actualMatrixGroupAd D g⁻¹ (actualMatrixGroupAd D h x))
    (actualMatrixGroupAd D g⁻¹ (actualMatrixGroupAd D h y)))=(fun g:G=>f (h⁻¹*g)):=by
    funext g
    simp [f,mul_inv_rev,actualMatrixGroupAd_mul]
  rw [he]
  exact integral_mul_left_eq_self f h⁻¹

end
end HomogeneousRanders
