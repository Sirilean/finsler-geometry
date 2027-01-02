import HomogeneousRanders.ActualSphereActionInvariantInnerProduct

/-! Differentiate the actual Haar-invariant form along the
actual exponential adjoint curve. Finite basis expansion
proves the derivative formula without differentiating under
the integral and without an assumed invariant metric. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators

section
variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G]

def actualMatrixGroupAveragedBilinear (D:ActualFiniteMatrixEmbedding G)
    (μ:Measure G) [IsFiniteMeasure μ]:
    actualMatrixGroupDirections D→ₗ[ℝ]actualMatrixGroupDirections D→ₗ[ℝ]ℝ where
  toFun x:=
    {toFun:=actualMatrixGroupAveragedForm D μ x
     map_add':=by
       intro y z
       rw [actualMatrixGroupAveragedForm_symm D μ x (y+z),actualMatrixGroupAveragedForm_add,
         actualMatrixGroupAveragedForm_symm D μ y x,actualMatrixGroupAveragedForm_symm D μ z x]
     map_smul':=by
       intro r y
       rw [actualMatrixGroupAveragedForm_symm D μ x (r • y),actualMatrixGroupAveragedForm_smul,
         actualMatrixGroupAveragedForm_symm D μ y x]
       rfl}
  map_add':=by
    intro x y
    ext z
    exact actualMatrixGroupAveragedForm_add D μ x y z
  map_smul':=by
    intro r x
    ext y
    exact actualMatrixGroupAveragedForm_smul D μ r x y

theorem actualFiniteBilinear_basisExpansion {E:Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (B:E→ₗ[ℝ]E→ₗ[ℝ]ℝ) (x y:E):
    let b:=Module.finBasis ℝ E
    B x y=∑ i:Fin (Module.finrank ℝ E),∑ j:Fin (Module.finrank ℝ E),
      b.repr x i*b.repr y j*B (b i) (b j):=by
  dsimp
  let b:=Module.finBasis ℝ E
  calc
    B x y=B (∑ i,b.repr x i • b i) (∑ j,b.repr y j • b j):=by rw [b.sum_repr,b.sum_repr]
    _=∑ i,∑ j,b.repr x i*b.repr y j*B (b i) (b j):=by
      simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
      rw [Finset.sum_comm]
      simp only [mul_left_comm]

theorem actualFiniteBilinear_hasDerivAt {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (B:E→ₗ[ℝ]E→ₗ[ℝ]ℝ)
    {f g:ℝ→E} {f' g':E} {t:ℝ} (hf:HasDerivAt f f' t) (hg:HasDerivAt g g' t):
    HasDerivAt (fun s:ℝ=>B (f s) (g s)) (B f' (g t)+B (f t) g') t:=by
  let b:=Module.finBasis ℝ E
  have hCoordF:∀ i,HasDerivAt (fun s:ℝ=>b.repr (f s) i) (b.repr f' i) t:=
    fun i=>(b.coord i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hf
  have hCoordG:∀ i,HasDerivAt (fun s:ℝ=>b.repr (g s) i) (b.repr g' i) t:=
    fun i=>(b.coord i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hg
  have h:HasDerivAt (fun s:ℝ=>∑ i,∑ j,b.repr (f s) i*b.repr (g s) j*B (b i) (b j))
      (∑ i,∑ j,(b.repr f' i*b.repr (g t) j+b.repr (f t) i*b.repr g' j)*B (b i) (b j)) t:=by
    apply HasDerivAt.fun_sum
    intro i hi
    apply HasDerivAt.fun_sum
    intro j hj
    exact ((hCoordF i).mul (hCoordG j)).mul_const _
  convert h using 1
  · funext s;exact actualFiniteBilinear_basisExpansion B (f s) (g s)
  · rw [actualFiniteBilinear_basisExpansion B f' (g t),
      actualFiniteBilinear_basisExpansion B (f t) g']
    dsimp [b]; simp only [add_mul,Finset.sum_add_distrib]

end

theorem actualMatrixGroupAd_exp_derivative_subtype {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (D:ActualFiniteMatrixEmbedding G)
    (x y:actualMatrixGroupDirections D):
    HasDerivAt (fun t:ℝ=>actualMatrixGroupAd D (actualMatrixGroupExp D (t • x)) y)
      (actualMatrixGroupBracket D x y) 0:=by
  let L:=actualMatrixGroupDirections D
  obtain ⟨M,hM⟩:=Submodule.exists_isCompl L
  let E: (L×M)≃L[ℝ]D.A:=(LinearEquiv.ofBijective (actualMatrixComplementAddition L M).toLinearMap
    (actualMatrixComplementAddition_bijective L M hM)).toContinuousLinearEquiv
  let P:D.A→L[ℝ]L:=(ContinuousLinearMap.fst ℝ L M).comp E.symm.toContinuousLinearMap
  have hP:∀ v:L,P v.val=v:=by
    intro v
    have he:E (v,0)=v.val:=by simp [E,actualMatrixComplementAddition]
    change (E.symm v.val).1=v
    rw [←he,E.symm_apply_apply]
  have hd:=P.hasFDerivAt.comp_hasDerivAt 0 (actualMatrixGroupAd_exp_derivative D x y)
  convert hd using 1
  · funext t
    exact (hP _).symm
  · exact (hP _).symm

theorem actualMatrixGroupExp_zero {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (D:ActualFiniteMatrixEmbedding G):
    actualMatrixGroupExp D (0:actualMatrixGroupDirections D)=1:=by
  apply D.injectiveφ
  apply Units.ext
  simp [actualMatrixGroupExp_value,NormedSpace.exp_zero]

variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G]

theorem actualMatrixGroupAveragedForm_infinitesimalInvariant (D:ActualFiniteMatrixEmbedding G)
    (μ:Measure G) [IsFiniteMeasure μ] [Measure.IsMulLeftInvariant μ]
    (x y z:actualMatrixGroupDirections D):
    actualMatrixGroupAveragedForm D μ (actualMatrixGroupBracket D x y) z+
      actualMatrixGroupAveragedForm D μ y (actualMatrixGroupBracket D x z)=0:=by
  let B:=actualMatrixGroupAveragedBilinear D μ
  let f:=fun t:ℝ=>actualMatrixGroupAd D (actualMatrixGroupExp D (t • x)) y
  let g:=fun t:ℝ=>actualMatrixGroupAd D (actualMatrixGroupExp D (t • x)) z
  have hd:=actualFiniteBilinear_hasDerivAt B
    (actualMatrixGroupAd_exp_derivative_subtype D x y) (actualMatrixGroupAd_exp_derivative_subtype D x z)
  have h0f:f 0=y:=by simp [f,actualMatrixGroupExp_zero,actualMatrixGroupAd_one]
  have h0g:g 0=z:=by simp [g,actualMatrixGroupExp_zero,actualMatrixGroupAd_one]
  have he:(fun t:ℝ=>B (f t) (g t))=(fun _:ℝ=>B y z):=by
    funext t
    exact actualMatrixGroupAveragedForm_invariant D μ _ y z
  change HasDerivAt (fun t:ℝ=>B (f t) (g t))
    (B (actualMatrixGroupBracket D x y) (g 0)+B (f 0) (actualMatrixGroupBracket D x z)) 0 at hd
  rw [he,h0f,h0g] at hd
  exact hd.unique (hasDerivAt_const _ _)

end
end HomogeneousRanders
