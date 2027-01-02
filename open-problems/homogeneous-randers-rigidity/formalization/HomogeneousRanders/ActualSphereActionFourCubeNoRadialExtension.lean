import HomogeneousRanders.ActualSphereActionFourCubeFtc

/-! A genuine C² map from ℝ⁴ into S³ cannot agree with the radial
normalization in neighbourhoods of all faces of a nondegenerate
cube. The explicit determinant flux is divergence-free, so its
total flux is zero by finite-product Fubini and one-dimensional
FTC. Every face pair has strictly positive net flux, contradiction. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal

theorem actualSphereFluxField_contDiff (F:ActualV4→ActualV4) (hF:ContDiff ℝ 2 F):
    ContDiff ℝ 1 (actualSphereFluxField F):=by
  have hF1:ContDiff ℝ 1 F:=hF.of_le (by norm_num)
  have hD1:∀ i:Fin 4,ContDiff ℝ 1 (fun x=>actualFluxD F x i):=by
    intro i
    exact (hF.fderiv_right (by norm_num:1+1≤(2:WithTop ℕ∞))).clm_apply contDiff_const
  have hdet (i j k : Fin 4) : ContDiff ℝ 1 (fun x => actualDet4 (F x) (actualFluxD F x i) (actualFluxD F x j) (actualFluxD F x k)) := by
    have hf := contDiff_pi.mp hF1
    have hd := fun i => contDiff_pi.mp (hD1 i)
    unfold actualDet4 actualDet3Rows
    repeat' first | apply ContDiff.add | apply ContDiff.sub | apply ContDiff.mul | apply ContDiff.neg | exact hf _ | exact hd _ _
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact hdet 1 2 3
  · exact (hdet 0 2 3).neg
  · exact hdet 0 1 3
  · exact (hdet 0 1 2).neg

theorem actualSphereFluxPartial_coordinate (F:ActualV4→ActualV4) (hF:ContDiff ℝ 2 F)
    (x:ActualV4) (i:Fin 4):
    actualSphereFluxPartial F x i=actualCoordinateDerivative (fun y=>actualSphereFluxField F y i) i x:=by
  let g:=fun y=>actualSphereFluxField F y i
  have hg:ContDiff ℝ 1 g:=(ContinuousLinearMap.proj i : ActualV4 →L[ℝ] ℝ).contDiff.comp (actualSphereFluxField_contDiff F hF)
  have hl:HasDerivAt (fun t:ℝ=>x+t • localBasis i) (localBasis i) 0:=by
    simpa only [zero_add,one_smul] using (hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id 0).smul_const (localBasis i))
  have h:=((hg.differentiable (by norm_num) (x+(0:ℝ) • localBasis i)).hasFDerivAt.comp_hasDerivAt 0 hl)
  simpa [actualSphereFluxPartial,actualCoordinateDerivative,g] using h.deriv

theorem actualCubeMeasure_mass (R:ℝ):
    actualCubeMeasure R univ=ENNReal.ofReal (2*R):=by
  unfold actualCubeMeasure
  rw [(MeasurableEmbedding.subtype_coe (measurableSet_Icc : MeasurableSet (Icc (-R) R))).comap_apply volume univ, Set.image_univ, Subtype.range_coe, Real.volume_Icc, show R- -R=2*R by ring]

theorem actualCubeProductMeasure_mass (R:ℝ) (m:ℕ):
    actualCubeProductMeasure R m univ=(ENNReal.ofReal (2*R))^m:=by
  unfold actualCubeProductMeasure
  rw [Measure.pi_univ]
  simp [actualCubeMeasure_mass]

theorem actualCubeContinuous_integral_strictPositive {R:ℝ} (hR:0<R) {m:ℕ}
    (g:ActualCube R m→ℝ) (hg:Continuous g) (hPos:∀ x,0<g x):
    0<∫ x,g x ∂actualCubeProductMeasure R m:=by
  let ν:=actualCubeProductMeasure R m
  let a:ActualCube R m:=fun _=>⟨0,by constructor <;> linarith⟩
  obtain ⟨p,hp,hmin⟩:=(isCompact_univ:IsCompact (univ:Set (ActualCube R m))).exists_isMinOn
    ⟨a,mem_univ _⟩ hg.continuousOn
  have hi:Integrable g ν:=hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hle:∫ _ :ActualCube R m,g p ∂ν≤∫ x,g x ∂ν:=
    integral_mono (integrable_const _) hi (fun x=>hmin (mem_univ x))
  have hMass:0<(ν univ).toReal:=by
    apply ENNReal.toReal_pos
    · rw [show ν=actualCubeProductMeasure R m from rfl,actualCubeProductMeasure_mass]
      exact (pow_ne_zero _ (by positivity))
    · exact measure_ne_top _ _
  rw [integral_const,smul_eq_mul,measureReal_def] at hle
  exact (mul_pos hMass (hPos p)).trans_le hle

theorem actualSphereFlux_facePositive (R:ℝ) (hR:0<R)
    (F:ActualV4→ActualV4) (hF:ContDiff ℝ 2 F)
    (hBoundary:∀ (x:ActualV4) (i:Fin 4),(x i=R∨x i= -R)→F=ᶠ[nhds x] actualRadialFour)
    (i:Fin 4) (y:ActualCube R 3):
    0<actualSphereFluxField F (actualFourCubeSlice i R (actualCubeVec y)) i-
      actualSphereFluxField F (actualFourCubeSlice i (-R) (actualCubeVec y)) i:=by
  let p:=actualFourCubeSlice i R (actualCubeVec y)
  let q:=actualFourCubeSlice i (-R) (actualCubeVec y)
  have hp:p i=R:=by simp [p,actualFourCubeSlice]
  have hq:q i= -R:=by simp [q,actualFourCubeSlice]
  have hP:=actualSphereFlux_outward_positive F hF p i (by rw [hp];exact hR.ne')
    (hBoundary p i (Or.inl hp))
  have hQ:=actualSphereFlux_outward_positive F hF q i (by rw [hq];exact neg_ne_zero.mpr hR.ne')
    (hBoundary q i (Or.inr hq))
  rw [hp] at hP
  rw [hq] at hQ
  have h1:0<actualSphereFluxField F p i:=by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hR.le hn)) hP
  have h2:actualSphereFluxField F q i<0:=by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (by linarith : -R≤0) hn)) hQ
  exact sub_pos.mpr (h2.trans h1)

theorem actualSphereFlux_noRadialCube (R:ℝ) (hR:0<R)
    (F:ActualV4→ActualV4) (hF:ContDiff ℝ 2 F)
    (hUnit:∀ x,dot (F x) (F x)=1)
    (hBoundary:∀ (x:ActualV4) (i:Fin 4),(x i=R∨x i= -R)→F=ᶠ[nhds x] actualRadialFour):False:=by
  let μ:=actualCubeProductMeasure R 4
  let ν:=actualCubeProductMeasure R 3
  let g:=fun i:Fin 4=>fun x=>actualSphereFluxField F x i
  have hg:∀ i,ContDiff ℝ 1 (g i):=fun i=>
    (ContinuousLinearMap.proj i : ActualV4 →L[ℝ] ℝ).contDiff.comp (actualSphereFluxField_contDiff F hF)
  let P:=fun i:Fin 4=>fun x:ActualCube R 4=>actualCoordinateDerivative (g i) i (actualCubeVec x)
  have hP:∀ i,Integrable (P i) μ:=fun i=>
    ((actualCoordinateDerivative_continuous (g i) (hg i) i).comp actualCubeVec_continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hZero:∀ x:ActualCube R 4,∑ i:Fin 4,P i x=0:=by
    intro x
    have h:=actualSphereFluxDivergence_zero F hF hUnit (actualCubeVec x)
    simp only [actualSphereFluxDivergence,actualSphereFluxPartial_coordinate F hF] at h
    exact h
  have hSum:(∑ i:Fin 4,∫ x:ActualCube R 4,P i x ∂μ)=0:=by
    rw [←integral_finset_sum Finset.univ (f:=P) (fun i _=>hP i)]
    simp_rw [hZero]
    simp
  have hIntPos:∀ i:Fin 4,0<∫ x:ActualCube R 4,P i x ∂μ:=by
    intro i
    let face:=fun y:ActualCube R 3=>g i (actualFourCubeSlice i R (actualCubeVec y))-
      g i (actualFourCubeSlice i (-R) (actualCubeVec y))
    have hf:Continuous face:=((hg i).continuous.comp ((actualFourCubeSlice_continuous i).comp
      (continuous_const.prodMk actualCubeVec_continuous))).sub
      ((hg i).continuous.comp ((actualFourCubeSlice_continuous i).comp
      (continuous_const.prodMk actualCubeVec_continuous)))
    have hPos:∀ y,0<face y:=actualSphereFlux_facePositive R hR F hF hBoundary i
    change 0<∫ x:ActualCube R 4,actualCoordinateDerivative (g i) i (actualCubeVec x) ∂μ
    rw [actualFourCubeFtc R hR.le (g i) (hg i) i]
    exact actualCubeContinuous_integral_strictPositive hR face hf hPos
  have hp:0<∑ i:Fin 4,∫ x:ActualCube R 4,P i x ∂μ:=
    Finset.sum_pos (fun i _=>hIntPos i) Finset.univ_nonempty
  linarith

end
end HomogeneousRanders
