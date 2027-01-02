import HomogeneousRanders.ActualPositiveScalarSturm
import HomogeneousRanders.ActualLiouvilleTraceCriterion

/-! A compact genuine unit tangent state space yields the uniform
positive scalar coefficient needed for the explicit comparison. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff BigOperators

theorem actualScalarStateTrace {n : ℕ} (hn : 2≤n)
    (F : SphereMetric (Fin (n+1))) (hflag : ScalarFlag n F)
    (γ : ℝ→Vec (Fin (n+1))) (hγ : UnitGeodesic n F γ) (t : ℝ) :
    stateRicci F (⟨(γ t,deriv γ t),hγ.2.1 t⟩ : UnitTangent F)=
      ((n:ℝ)-1)*actualGlobalScalarGeneral F hflag hn γ hγ t := by
  let C := actualCurveChosenChart hflag.1 γ (fun r=>(hγ.2.1 r).1) t
  have hC := actualCurveChosenChartMember hflag.1 γ (fun r=>(hγ.2.1 r).1) t
  let q := fun r=>C.Y (γ r)
  let v := deriv q
  obtain ⟨hqt,hqs,hvel,hvt⟩ := geodesicChartVelocity F C γ hγ t hC
  have hX : C.X (q t)=γ t := C.rightInverse _ hC
  have hq := (hqs.differentiableAt (by simp)).hasDerivAt
  have hv : HasDerivAt v ((-2:ℝ) • spray (chartEnergy F C) (q t) (v t)) t := by
    have hvs : ContDiffAt ℝ ∞ v t := (hqs.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
    have eq : deriv v t = (-2:ℝ) • spray (chartEnergy F C) (q t) (v t) := hγ.2.2 C t hC
    rw [←eq]; exact (hvs.differentiableAt (by simp)).hasDerivAt
  have hR := actualCanonicalRadialCurvatureAlongGeodesic F C q v t hqt hvt hq hv
  have hN := actualGlobalScalarNormalOperatorGeneral F hflag hn γ hγ C t hC
  have hG := actualChartMatrixPositive F C (q t) (v t) (v t) hqt hvt hvt
  have hTrace := scalarNormalTrace (gMatrix (chartEnergy F C) (q t) (v t))
    (curvatureMatrix (chartEnergy F C) (q t) (v t)) (v t)
    (actualGlobalScalarGeneral F hflag hn γ hγ t) hG.ne' hR hN
  rw [actualStateRicciRegistration F hflag.1 _ C (q t) (v t) hqt hX hvel]
  exact hTrace

theorem actualPositiveScalarCoefficientOfPositiveTrace {n : ℕ} (hn : 2≤n)
    (F : SphereMetric (Fin (n+1))) (hflag : ScalarFlag n F)
    (γ : ℝ→Vec (Fin (n+1))) (hγ : UnitGeodesic n F γ)
    (hPos : ∀ z : UnitTangent F,0<stateRicci F z) :
    ∃ c : ℝ,0<c ∧ ∀ t,c^2≤actualGlobalScalarGeneral F hflag hn γ hγ t := by
  letI : CompactSpace (UnitTangent F) := isCompact_iff_compactSpace.mp (actualFinslerUnitTangentCompact F)
  have hNE : (univ:Set (UnitTangent F)).Nonempty := ⟨⟨(γ 0,deriv γ 0),hγ.2.1 0⟩,mem_univ _⟩
  obtain ⟨z,hz,hmin⟩ := isCompact_univ.exists_isMinOn hNE (actualStateRicciContinuous F hflag.1).continuousOn
  have hn' : (1:ℝ)<(n:ℝ) := by exact_mod_cast (show 1<n by omega)
  let m := stateRicci F z/((n:ℝ)-1)
  have hm : 0<m := div_pos (hPos z) (sub_pos.mpr hn')
  refine ⟨Real.sqrt m,Real.sqrt_pos.2 hm,?_⟩
  intro t
  rw [Real.sq_sqrt hm.le]
  have ht := hmin (mem_univ (⟨(γ t,deriv γ t),hγ.2.1 t⟩ : UnitTangent F))
  change stateRicci F z ≤ stateRicci F (⟨(γ t,deriv γ t),hγ.2.1 t⟩ : UnitTangent F) at ht
  rw [actualScalarStateTrace hn F hflag γ hγ t] at ht
  exact (div_le_iff₀ (sub_pos.mpr hn')).mpr (by simpa [mul_comm] using ht)

theorem actualPositiveScalarTraceConjugate {n : ℕ} (hn : 2≤n)
    (F : SphereMetric (Fin (n+1))) (hflag : ScalarFlag n F)
    (γ : ℝ→Vec (Fin (n+1))) (hγ : UnitGeodesic n F γ)
    (hPos : ∀ z : UnitTangent F,0<stateRicci F z) :
    ∃ t,0<t ∧ ConjugateAt n F γ t := by
  obtain ⟨c,hc,hK⟩ := actualPositiveScalarCoefficientOfPositiveTrace hn F hflag γ hγ hPos
  obtain ⟨t,ht,_,hConj⟩ := actualSpherePositiveScalarConjugate F hflag hn γ hγ c hc (fun s _=>hK s)
  exact ⟨t,ht,hConj⟩

end
end HomogeneousRanders
