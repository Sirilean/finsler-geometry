import HomogeneousRanders.ActualMetricRescaling
import HomogeneousRanders.ActualGlobalKillingMomentum
import HomogeneousRanders.ActualJacobiScaling

/-! Actual unit geodesic and normal Jacobi time change under
positive constant metric scaling. The spray is unchanged as a
function of velocity, and its positive velocity homogeneity
controls the two differentiated spray terms. Thus true conjugate
times are multiplied by the same metric factor, including the
first positive time. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Set Filter Topology

theorem actualDerivTimeMul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ→E) (a t : ℝ) (ha : a≠0) :
    deriv (fun r=>f (a*r)) t=a • deriv f (a*t) := by
  have hclock (r : ℝ) : HasDerivAt (fun r : ℝ=>a*r) a r := by
    simpa using (hasDerivAt_id r).const_mul a
  by_cases h : DifferentiableAt ℝ f (a*t)
  · exact (h.hasDerivAt.scomp t (hclock t)).deriv
  · have hn : ¬DifferentiableAt ℝ (fun r=>f (a*r)) t := by
      intro hd
      have h1 : a⁻¹*(a*t)=t := by rw [←mul_assoc,inv_mul_cancel₀ ha,one_mul]
      have h2 : DifferentiableAt ℝ (fun r : ℝ=>a⁻¹*r) (a*t) := by fun_prop
      rw [←h1] at hd
      have hh := hd.comp (a*t) h2
      have he : (fun r=>f (a*(a⁻¹*r)))=f := by
        funext r
        rw [←mul_assoc,mul_inv_cancel₀ ha,one_mul]
      change DifferentiableAt ℝ (fun r=>f (a*(a⁻¹*r))) (a*t) at hh
      rw [he] at hh
      exact h hh
    rw [deriv_zero_of_not_differentiableAt hn,deriv_zero_of_not_differentiableAt h,smul_zero]

theorem actualDerivConstSmulNonzero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ→E) (a t : ℝ) (ha : a≠0) :
    deriv (fun r=>a • f r) t=a • deriv f t := by
  have h := actualFderivConstSmulNonzero f t a ha
  exact congrArg (fun D : ℝ→L[ℝ]E=>D 1) h

theorem actualSecondDerivTimeMul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ→E) (a t : ℝ) (ha : a≠0) :
    deriv (deriv (fun r=>f (a*r))) t=a^2 • deriv (deriv f) (a*t) := by
  have he : deriv (fun r=>f (a*r))=(fun r=>a • deriv f (a*r)) :=
    funext (fun r=>actualDerivTimeMul f a r ha)
  rw [he,actualDerivConstSmulNonzero _ a t ha,actualDerivTimeMul _ a t ha,smul_smul,pow_two]

theorem actualSprayBaseTimeScale {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q v : Vec (Fin n))
    (hq : q∈C.U) (hv : v≠0) (a : ℝ) (ha : 0<a) :
    fderiv ℝ (fun p=>spray (chartEnergy F C) p (a • v)) q=
      a^2 • fderiv ℝ (fun p=>spray (chartEnergy F C) p v) q := by
  have he : (fun p=>spray (chartEnergy F C) p (a • v))=ᶠ[nhds q]
      (fun p=>a^2 • spray (chartEnergy F C) p v) := by
    filter_upwards [C.openU.mem_nhds hq] with p hp
    exact actualCanonicalSprayScale F C p v hp hv a ha
  rw [he.fderiv_eq,actualFderivConstSmulNonzero _ _ _ (pow_ne_zero 2 ha.ne')]

theorem actualSprayVerticalTimeScale {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q v w : Vec (Fin n))
    (hq : q∈C.U) (hv : v≠0) (a : ℝ) (ha : 0<a) :
    fderiv ℝ (spray (chartEnergy F C) q) (a • v) (a • w)=
      a^2 • fderiv ℝ (spray (chartEnergy F C) q) v w := by
  let G := spray (chartEnergy F C) q
  let M : Vec (Fin n)→L[ℝ]Vec (Fin n) := a • ContinuousLinearMap.id ℝ _
  have hM (z : Vec (Fin n)) : M z=a • z := rfl
  have hd := ((actualCanonicalSpraySmooth F C q (a • v) hq (smul_ne_zero ha.ne' hv)).comp
    (a • v) (by fun_prop : ContDiffAt ℝ ∞ (fun z : Vec (Fin n)=>(q,z)) (a • v))).differentiableAt (by simp)
  have hd' : DifferentiableAt ℝ G (a • v) := hd
  have hs : HasFDerivAt (fun z=>G (a • z)) ((fderiv ℝ G (a • v)).comp M) v :=
    (hd'.hasFDerivAt.comp v M.hasFDerivAt)
  have he : (fun z=>G (a • z))=ᶠ[nhds v](fun z=>a^2 • G z) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hv] with z hz
    exact actualCanonicalSprayScale F C q z hq hz a ha
  have hD := congrArg (fun D : Vec (Fin n)→L[ℝ]Vec (Fin n)=>D w)
    (hs.fderiv.symm.trans (he.fderiv_eq.trans (actualFderivConstSmulNonzero G v _ (pow_ne_zero 2 ha.ne'))))
  exact hD

theorem actualSprayMetricBaseFDerivEq {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (s : ℝ) (hs : 0<s) (C : SphereChart ι n)
    (q v : Vec (Fin n)) (hq : q∈C.U) (hv : v≠0) :
    fderiv ℝ (fun p=>spray (chartEnergy (actualScaledSphereMetric F s hs) C) p v) q=
      fderiv ℝ (fun p=>spray (chartEnergy F C) p v) q := by
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [C.openU.mem_nhds hq] with p hp
  exact actualSprayMetricScale F s hs C p v hp hv

theorem actualSprayMetricVerticalFDerivEq {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (s : ℝ) (hs : 0<s) (C : SphereChart ι n)
    (q v : Vec (Fin n)) (hq : q∈C.U) (hv : v≠0) :
    fderiv ℝ (spray (chartEnergy (actualScaledSphereMetric F s hs) C) q) v=
      fderiv ℝ (spray (chartEnergy F C) q) v := by
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [isOpen_compl_singleton.mem_nhds hv] with w hw
  exact actualSprayMetricScale F s hs C q w hq hw

theorem actualUnitGeodesicMetricTimeScale {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (s : ℝ) (hs : 0<s)
    (γ : ℝ→Vec ι) (hγ : UnitGeodesic n F γ) :
    UnitGeodesic n (actualScaledSphereMetric F s hs) (fun t=>γ (s⁻¹*t)) := by
  let a := s⁻¹
  have ha : 0<a := inv_pos.mpr hs
  refine ⟨hγ.1.comp (by fun_prop),?_,?_⟩
  · intro t
    obtain ⟨hx,hy,hu⟩ := hγ.2.1 (a*t)
    rw [actualDerivTimeMul γ a t ha.ne']
    refine ⟨hx,tangentScaled _ _ a hy,?_⟩
    change s*F.F (γ (a*t)) (a • deriv γ (a*t))=1
    rw [F.posHomogeneous _ _ _ hx hy ha,hu,mul_one]
    exact mul_inv_cancel₀ hs.ne'
  · intro C t ht
    let q := fun r=>C.Y (γ r)
    obtain ⟨hq,_,_,hv⟩ := geodesicChartVelocity F C γ hγ (a*t) ht
    change deriv (deriv (fun r=>q (a*r))) t=
      (-2:ℝ) • spray (chartEnergy (actualScaledSphereMetric F s hs) C) (q (a*t)) (deriv (fun r=>q (a*r)) t)
    rw [actualSecondDerivTimeMul q a t ha.ne',actualDerivTimeMul q a t ha.ne',hγ.2.2 C (a*t) ht,
      actualSprayMetricScale F s hs C _ _ hq (smul_ne_zero ha.ne' hv),
      actualCanonicalSprayScale F C _ _ hq hv a ha,smul_comm]

theorem actualNormalJacobiMetricTimeScale {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (s : ℝ) (hs : 0<s)
    (γ J : ℝ→Vec ι) (hγ : UnitGeodesic n F γ) (hJ : NormalJacobi n F γ J) :
    NormalJacobi n (actualScaledSphereMetric F s hs) (fun t=>γ (s⁻¹*t)) (fun t=>J (s⁻¹*t)) := by
  let a := s⁻¹
  have ha : 0<a := inv_pos.mpr hs
  refine ⟨hJ.1.comp (by fun_prop),?_,?_⟩
  · intro t
    obtain ⟨hx,hy,hu⟩ := hγ.2.1 (a*t)
    obtain ⟨hJT,hJN⟩ := hJ.2.1 (a*t)
    have hyn : deriv γ (a*t)≠0 := by
      intro h
      rw [h,F.zero _ hx] at hu
      norm_num at hu
    refine ⟨hJT,?_⟩
    rw [actualDerivTimeMul γ a t ha.ne']
    change fibreHessian (fun x y=>s*F.F x y) (γ (a*t)) (a • deriv γ (a*t))
      (a • deriv γ (a*t)) (J (a*t))=0
    rw [actualFibreHessianMetricScale F.F s hs,
      actualPrimalHessianScale F _ _ _ _ a hx hy (tangentScaled _ _ _ hy) hJT hyn ha,
      fibreHessianSmulFirst,hJN,mul_zero,mul_zero]
  · intro C t ht
    let q := fun r=>C.Y (γ r)
    let j := fun r=>fderiv ℝ C.Y (γ r) (J r)
    obtain ⟨hq,_,_,hv⟩ := geodesicChartVelocity F C γ hγ (a*t) ht
    change deriv (deriv (fun r=>j (a*r))) t=
      (-2:ℝ) •
        (fderiv ℝ (fun p=>spray (chartEnergy (actualScaledSphereMetric F s hs) C) p
          (deriv (fun r=>q (a*r)) t)) (q (a*t)) (j (a*t))+
         fderiv ℝ (spray (chartEnergy (actualScaledSphereMetric F s hs) C) (q (a*t)))
          (deriv (fun r=>q (a*r)) t) (deriv (fun r=>j (a*r)) t))
    rw [actualSecondDerivTimeMul j a t ha.ne',actualDerivTimeMul q a t ha.ne',actualDerivTimeMul j a t ha.ne',
      hJ.2.2 C (a*t) ht,
      actualSprayMetricBaseFDerivEq F s hs C _ _ hq (smul_ne_zero ha.ne' hv),
      actualSprayMetricVerticalFDerivEq F s hs C _ _ hq (smul_ne_zero ha.ne' hv),
      actualSprayBaseTimeScale F C _ _ hq hv a ha,
      actualSprayVerticalTimeScale F C _ _ _ hq hv a ha]
    rw [ContinuousLinearMap.smul_apply,←smul_add,smul_comm]

theorem actualConjugateMetricTimeScale {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (s : ℝ) (hs : 0<s)
    (γ : ℝ→Vec ι) (hγ : UnitGeodesic n F γ) (T : ℝ)
    (h : ConjugateAt n F γ T) :
    ConjugateAt n (actualScaledSphereMetric F s hs) (fun t=>γ (s⁻¹*t)) (s*T) := by
  obtain ⟨J,hJ,hJ0,hJT,hJd⟩ := h
  refine ⟨fun t=>J (s⁻¹*t),actualNormalJacobiMetricTimeScale F s hs γ J hγ hJ,?_,?_,?_⟩
  · simp [hJ0]
  · dsimp only; rw [←mul_assoc,inv_mul_cancel₀ hs.ne',one_mul,hJT]
  · rw [actualDerivTimeMul J s⁻¹ 0 (inv_ne_zero hs.ne'),mul_zero]
    exact smul_ne_zero (inv_ne_zero hs.ne') hJd

theorem actualMetricScaleInverse {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (s : ℝ) (hs : 0<s) :
    actualScaledSphereMetric (actualScaledSphereMetric F s hs) s⁻¹ (inv_pos.mpr hs)=F := by
  have extF (A B : SphereMetric ι) (he : A.F = B.F) : A = B := by
    cases A; cases B; cases he; rfl
  apply extF
  funext x y
  change s⁻¹*(s*F.F x y) = F.F x y
  rw [←mul_assoc,inv_mul_cancel₀ hs.ne',one_mul]

theorem actualFirstConjugateMetricTimeScale {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (s : ℝ) (hs : 0<s)
    (γ : ℝ→Vec ι) (hγ : UnitGeodesic n F γ) (T : ℝ)
    (h : FirstConjugateAt n F γ T) :
    FirstConjugateAt n (actualScaledSphereMetric F s hs) (fun t=>γ (s⁻¹*t)) (s*T) := by
  let F' := actualScaledSphereMetric F s hs
  let γ' := fun t=>γ (s⁻¹*t)
  have hγ' : UnitGeodesic n F' γ' := actualUnitGeodesicMetricTimeScale F s hs γ hγ
  refine ⟨mul_pos hs h.1,actualConjugateMetricTimeScale F s hs γ hγ T h.2.1,?_⟩
  intro r hr hrT hc
  have hrev := actualConjugateMetricTimeScale F' s⁻¹ (inv_pos.mpr hs) γ' hγ' r hc
  have he : (fun t=>γ' ((s⁻¹)⁻¹*t))=γ := by
    funext t
    dsimp [γ']
    rw [inv_inv,←mul_assoc,inv_mul_cancel₀ hs.ne',one_mul]
  rw [actualMetricScaleInverse F s hs,he] at hrev
  exact h.2.2 (s⁻¹*r) (mul_pos (inv_pos.mpr hs) hr)
    (by rw [←div_eq_inv_mul];exact (div_lt_iff₀ hs).2 (by simpa [mul_comm] using hrT)) hrev

theorem actualCommonTimeScalePi {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (γ : ℝ→Vec ι) (hγ : UnitGeodesic n F γ)
    (T : ℝ) (h : FirstConjugateAt n F γ T) :
    let s := Real.pi/T
    FirstConjugateAt n (actualScaledSphereMetric F s (div_pos Real.pi_pos h.1))
      (fun t=>γ (s⁻¹*t)) Real.pi := by
  let s := Real.pi/T
  have hs : 0<s := div_pos Real.pi_pos h.1
  have he : s*T=Real.pi := by dsimp [s];field_simp [h.1.ne']
  simpa only [he] using actualFirstConjugateMetricTimeScale F s hs γ hγ T h

end
end HomogeneousRanders
