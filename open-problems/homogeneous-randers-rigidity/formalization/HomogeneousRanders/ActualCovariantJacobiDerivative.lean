import HomogeneousRanders.ActualChartNormalPairing

/-! The actual coordinate Jacobi equation implies the derivative
equation for DJ. The derivative of the canonical N is the genuine
geodesic rate, rather than an independent tensor field. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open scoped BigOperators

theorem matrixActCurveDerivative {n : ℕ}
    (N : ℝ → Matrix (Fin n) (Fin n) ℝ) (J : ℝ → Vec (Fin n))
    (t : ℝ) (Nd : Matrix (Fin n) (Fin n) ℝ) (Jd : Vec (Fin n))
    (hN : ∀ i j, HasDerivAt (fun r => N r i j) (Nd i j) t)
    (hJ : HasDerivAt J Jd t) :
    HasDerivAt (fun r => matrixAct (N r) (J r))
      (matrixAct Nd (J t)+matrixAct (N t) Jd) t := by
  apply hasDerivAt_pi.2
  intro i
  have hj : ∀ j, HasDerivAt (fun r => J r j) (Jd j) t :=
    fun j => (ContinuousLinearMap.proj j : Vec (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hJ
  have h := HasDerivAt.fun_sum (u:=Finset.univ)
    (fun j _ => (hN i j).mul (hj j))
  convert h using 1
  simp [matrixAct,Finset.sum_add_distrib,Pi.add_apply]

theorem actualChartJacobiSmooth {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (γ J : ℝ → Vec ι) (hγ : UnitGeodesic n F γ)
    (hJ : NormalJacobi n F γ J) (t : ℝ) (ht : γ t∈C.X '' C.U) :
    ContDiffAt ℝ ∞ (fun r => fderiv ℝ C.Y (γ r) (J r)) t := by
  have hy := C.smoothY.contDiffAt (C.YdomainOpen.mem_nhds (C.imageInYdomain ht))
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ C.Y) (γ t) := hy.fderiv_right (by simp)
  exact (hd.comp t hγ.1.contDiffAt).clm_apply hJ.1.contDiffAt

theorem actualCanonicalJacobiCovariantDerivative {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (γ J : ℝ → Vec ι) (hγ : UnitGeodesic n F γ)
    (hJ : NormalJacobi n F γ J) (t : ℝ) (ht : γ t∈C.X '' C.U) :
    let q := fun r => C.Y (γ r)
    let v := deriv q
    let j := fun r => fderiv ℝ C.Y (γ r) (J r)
    let L := chartEnergy F C
    let N := fun r => sprayVerticalMatrix L (q r) (v r)
    HasDerivAt (covariantFieldValue N j)
      (-matrixAct (N t) (covariantFieldValue N j t)-
       matrixAct (curvatureMatrix L (q t) (v t)) (j t)) t := by
  let q := fun r => C.Y (γ r)
  let v := deriv q
  let j := fun r => fderiv ℝ C.Y (γ r) (J r)
  let L := chartEnergy F C
  let N := fun r => sprayVerticalMatrix L (q r) (v r)
  obtain ⟨hqt,hqs,_,hvt⟩ := geodesicChartVelocity F C γ hγ t ht
  have hq : HasDerivAt q (v t) t := (hqs.differentiableAt (by simp)).hasDerivAt
  have hv : HasDerivAt v ((-2:ℝ) • spray L (q t) (v t)) t := by
    have hd : ContDiffAt ℝ ∞ v t := (hqs.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
    have he : deriv v t = (-2:ℝ) • spray L (q t) (v t) := hγ.2.2 C t ht
    rw [←he]
    exact (hd.differentiableAt (by simp)).hasDerivAt
  have hjs : ContDiffAt ℝ ∞ j t := actualChartJacobiSmooth F C γ J hγ hJ t ht
  have hj : HasDerivAt j (deriv j t) t := (hjs.differentiableAt (by simp)).hasDerivAt
  have hjd : HasDerivAt (deriv j) (deriv (deriv j) t) t :=
    by
      have hd : ContDiffAt ℝ ∞ (deriv j) t := (hjs.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
      exact (hd.differentiableAt (by simp)).hasDerivAt
  have hN : ∀ i j, HasDerivAt (fun r => N r i j)
      (sprayVerticalRate L (q t) (v t) i j) t := by
    intro i j
    have hS := (contDiffAt_pi.1 (actualCanonicalSpraySmooth F C (q t) (v t) hqt hvt)) i
    have hn := localSmoothPartialY (sprayComp L i) (q t) (v t) hS j
    exact verticalEntryDerivativeAlongGeodesic L q v t i j hq hv (hn.differentiableAt (by simp))
  have hlinear : deriv (deriv j) t=(-2:ℝ) •
      (matrixAct (sprayBaseMatrix L (q t) (v t)) (j t)+
       matrixAct (N t) (deriv j t)) := by
    have h := hJ.2.2 C t ht
    convert h using 2
    have hs := (actualCanonicalSpraySmooth F C (q t) (v t) hqt hvt).differentiableAt (by simp)
    have act (f : Vec (Fin n) → Vec (Fin n)) (x w : Vec (Fin n)) (hf : DifferentiableAt ℝ f x) :
        matrixAct (fun a b => fderiv ℝ (fun z => f z a) x (localBasis b)) w = fderiv ℝ f x w := by
      funext i
      have hp := (ContinuousLinearMap.proj i : Vec (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp x hf.hasFDerivAt
      have he := congrArg (fun A : Vec (Fin n) →L[ℝ] ℝ => A w) hp.fderiv
      change fderiv ℝ (fun z => f z i) x w = (fderiv ℝ f x w) i at he
      rw [←he,derivativeCoordinateExpansion]
      apply Finset.sum_congr rfl
      intro a _
      exact mul_comm _ _
    exact congrArg₂ (· + ·)
      (act (fun z => spray L z (v t)) (q t) (j t) (hs.comp (f := fun z => (z,v t)) (q t) (differentiableAt_id.prodMk (differentiableAt_const (v t)))))
      (act (spray L (q t)) (v t) (deriv j t) (hs.comp (f := fun z => (q t,z)) (v t) ((differentiableAt_const (q t)).prodMk differentiableAt_id)))
  have hreduce := canonicalJacobiReduction L (q t) (v t) (j t) (deriv j t)
    (deriv (deriv j) t) hlinear
  have hder := hjd.add (matrixActCurveDerivative N j t _ _ hN hj)
  convert hder using 1
  rw [covariantFieldValue,matrixActAddActual]
  funext i
  have he := congrArg (fun z : Vec (Fin n) => z i) hreduce
  simp only [Pi.add_apply,Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] at he ⊢
  linarith

end
end HomogeneousRanders
