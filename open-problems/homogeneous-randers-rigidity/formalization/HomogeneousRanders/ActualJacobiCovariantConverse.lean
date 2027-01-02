import HomogeneousRanders.ActualScalarConjugateNecessary
import HomogeneousRanders.ActualSU2ScalarFundamental

/-! Reverse the actual covariant Jacobi reduction for a smooth
coordinate field. The second covariant derivative equation
implies the original canonical linearized spray, so constructing
a covariant solution suffices to obtain a genuine NormalJacobi. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

theorem scalarJacobiSolutionsSmooth (κ g gp : ℝ → ℝ)
    (hκ : ContDiff ℝ ∞ κ) (hg : ∀ t, HasDerivAt g (gp t) t)
    (hgp : ∀ t, HasDerivAt gp (-κ t*g t) t) :
    ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ gp := by
  have hd : Differentiable ℝ g := fun t => (hg t).differentiableAt
  have hdp : Differentiable ℝ gp := fun t => (hgp t).differentiableAt
  have hfinite : ∀ m : ℕ, ContDiff ℝ m g ∧ ContDiff ℝ m gp := by
    intro m
    induction m with
    | zero => exact ⟨by simpa using hd.continuous,by simpa using hdp.continuous⟩
    | succ m ih =>
      have h1 : ContDiff ℝ m (deriv g) := by
        rw [show deriv g=gp from funext (fun t => (hg t).deriv)]
        exact ih.2
      have h2 : ContDiff ℝ m (deriv gp) := by
        rw [show deriv gp=(fun t => -κ t*g t) from funext (fun t => (hgp t).deriv)]
        exact ((hκ.of_le (WithTop.coe_le_coe.mpr (le_top : (m:ℕ∞) ≤ ⊤))).neg.mul ih.1)
      exact ⟨contDiff_succ_iff_deriv.mpr ⟨hd,by simp,h1⟩,
        contDiff_succ_iff_deriv.mpr ⟨hdp,by simp,h2⟩⟩
  exact ⟨contDiff_infty.mpr (fun m => (hfinite m).1),
    contDiff_infty.mpr (fun m => (hfinite m).2)⟩

theorem coordinateCovariantLinearCombination {n : ℕ} (L : LocalL n)
    (q v j k : ℝ → Vec (Fin n)) (a b : ℝ → ℝ) (t a' b' : ℝ)
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t)
    (hj : DifferentiableAt ℝ j t) (hk : DifferentiableAt ℝ k t) :
    coordinateCovariantAt L q v (fun r => a r • j r+b r • k r) t=
      a' • j t+a t • coordinateCovariantAt L q v j t+
        b' • k t+b t • coordinateCovariantAt L q v k t := by
  have h := (ha.smul hj.hasDerivAt).add (hb.smul hk.hasDerivAt)
  unfold coordinateCovariantAt
  change deriv (a • j + b • k) t + fderiv ℝ (spray L (q t)) (v t) (a t • j t + b t • k t) = _
  rw [h.deriv,map_add,map_smul,map_smul,smul_add,smul_add]
  abel

theorem actualCoordinateSecondCovariantConverse {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (γ : ℝ → Vec ι)
    (hγ : UnitGeodesic n F γ) (t : ℝ) (ht : γ t∈C.X '' C.U)
    (j : ℝ → Vec (Fin n)) (hjs : ContDiffAt ℝ ∞ j t)
    (hD : let q := fun r => C.Y (γ r)
      let v := deriv q
      let L := chartEnergy F C
      coordinateCovariantAt L q v (fun r => coordinateCovariantAt L q v j r) t=
        -matrixAct (curvatureMatrix L (q t) (v t)) (j t)) :
    let q := fun r => C.Y (γ r)
    let v := deriv q
    let L := chartEnergy F C
    deriv (deriv j) t=(-2:ℝ) •
      (fderiv ℝ (fun p => spray L p (v t)) (q t) (j t)+
       fderiv ℝ (spray L (q t)) (v t) (deriv j t)) := by
  let q := fun r => C.Y (γ r)
  let v := deriv q
  let L := chartEnergy F C
  let N := fun r => sprayVerticalMatrix L (q r) (v r)
  let D := fun r => coordinateCovariantAt L q v j r
  obtain ⟨hqt,hqs,_,hvt⟩ := geodesicChartVelocity F C γ hγ t ht
  have hq : HasDerivAt q (v t) t := (hqs.differentiableAt (by simp)).hasDerivAt
  have hv : HasDerivAt v ((-2:ℝ) • spray L (q t) (v t)) t := by
    have hd : ContDiffAt ℝ ∞ v t := (hqs.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
    have he : deriv v t = (-2:ℝ) • spray L (q t) (v t) := hγ.2.2 C t ht
    rw [←he]
    exact (hd.differentiableAt (by simp)).hasDerivAt
  have hN : ∀ i l, HasDerivAt (fun r => N r i l) (sprayVerticalRate L (q t) (v t) i l) t := by
    intro i l
    have hS := (contDiffAt_pi.1 (actualCanonicalSpraySmooth F C (q t) (v t) hqt hvt)) i
    have hn := localSmoothPartialY (sprayComp L i) (q t) (v t) hS l
    exact verticalEntryDerivativeAlongGeodesic L q v t i l hq hv (hn.differentiableAt (by simp))
  have hj := (hjs.differentiableAt (by simp)).hasDerivAt
  have hjsd : ContDiffAt ℝ ∞ (deriv j) t := (hjs.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  have hjd := (hjsd.differentiableAt (by simp)).hasDerivAt
  have hder := hjd.add (matrixActCurveDerivative N j t _ _ hN hj)
  obtain ⟨U,hU,hCU⟩ := C.relativelyOpen
  have hUt : γ t∈U := by rw [hCU] at ht;exact ht.1
  have he : (fun r => deriv j r+matrixAct (N r) (j r))=ᶠ[nhds t] D := by
    filter_upwards [hγ.1.continuous.continuousAt.eventually (hU.mem_nhds hUt)] with r hr
    have hr' : γ r∈C.X '' C.U := by rw [hCU];exact ⟨hr,(hγ.2.1 r).1⟩
    obtain ⟨hqr,_,_,hvr⟩ := geodesicChartVelocity F C γ hγ r hr'
    exact (actualCoordinateCovariantEq F C q v j r hqr hvr).symm
  have hd := (hder.congr_of_eventuallyEq he.symm).deriv
  change coordinateCovariantAt L q v D t= -matrixAct (curvatureMatrix L (q t) (v t)) (j t) at hD
  unfold coordinateCovariantAt at hD
  rw [hd,←actualSprayVerticalMatrixAction F C (q t) (v t) (D t) hqt hvt,←he.eq_of_nhds,
    matrixActAddActual] at hD
  rw [actualCanonicalCurvatureDecomposition,matrixActSubActual,matrixActSubActual,
    matrixActSmulActual,matrixActMulActual] at hD
  have hb : matrixAct (sprayBaseMatrix L (q t) (v t)) (j t)=
      fderiv ℝ (fun p => spray L p (v t)) (q t) (j t) := by
    have hsp := actualCanonicalSpraySmooth F C (q t) (v t) hqt hvt
    have hmap : DifferentiableAt ℝ (fun r : Vec (Fin n) => (r,v t)) (q t) := by fun_prop
    have hs := (hsp.differentiableAt (by simp)).comp (q t) hmap
    funext i
    have hp := (ContinuousLinearMap.proj i).hasFDerivAt.comp (q t) hs.hasFDerivAt
    have hh := congrArg (fun A : Vec (Fin n) →L[ℝ] ℝ => A (j t)) hp.fderiv
    change fderiv ℝ (fun p => sprayComp L i p (v t)) (q t) (j t)= (fderiv ℝ (fun p => spray L p (v t)) (q t) (j t)) i at hh
    rw [←hh,derivativeCoordinateExpansion]
    unfold matrixAct sprayBaseMatrix dX
    apply Finset.sum_congr rfl
    intro l hl
    ring
  change deriv (deriv j) t=(-2:ℝ) • (fderiv ℝ (fun p => spray L p (v t)) (q t) (j t)+ fderiv ℝ (spray L (q t)) (v t) (deriv j t))
  rw [←hb]
  unfold L
  rw [←actualSprayVerticalMatrixAction F C (q t) (v t) (deriv j t) hqt hvt]
  funext i
  have hh := congrFun hD i
  dsimp only [N,L,Pi.add_apply] at hh ⊢
  simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul] at hh ⊢
  linarith

end
end HomogeneousRanders
