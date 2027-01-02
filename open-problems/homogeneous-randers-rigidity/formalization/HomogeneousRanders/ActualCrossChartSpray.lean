import HomogeneousRanders.ActualChartTransition

/-! A genuine canonical spray solution is preserved by actual
overlapping sphere charts; no separate invariance postulate. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology
open scoped BigOperators

theorem actualCrossChartPreservesSpray {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C D : SphereChart ι n)
    (q v : ℝ → Vec (Fin n)) (t : ℝ)
    (hqt : q t∈C.U) (hvt : v t≠0) (ht : C.X (q t)∈D.X '' D.U)
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v ((-2:ℝ) • spray (chartEnergy F C) (q t) (v t)) t) :
    let a := sphereChartTransition C D
    let Q := fun r => a (q r)
    let V := fun r => fderiv ℝ a (q r) (v r)
    HasDerivAt Q (V t) t ∧
    HasDerivAt V ((-2:ℝ) • spray (chartEnergy F D) (Q t) (V t)) t := by
  let a := sphereChartTransition C D
  let Q := fun r => a (q r)
  let V := fun r => fderiv ℝ a (q r) (v r)
  let L := chartEnergy F C
  let M := chartEnergy F D
  have hA := actualChartTransitionSmooth C D (q t) hqt ht
  have hQt : Q t∈D.U := chartInverseInDomain D _ ht
  have hVt : V t≠0 := fun h =>
    hvt (actualChartTransitionDerivativeInjective C D (q t) hqt ht (by simpa [V] using h))
  have hL := actualChartEnergyJointSmooth F C (q t) (v t) hqt hvt
  have hM := actualChartEnergyJointSmooth F D (Q t) (V t) hQt hVt
  have hQ : HasDerivAt Q (V t) t :=
    (hA.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hq
  have hV : DifferentiableAt ℝ V t :=
    ((hA.fderiv_right (m := ∞) (by simp) |>.differentiableAt (by simp)).comp t hq.differentiableAt).clm_apply hv.differentiableAt
  let P := fun r => localMomentum M (Q r) (V r)
  have hP : DifferentiableAt ℝ P t :=
    (localMomentumJointSmooth M (Q t) (V t) hM).differentiableAt (by simp) |>.comp (f := fun r => (Q r,V r)) (g := fun z => localMomentum M z.1 z.2) t
      (hQ.differentiableAt.prodMk hV)
  have hEL : ∀ w, HasDerivAt (fun r => localMomentum L (q r) (v r) w)
      (localBaseDerivative L (q t) (v t) w) t := by
    intro w
    have heq : (fun r => localMomentum L (q r) (v r) w)=
        (fun r => ∑ i, w i*dY L (q r) (v r) i) := by
      funext r
      exact derivativeCoordinateExpansion _ _
    rw [heq,show localBaseDerivative L (q t) (v t) w=∑ i,w i*dX L (q t) (v t) i from
      derivativeCoordinateExpansion _ _]
    exact HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ =>
      (actualChartEulerLagrangePair F C q v t hqt hvt hq hv i).const_mul (w i))
  have hoverlap : ∀ᶠ r in nhds t, q r∈C.U ∧ C.X (q r)∈D.X '' D.U :=
    hq.continuousAt.tendsto.eventually (chartTransitionNearOverlap C D (q t) hqt ht)
  have hPull : ∀ w, (fun r => P r (fderiv ℝ a (q r) w))=ᶠ[nhds t]
      (fun r => localMomentum L (q r) (v r) w) := by
    intro w
    filter_upwards [hoverlap,hv.continuousAt.eventually_ne hvt] with r hr hrV
    have hQr : Q r∈D.U := chartInverseInDomain D _ hr.2
    have hVr : V r≠0 := fun h =>
      hrV (actualChartTransitionDerivativeInjective C D (q r) hr.1 hr.2 (by simpa [V] using h))
    exact (crossChartTangentLiftMomentum L M a (q r) (v r) w
      ((chartEnergySmoothAtVelocity F C (q r) (v r) hr.1 hrV).differentiableAt (by simp))
      ((chartEnergySmoothAtVelocity F D (Q r) (V r) hQr hVr).differentiableAt (by simp))
      (Eventually.of_forall (fun z => actualChartTransitionEnergy F C D (q r) z hr.1 hr.2))).symm
  have hBase : ∀ w, localBaseDerivative L (q t) (v t) w=
      localBaseDerivative M (Q t) (V t) (fderiv ℝ a (q t) w)+
      P t (((fderiv ℝ (fderiv ℝ a) (q t)) w) (v t)) := by
    intro w
    have hinv : (fun z => M (a z) (fderiv ℝ a z (v t)))=ᶠ[nhds (q t)]
        (fun z => L z (v t)) := by
      filter_upwards [chartTransitionNearOverlap C D (q t) hqt ht] with z hz
      exact actualChartTransitionEnergy F C D z (v t) hz.1 hz.2
    have hmap : ContDiffAt ℝ ∞ (fun x : Vec (Fin n) => (x,v t)) (q t) := by fun_prop
    exact crossChartTangentLiftBase L M a (q t) (v t) w hA
      ((hL.comp (g := Function.uncurry L) (q t) hmap).differentiableAt (by simp))
      (hM.differentiableAt (by simp)) hinv
  have hDp := crossChartELTransformCancellation L M a q v t hA hq P (deriv P t)
    hP.hasDerivAt rfl hEL hPull hBase (actualChartTransitionDerivativeSurjective C D (q t) hqt ht)
  have hpd := hP.hasDerivAt
  rw [hDp] at hpd
  have hspray := actualELImpliesCanonicalSpray F D Q V t hQt hVt hQ hV.hasDerivAt hpd
  exact ⟨hQ,by simpa [hspray] using hV.hasDerivAt⟩

end
end HomogeneousRanders
