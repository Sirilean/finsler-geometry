import HomogeneousRanders.ChartPhaseLocalDiffeomorphism

/-!
# Actual preservation of the EL equation by the Sp phase

Every derivative is of the true original chart energy or true chart
phase map. The small chart product neighborhood keeps the same
coordinate patch. The tangent-lift equality supplies the momentum
and base transformation identities, and the invertible derivative
of the phase supplies surjectivity.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology
open scoped BigOperators

theorem localMomentumJointSmooth {n : ℕ}
    (L : LocalL n) (q v : Vec (Fin n))
    (h : ContDiffAt ℝ ∞ (Function.uncurry L) (q,v)) :
    ContDiffAt ℝ ∞ (fun z : Vec (Fin n) × Vec (Fin n) => localMomentum L z.1 z.2) (q,v) := by
  let f := fun (z : Vec (Fin n) × Vec (Fin n)) (w : Vec (Fin n)) => L z.1 w
  let g := fun z : Vec (Fin n) × Vec (Fin n) => z.2
  have hm : ContDiffAt ℝ ∞ (fun z : (Vec (Fin n) × Vec (Fin n)) × Vec (Fin n) => (z.1.1,z.2))
      ((q,v),v) := by fun_prop
  have hf : ContDiffAt ℝ ∞ (Function.uncurry f) ((q,v),g (q,v)) := by have hh := h.comp ((q,v),v) hm; exact hh
  have hg : ContDiffAt ℝ ∞ g (q,v) := by fun_prop
  exact hf.fderiv hg (by simp)

theorem actualPhasePreservesELAt {k n : ℕ}
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (C : SphereChart (QIndex k) n) (e : QVec k) (he : qHerm e e=Q4.one)
    (ξ : Q4) (hξ : Q4.Imaginary ξ) (hu : Q4.sqNorm ξ=1)
    (q v : ℝ → Vec (Fin n)) (t : ℝ)
    (hqt : q t∈C.U) (hvt : v t≠0)
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v ((-2:ℝ) • spray (chartEnergy F C) (q t) (v t)) t) :
    ∀ᶠ s in nhds (0:ℝ),
    let a := chartLinePhaseAction C e ξ s
    let L := chartEnergy F C
    let qₛ := fun r => a (q r)
    let vₛ := fun r => fderiv ℝ a (q r) (v r)
    HasDerivAt (fun r => localMomentum L (qₛ r) (vₛ r))
      (localBaseDerivative L (qₛ t) (vₛ t)) t := by
  let L := chartEnergy F C
  obtain ⟨ε,hε,hprod⟩ := chartPhaseSafeProduct C e he ξ hξ hu (q t) hqt
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hε] with s hs
  let a := chartLinePhaseAction C e ξ s
  let qs := fun r => a (q r)
  let vs := fun r => fderiv ℝ a (q r) (v r)
  have hball : q t∈Metric.ball (q t) ε := Metric.mem_ball_self hε
  have hsafe := hprod s hs (q t) hball
  have hA : ContDiffAt ℝ ∞ a (q t) := chartPhaseSmoothAt C e ξ s (q t) hsafe.1 hsafe.2
  have hnear : ∀ᶠ z in nhds (q t), qLinePhaseAct e ξ s (C.X z)∈C.X '' C.U := by
    filter_upwards [Metric.ball_mem_nhds (q t) hε] with z hz
    exact (hprod s hs z hz).2
  have hsurj := chartPhaseDerivativeSurjective C e he ξ hξ hu s (q t) hqt hnear
  have hinj := chartPhaseDerivativeInjective C e he ξ hξ hu s (q t) hqt hnear
  have hqst : qs t∈C.U := chartInverseInDomain C _ hsafe.2
  have hvst : vs t≠0 := fun h => hvt (hinj (by simpa [vs] using h))
  have hLsource := actualChartEnergyJointSmooth F C (q t) (v t) hqt hvt
  have hLtarget := actualChartEnergyJointSmooth F C (qs t) (vs t) hqst hvst
  have hqs : DifferentiableAt ℝ qs t := (hA.differentiableAt (by simp)).comp t hq.differentiableAt
  have hvs : DifferentiableAt ℝ vs t :=
    ((hA.fderiv_right (m := ∞) (by simp) |>.differentiableAt (by simp)).comp t hq.differentiableAt).clm_apply hv.differentiableAt
  let P := fun r => localMomentum L (qs r) (vs r)
  have hP : DifferentiableAt ℝ P t := by
    have hh := (localMomentumJointSmooth L (qs t) (vs t) hLtarget).differentiableAt (by simp) |>.comp t
      (hqs.prodMk hvs)
    exact hh
  let Dp := deriv P t
  have hEL : ∀ w, HasDerivAt (fun r => localMomentum L (q r) (v r) w)
      (localBaseDerivative L (q t) (v t) w) t := by
    intro w
    have hentry := fun i => chartMomentumEntryDerivative L q v t i hq (by simpa [hv.deriv] using hv) hLsource
    have hforce := sprayForceIdentity L (q t) (v t) (actualChartMatrixDet F C (q t) (v t) hqt hvt)
    have hentry' : ∀ i, HasDerivAt (fun r => dY L (q r) (v r) i) (dX L (q t) (v t) i) t := by
      intro i
      have h := hentry i
      rw [hv.deriv] at h
      change HasDerivAt (fun r => dY L (q r) (v r) i)
        ((∑ j, mixedXY L (q t) (v t) i j*v t j)+
          matrixAct (gMatrix L (q t) (v t)) ((-2:ℝ) • spray L (q t) (v t)) i) t at h
      rw [hforce] at h
      unfold elForce at h
      convert h using 1; simp only [Pi.neg_apply]; ring
    have heq : (fun r => localMomentum L (q r) (v r) w)=
        (fun r => ∑ i, w i*dY L (q r) (v r) i) := by
      funext r
      exact derivativeCoordinateExpansion _ _
    rw [heq,show localBaseDerivative L (q t) (v t) w=∑ i,w i*dX L (q t) (v t) i from derivativeCoordinateExpansion _ _]
    exact HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => (hentry' i).const_mul (w i))
  have hnearQ : ∀ᶠ r in nhds t, q r∈Metric.ball (q t) ε :=
    hq.continuousAt.eventually (Metric.ball_mem_nhds (q t) hε)
  have hnearV : ∀ᶠ r in nhds t, v r≠0 :=
    hv.continuousAt.eventually (isOpen_compl_singleton.mem_nhds hvt)
  have hPull : ∀ w, (fun r => P r (fderiv ℝ a (q r) w)) =ᶠ[nhds t]
      (fun r => localMomentum L (q r) (v r) w) := by
    intro w
    filter_upwards [hnearQ,hnearV] with r hrQ hrV
    have hsafeR := hprod s hs (q r) hrQ
    have hnearR : ∀ᶠ z in nhds (q r), qLinePhaseAct e ξ s (C.X z)∈C.X '' C.U := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hrQ] with z hz
      exact (hprod s hs z hz).2
    have hqsr : qs r∈C.U := chartInverseInDomain C _ hsafeR.2
    have hinjr := chartPhaseDerivativeInjective C e he ξ hξ hu s (q r) hsafeR.1 hnearR
    have hvrs : vs r≠0 := fun h => hrV (hinjr (by simpa [vs] using h))
    have hinv : (fun z => L (a (q r)) (fderiv ℝ a (q r) z))=ᶠ[nhds (v r)] (L (q r)) :=
      Eventually.of_forall (fun z => chartLineLiftAtPhase F hF C e he ξ hξ hu s (q r) z hsafeR.1 hnearR)
    exact (localTangentLiftMomentum L a (q r) (v r) w
      ((chartEnergySmoothAtVelocity F C (q r) (v r) hsafeR.1 hrV).differentiableAt (by simp))
      ((chartEnergySmoothAtVelocity F C (qs r) (vs r) hqsr hvrs).differentiableAt (by simp))
      hinv).symm
  have hBase : ∀ w, localBaseDerivative L (q t) (v t) w=
      localBaseDerivative L (qs t) (vs t) (fderiv ℝ a (q t) w)+
        P t (((fderiv ℝ (fderiv ℝ a) (q t)) w) (v t)) := by
    intro w
    have hinv : (fun z => L (a z) (fderiv ℝ a z (v t))) =ᶠ[nhds (q t)] (fun z => L z (v t)) := by
      filter_upwards [Metric.ball_mem_nhds (q t) hε] with z hz
      have hzsafe := hprod s hs z hz
      have hznear : ∀ᶠ u in nhds z, qLinePhaseAct e ξ s (C.X u)∈C.X '' C.U := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz] with u hu'
        exact (hprod s hs u hu').2
      exact chartLineLiftAtPhase F hF C e he ξ hξ hu s z (v t) hzsafe.1 hznear
    have hmap : ContDiffAt ℝ ∞ (fun x : Vec (Fin n) => (x,v t)) (q t) := by fun_prop
    have hsrc := (hLsource.comp (q t) hmap).differentiableAt (by simp)
    exact localTangentLiftBase L a (q t) (v t) w hA hsrc (hLtarget.differentiableAt (by simp)) hinv
  have hDp := localELTransformCancellation L a q v t hA hq P Dp hP.hasDerivAt rfl hEL hPull hBase hsurj
  have hpd := hP.hasDerivAt
  rw [show deriv P t = _ from hDp] at hpd
  exact hpd

end
end HomogeneousRanders
