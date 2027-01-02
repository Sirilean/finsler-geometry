import HomogeneousRanders.LocalELTransformation

/-!
# Local invertible phase action in actual coordinates

The phase orbit remains in the true chart on a product neighborhood.
At every such point the tangent derivative is injective: its
pushforward through the chart agrees with the invertible ambient
Sp matrix. Finite dimensionality then gives the surjectivity required
by the actual EL transformation proof.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

theorem chartPhaseSmoothAt {k n : ℕ} (C : SphereChart (QIndex k) n)
    (e : QVec k) (ξ : Q4) (s : ℝ) (q : Vec (Fin n))
    (hq : q∈C.U) (hphase : qLinePhaseAct e ξ s (C.X q)∈C.X '' C.U) :
    ContDiffAt ℝ ∞ (chartLinePhaseAction C e ξ s) q := by
  have hX := C.smoothX.contDiffAt (C.openU.mem_nhds hq)
  have hm : ContDiffAt ℝ ∞ (fun y : Vec (Fin n) => (s,C.X y)) q :=
    contDiffAt_const.prodMk hX
  have hphase' := (actualLinePhaseJointSmooth e ξ).contDiffAt.comp q hm
  have hY := C.smoothY.contDiffAt (C.YdomainOpen.mem_nhds (C.imageInYdomain hphase))
  exact hY.comp q hphase'

theorem chartPhaseDerivativeInjective {k n : ℕ} (C : SphereChart (QIndex k) n)
    (e : QVec k) (he : qHerm e e=Q4.one) (ξ : Q4)
    (hξ : Q4.Imaginary ξ) (hu : Q4.sqNorm ξ=1)
    (s : ℝ) (q : Vec (Fin n)) (hq : q∈C.U)
    (hnear : ∀ᶠ z in nhds q, qLinePhaseAct e ξ s (C.X z)∈C.X '' C.U) :
    Function.Injective (fderiv ℝ (chartLinePhaseAction C e ξ s) q) := by
  let B := lineTurnMatrix e (qUnitPhase ξ s)
  have hB := lineTurnMatrixIsSp e _ he (qUnitPhaseNorm ξ hξ hu s)
  let A := (spLinear B).toContinuousLinearMap
  let a := chartLinePhaseAction C e ξ s
  have hEq : ∀ z, qLinePhaseAct e ξ s z=A z := by
    intro z
    change qLinePhaseAct e ξ s z=spAct B z
    unfold qLinePhaseAct spAct B
    rw [lineTurnMatrixAction]
  have ha : a q∈C.U := chartInverseInDomain C _ hnear.self_of_nhds
  have hda := (chartPhaseSmoothAt C e ξ s q hq hnear.self_of_nhds).differentiableAt (by simp)
  have hX := (C.smoothX.contDiffAt (C.openU.mem_nhds hq)).differentiableAt (by simp)
  have hXa := (C.smoothX.contDiffAt (C.openU.mem_nhds ha)).differentiableAt (by simp)
  have hleft := hXa.hasFDerivAt.comp q hda.hasFDerivAt
  have hright := A.hasFDerivAt.comp q hX.hasFDerivAt
  have hevent : (fun z => C.X (a z)) =ᶠ[nhds q] (fun z => A (C.X z)) := by
    filter_upwards [hnear] with z hz
    change C.X (C.Y (qLinePhaseAct e ξ s (C.X z)))=A (C.X z)
    rw [C.rightInverse _ hz,hEq]
  have hder := hleft.unique (hright.congr_of_eventuallyEq hevent)
  intro u w huw
  have hu' := congrArg (fun D : Vec (Fin n) →L[ℝ] Vec (QIndex k) => D u) hder
  have hw' := congrArg (fun D : Vec (Fin n) →L[ℝ] Vec (QIndex k) => D w) hder
  change fderiv ℝ C.X (a q) (fderiv ℝ a q u)=A (fderiv ℝ C.X q u) at hu'
  change fderiv ℝ C.X (a q) (fderiv ℝ a q w)=A (fderiv ℝ C.X q w) at hw'
  have hp : A (fderiv ℝ C.X q u)=A (fderiv ℝ C.X q w) := by
    rw [←hu',←hw',huw]
  have hA : Function.Injective A := spActInjective B hB
  exact chartTangentInjective C q hq (hA hp)

theorem chartPhaseDerivativeSurjective {k n : ℕ} (C : SphereChart (QIndex k) n)
    (e : QVec k) (he : qHerm e e=Q4.one) (ξ : Q4)
    (hξ : Q4.Imaginary ξ) (hu : Q4.sqNorm ξ=1)
    (s : ℝ) (q : Vec (Fin n)) (hq : q∈C.U)
    (hnear : ∀ᶠ z in nhds q, qLinePhaseAct e ξ s (C.X z)∈C.X '' C.U) :
    Function.Surjective (fderiv ℝ (chartLinePhaseAction C e ξ s) q) :=
  (LinearMap.injective_iff_surjective (f:= (fderiv ℝ (chartLinePhaseAction C e ξ s) q).toLinearMap)).mp
    (chartPhaseDerivativeInjective C e he ξ hξ hu s q hq hnear)

/-- A genuine product neighborhood on which the phase map remains
in the original chart and all coordinate points stay in C.U. -/
theorem chartPhaseSafeProduct {k n : ℕ} (C : SphereChart (QIndex k) n)
    (e : QVec k) (he : qHerm e e=Q4.one) (ξ : Q4)
    (hξ : Q4.Imaginary ξ) (hu : Q4.sqNorm ξ=1)
    (q : Vec (Fin n)) (hq : q∈C.U) :
    ∃ ε : ℝ, 0<ε ∧ ∀ s∈Metric.ball (0:ℝ) ε,
      ∀ z∈Metric.ball q ε,
        z∈C.U ∧ qLinePhaseAct e ξ s (C.X z)∈C.X '' C.U := by
  have h := chartLinePhaseStaysInChart C e he ξ hξ hu q hq
  have hqnear : ∀ᶠ z : ℝ × Vec (Fin n) in nhds (0,q), z.2∈C.U :=
    continuous_snd.continuousAt.eventually (C.openU.mem_nhds hq)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hqnear.and h)
  refine ⟨ε,hε,?_⟩
  intro s hs z hz
  refine hball (a := (s,z)) ?_
  change dist (s,z) (0,q)<ε
  rw [Prod.dist_eq]
  exact max_lt hs hz

end
end HomogeneousRanders
