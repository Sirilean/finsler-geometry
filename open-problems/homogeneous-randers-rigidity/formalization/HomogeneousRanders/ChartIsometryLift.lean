import HomogeneousRanders.ActualIsometryVariation

/-!
# Exact local chart tangent lift of the actual isometry

The original chart coordinate image is relatively open in the sphere.
For small phase, the actual line-turn remains within this patch.
Differentiate the local equality X(A_s(q))=g_s(X(q)) to identify
its tangent lift, and use the actual isometry to preserve chart
energy. No invariance of a chosen arbitrary chart is assumed.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology

theorem chartInverseInDomain {ι : Type*} [Fintype ι] {n : ℕ}
    (C : SphereChart ι n) (z : Vec ι) (hz : z∈C.X '' C.U) :
    C.Y z∈C.U := by
  obtain ⟨q,hq,rfl⟩ := hz
  rwa [C.leftInverse q hq]

theorem chartLineLiftAtPhase {k n : ℕ}
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (C : SphereChart (QIndex k) n) (e : QVec k) (he : qHerm e e=Q4.one)
    (ξ : Q4) (hξ : Q4.Imaginary ξ) (hu : Q4.sqNorm ξ=1)
    (s : ℝ) (q v : Vec (Fin n)) (hq : q∈C.U)
    (hnear : ∀ᶠ u in nhds q, qLinePhaseAct e ξ s (C.X u)∈C.X '' C.U) :
    chartEnergy F C (chartLinePhaseAction C e ξ s q)
      (fderiv ℝ (chartLinePhaseAction C e ξ s) q v)=chartEnergy F C q v := by
  let B := lineTurnMatrix e (qUnitPhase ξ s)
  have hB := lineTurnMatrixIsSp e _ he (qUnitPhaseNorm ξ hξ hu s)
  let D := quaternionicSpDiffeomorphism B hB
  have hD := quaternionicSpDiffeomorphismIsometry F hF B hB
  let a := chartLinePhaseAction C e ξ s
  have hEq : ∀ z, qLinePhaseAct e ξ s z=D.f z := by
    intro z
    unfold D qLinePhaseAct
    rw [quaternionicSpDiffeomorphismAction]
    unfold spAct B
    rw [lineTurnMatrixAction]
  have h0 := hnear.self_of_nhds
  have ha : a q∈C.U := chartInverseInDomain C _ h0
  have hYa : qLinePhaseAct e ξ s (C.X q)∈C.Ydomain := C.imageInYdomain h0
  have hX := (C.smoothX.contDiffAt (C.openU.mem_nhds hq)).differentiableAt (by simp)
  have hY := (C.smoothY.contDiffAt (C.YdomainOpen.mem_nhds hYa)).differentiableAt (by simp)
  have hphase : DifferentiableAt ℝ (fun z => qLinePhaseAct e ξ s z) (C.X q) := by
    have he := funext hEq
    rw [he]
    exact D.smoothF.differentiable (by simp) _
  have hda : DifferentiableAt ℝ a q := hY.comp q (hphase.comp q hX)
  have hXa := (C.smoothX.contDiffAt (C.openU.mem_nhds ha)).differentiableAt (by simp)
  have hleft := hXa.hasFDerivAt.comp q hda.hasFDerivAt
  have hright := (D.smoothF.differentiable (by simp) (C.X q)).hasFDerivAt.comp q hX.hasFDerivAt
  have hevent : (fun u => C.X (a u)) =ᶠ[nhds q] (fun u => D.f (C.X u)) := by
    filter_upwards [hnear] with u huv
    change C.X (C.Y (qLinePhaseAct e ξ s (C.X u)))=D.f (C.X u)
    rw [C.rightInverse _ huv,hEq]
  have hder := hleft.unique (hright.congr_of_eventuallyEq hevent)
  have hderv := congrArg (fun A : Vec (Fin n) →L[ℝ] Vec (QIndex k) => A v) hder
  change fderiv ℝ C.X (a q) (fderiv ℝ a q v)=
    fderiv ℝ D.f (C.X q) (fderiv ℝ C.X q v) at hderv
  have hbase : C.X (a q)=D.f (C.X q) := hevent.self_of_nhds
  change energy F.F (C.X (a q)) (fderiv ℝ C.X (a q) (fderiv ℝ a q v))=
    energy F.F (C.X q) (fderiv ℝ C.X q v)
  rw [hbase,hderv]
  unfold energy
  rw [hD (C.X q) (fderiv ℝ C.X q v) (C.sphereImage q hq) (C.tangentImage q hq v)]

theorem chartLineLiftInvariantNearZero {k n : ℕ}
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (C : SphereChart (QIndex k) n) (e : QVec k) (he : qHerm e e=Q4.one)
    (ξ : Q4) (hξ : Q4.Imaginary ξ) (hu : Q4.sqNorm ξ=1)
    (q v : Vec (Fin n)) (hq : q∈C.U) :
    ∀ᶠ s in nhds (0:ℝ),
      chartEnergy F C (chartLinePhaseAction C e ξ s q)
        (fderiv ℝ (chartLinePhaseAction C e ξ s) q v)=chartEnergy F C q v := by
  have h := chartLinePhaseStaysInChart C e he ξ hξ hu q hq
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hε] with s hs
  have hnear : ∀ᶠ u in nhds q, qLinePhaseAct e ξ s (C.X u)∈C.X '' C.U := by
    filter_upwards [Metric.ball_mem_nhds q hε] with u hu'
    refine hball (a := (s,u)) ?_
    change dist (s,u) (0,q)<ε
    rw [Prod.dist_eq]
    exact max_lt hs hu'
  exact chartLineLiftAtPhase F hF C e he ξ hξ hu s q v hq hnear

end
end HomogeneousRanders
