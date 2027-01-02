import HomogeneousRanders.CanonicalEulerLagrange

/-!
# Infinitesimal energy identity of an actual local isometric variation

Differentiate the original chart energy invariance along the given
coordinate curve. The two derivatives are the actual base and
velocity partials, yielding the precise Noether relation needed
by the canonical Euler--Lagrange theorem.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology
open scoped BigOperators

theorem actualLocalEnergyInvariantDerivative {n : ℕ} (L : LocalL n)
    (a b : ℝ → Vec (Fin n)) (q v J W : Vec (Fin n))
    (ha0 : a 0=q) (hb0 : b 0=v)
    (ha : HasDerivAt a J 0) (hb : HasDerivAt b W 0)
    (hL : DifferentiableAt ℝ (Function.uncurry L) (q,v))
    (hInv : (fun s : ℝ => L (a s) (b s)) =ᶠ[nhds 0] (fun _ => L q v)) :
    (∑ i, dX L q v i*J i)+(∑ i, dY L q v i*W i)=0 := by
  have hd : HasFDerivAt (Function.uncurry L) (fderiv ℝ (Function.uncurry L) (q,v)) (a 0,b 0) := by
    rw [ha0,hb0]
    exact hL.hasFDerivAt
  have hab := ha.prodMk hb
  have hchain := hd.comp_hasDerivAt (0:ℝ) hab
  have hconst : HasDerivAt (fun s : ℝ => L (a s) (b s)) 0 0 :=
    (hasDerivAt_const (0:ℝ) (L q v)).congr_of_eventuallyEq hInv
  have he := hchain.unique hconst
  rw [splitProductDerivative (Function.uncurry L) q v J W hL,
    derivativeCoordinateExpansion,derivativeCoordinateExpansion] at he
  unfold dX dY
  convert he using 1
  apply congrArg₂ (·+·) <;> apply Finset.sum_congr rfl <;> intro i hi <;> exact mul_comm _ _

/-- The genuine Sp line-turn is smooth jointly in its phase and
ambient vector; its explicit orbit formula gives this directly. -/
theorem actualLinePhaseJointSmooth {k : ℕ} (e : QVec k) (ξ : Q4) :
    ContDiff ℝ ∞ (fun z : ℝ × Vec (QIndex k) => qLinePhaseAct e ξ z.1 z.2) := by
  have he : (fun z : ℝ × Vec (QIndex k) => qLinePhaseAct e ξ z.1 z.2)=
      (fun z => toReal (qPerp e (fromReal z.2))+
        Real.cos z.1 • toReal (qRight e (qHerm e (fromReal z.2)))+
        Real.sin z.1 • toReal (qRight e (Q4.mul ξ (qHerm e (fromReal z.2))))) :=
    funext (fun z => qLinePhaseOrbitFormula e ξ z.2 z.1)
  rw [he]
  apply contDiff_pi.2
  intro ij
  rcases ij with ⟨i,j⟩
  fin_cases j <;> simp [qPerp,qVecSub,qRight,qHerm,qSum,Q4.mul,Q4.conj,Q4.add,Q4.sub,Q4.neg,
    toReal,fromReal] <;> fun_prop

/-- Local chart action of the genuine Sp phase on a chart patch. -/
def chartLinePhaseAction {k n : ℕ} (C : SphereChart (QIndex k) n)
    (e : QVec k) (ξ : Q4) (s : ℝ) (q : Vec (Fin n)) : Vec (Fin n) :=
  C.Y (qLinePhaseAct e ξ s (C.X q))

theorem chartLinePhaseIdentity {k n : ℕ} (C : SphereChart (QIndex k) n)
    (e : QVec k) (ξ : Q4) (q : Vec (Fin n)) (hq : q∈C.U) :
    chartLinePhaseAction C e ξ 0 q=q := by
  unfold chartLinePhaseAction qLinePhaseAct
  rw [qUnitPhaseZero,qLineTurnIdentity,realQuaternionRoundTrip,C.leftInverse q hq]

theorem chartLinePhaseJointSmoothAt {k n : ℕ} (C : SphereChart (QIndex k) n)
    (e : QVec k) (ξ : Q4) (q : Vec (Fin n)) (hq : q∈C.U) :
    ContDiffAt ℝ ∞ (Function.uncurry (chartLinePhaseAction C e ξ)) (0,q) := by
  have hX := C.smoothX.contDiffAt (C.openU.mem_nhds hq)
  have hmap : ContDiffAt ℝ ∞ (fun z : ℝ × Vec (Fin n) => (z.1,C.X z.2)) (0,q) :=
    contDiffAt_fst.prodMk (hX.comp (0,q) contDiffAt_snd)
  have hphase := (actualLinePhaseJointSmooth e ξ).contDiffAt.comp (0,q) hmap
  have hy : C.X q∈C.Ydomain := C.imageInYdomain ⟨q,hq,rfl⟩
  have hY := C.smoothY.contDiffAt (C.YdomainOpen.mem_nhds hy)
  have hphase0 : qLinePhaseAct e ξ 0 (C.X q)=C.X q := by
    unfold qLinePhaseAct
    rw [qUnitPhaseZero,qLineTurnIdentity,realQuaternionRoundTrip]
  rw [←hphase0] at hY
  exact hY.comp (0,q) hphase

/-- The phase action stays in the original relatively open chart near
the base phase zero and chart coordinate q. This is not a new
assumption about the phase transformation. -/
theorem chartLinePhaseStaysInChart {k n : ℕ} (C : SphereChart (QIndex k) n)
    (e : QVec k) (he : qHerm e e=Q4.one) (ξ : Q4)
    (hξ : Q4.Imaginary ξ) (hu : Q4.sqNorm ξ=1)
    (q : Vec (Fin n)) (hq : q∈C.U) :
    ∀ᶠ z : ℝ × Vec (Fin n) in nhds (0,q),
      qLinePhaseAct e ξ z.1 (C.X z.2)∈C.X '' C.U := by
  obtain ⟨V,hV,himage⟩ := C.relativelyOpen
  have hX := (C.smoothX.contDiffAt (C.openU.mem_nhds hq)).continuousAt
  have hmap : ContinuousAt (fun z : ℝ × Vec (Fin n) => (z.1,C.X z.2)) (0,q) :=
    continuous_fst.continuousAt.prodMk (hX.comp continuous_snd.continuousAt)
  have hc := (actualLinePhaseJointSmooth e ξ).continuous.continuousAt.comp hmap
  have hXq : C.X q∈V := by
    have hq' : C.X q∈C.X '' C.U := ⟨q,hq,rfl⟩
    rw [himage] at hq'
    exact hq'.1
  have hphase0 : qLinePhaseAct e ξ 0 (C.X q)=C.X q := by
    unfold qLinePhaseAct
    rw [qUnitPhaseZero,qLineTurnIdentity,realQuaternionRoundTrip]
  have heV : ∀ᶠ z : ℝ × Vec (Fin n) in nhds (0,q),
      qLinePhaseAct e ξ z.1 (C.X z.2)∈V :=
    hc.eventually (hV.mem_nhds (by change qLinePhaseAct e ξ 0 (C.X q) ∈ V; rwa [hphase0]))
  have heU : ∀ᶠ z : ℝ × Vec (Fin n) in nhds (0,q), z.2∈C.U :=
    continuous_snd.continuousAt.eventually (C.openU.mem_nhds hq)
  filter_upwards [heV,heU] with z hzV hzU
  rw [himage]
  refine ⟨hzV,?_⟩
  have hnorm := lineTurnMatrixIsSp e (qUnitPhase ξ z.1) he (qUnitPhaseNorm ξ hξ hu z.1)
  have hEq : qLinePhaseAct e ξ z.1 (C.X z.2)=spAct (lineTurnMatrix e (qUnitPhase ξ z.1)) (C.X z.2) := by
    unfold qLinePhaseAct spAct
    rw [lineTurnMatrixAction]
  rw [hEq]
  exact spActPreservesSphere _ hnorm _ (C.sphereImage z.2 hzU)

end
end HomogeneousRanders
