import HomogeneousRanders.ActualSpherePullbackHomogeneous
import HomogeneousRanders.ActualRoundCWAlgebra
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Forward piecewise-smooth path distance is preserved by a
genuine metric isometry between spheres. Ordinary derivative
zero at nondifferentiable points is handled using the actual
local inverse, and the two interval endpoints are null sets.
This yields the centralizer-transitive => CW implication
without any reversibility assumption. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Set Filter Topology MeasureTheory
variable {ι : Type*} [Fintype ι]

def actualPushPiecewiseCurve (D : SphereDiffeomorphism ι)
    {x y : Vec ι} (p : PiecewiseCurve x y) : PiecewiseCurve (D.f x) (D.f y) where
  γ := D.f ∘ p.γ
  start := by change D.f (p.γ 0)=D.f x;rw [p.start]
  finish := by change D.f (p.γ 1)=D.f y;rw [p.finish]
  staysOnSphere := fun t ht=>D.intoSphere _ (p.staysOnSphere t ht)
  continuous := D.smoothF.continuous.comp_continuousOn p.continuous
  partitionCount := p.partitionCount
  partition := p.partition
  partitionStart := p.partitionStart
  partitionEnd := p.partitionEnd
  partitionStrict := p.partitionStrict
  differentiablePieces := fun i=>(D.smoothF.of_le (by simp : (1:WithTop ℕ∞)≤∞)).comp_contDiffOn (p.differentiablePieces i)

theorem actualPiecewiseCurveInteriorTangent {x y : Vec ι} (p : PiecewiseCurve x y)
    (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) :
    Tangent (p.γ t) (deriv p.γ t) := by
  by_cases h : DifferentiableAt ℝ p.γ t
  · have hd := dotCurveDerivativeActual p.γ p.γ t _ _ h.hasDerivAt h.hasDerivAt
    have he : (fun r=>dot (p.γ r) (p.γ r))=ᶠ[nhds t](fun _=>(1:ℝ)) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
      exact p.staysOnSphere r ⟨hr.1.le,hr.2.le⟩
    have hzero := (hd.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const t (1:ℝ))
    rw [dotComm (deriv p.γ t) (p.γ t)] at hzero
    change dot (p.γ t) (deriv p.γ t)=0
    linarith
  · rw [deriv_zero_of_not_differentiableAt h]
    simp [Tangent,dot]

theorem actualPushPiecewiseDerivative (D : SphereDiffeomorphism ι)
    {x y : Vec ι} (p : PiecewiseCurve x y) (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) :
    deriv (D.f ∘ p.γ) t=fderiv ℝ D.f (p.γ t) (deriv p.γ t) := by
  by_cases h : DifferentiableAt ℝ p.γ t
  · exact ((D.smoothF.differentiable (by simp) (p.γ t)).hasFDerivAt.comp_hasDerivAt t h.hasDerivAt).deriv
  · have hn : ¬DifferentiableAt ℝ (D.f ∘ p.γ) t := by
      intro hd
      have h' := (D.smoothInv.differentiable (by simp) ((D.f ∘ p.γ) t)).comp t hd
      have he : (D.inv ∘ (D.f ∘ p.γ))=ᶠ[nhds t]p.γ := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
        exact D.leftInverse _ (p.staysOnSphere r ⟨hr.1.le,hr.2.le⟩)
      exact h (h'.congr_of_eventuallyEq he.symm)
    rw [deriv_zero_of_not_differentiableAt h,deriv_zero_of_not_differentiableAt hn,map_zero]

theorem actualMetricBetweenCurveLength (G F : SphereMetric ι)
    (D : SphereDiffeomorphism ι) (hD : ActualMetricIsometryBetween G F D)
    {x y : Vec ι} (p : PiecewiseCurve x y) :
    curveLength F (actualPushPiecewiseCurve D p)=curveLength G p := by
  unfold curveLength
  apply intervalIntegral.integral_congr_ae'
  · have hne : ∀ᵐ t : ℝ, t≠1 := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with t ht hI
    have hit : t∈Ioo (0:ℝ) 1 := ⟨hI.1,lt_of_le_of_ne hI.2 ht⟩
    change F.F ((D.f ∘ p.γ) t) (deriv (D.f ∘ p.γ) t)=G.F (p.γ t) (deriv p.γ t)
    rw [actualPushPiecewiseDerivative D p t hit]
    exact hD _ _ (p.staysOnSphere t ⟨hit.1.le,hit.2.le⟩)
      (actualPiecewiseCurveInteriorTangent p t hit)
  · exact Eventually.of_forall (fun t ht=>(by linarith [ht.1,ht.2] : False).elim)

theorem actualMetricBetweenForwardDistance (G F : SphereMetric ι)
    (D : SphereDiffeomorphism ι) (hD : ActualMetricIsometryBetween G F D)
    (x y : Vec ι) (hx : OnSphere x) (hy : OnSphere y) :
    forwardDistance F (D.f x) (D.f y)=forwardDistance G x y := by
  unfold forwardDistance
  congr 1
  ext s
  constructor
  · rintro ⟨p,rfl⟩
    have hI := actualMetricBetweenInverse G F D hD
    let I := actualSphereDiffeomorphismInverse D
    let r := actualPushPiecewiseCurve I p
    let q : PiecewiseCurve x y :=
      { γ:=r.γ
        start:=by change D.inv (p.γ 0)=x;rw [p.start,D.leftInverse x hx]
        finish:=by change D.inv (p.γ 1)=y;rw [p.finish,D.leftInverse y hy]
        staysOnSphere:=r.staysOnSphere
        continuous:=r.continuous
        partitionCount:=r.partitionCount
        partition:=r.partition
        partitionStart:=r.partitionStart
        partitionEnd:=r.partitionEnd
        partitionStrict:=r.partitionStrict
        differentiablePieces:=r.differentiablePieces }
    refine ⟨q,?_⟩
    have hh := actualMetricBetweenCurveLength F G I hI p
    change curveLength F p=curveLength G r
    exact hh.symm
  · rintro ⟨p,rfl⟩
    exact ⟨actualPushPiecewiseCurve D p,(actualMetricBetweenCurveLength G F D hD p).symm⟩

theorem actualCentralizerTransitiveCW {n : ℕ} (F : SphereMetric (Fin (n+1)))
    (Γ : Set (CWMatrix n)) (hΓ : MatrixSubgroup Γ)
    (hC : CentralizerTransitive F Γ) :
    ∀ A∈Γ, MatrixCW F A := by
  intro A hA
  let x := cwBase n
  have hx : OnSphere x := cwBaseUnit n
  refine ⟨forwardDistance F x (ambientAct A x),?_⟩
  intro y hy
  obtain ⟨U,hU,hcomm,hxy,hIso⟩ := hC x y hx hy
  let R := navigationWindLinear U
  let D := navigationLinearDiffeomorphism R (actualOrthogonalMatrixDot U hU)
  have hD : ActualMetricIsometryBetween F F D := by
    intro z v hz hv
    change F.F (ambientAct U z) (fderiv ℝ R.toContinuousLinearMap z v)=F.F z v
    rw [ContinuousLinearMap.fderiv]
    exact hIso z v hz hv
  have hAx : OnSphere (ambientAct A x) := by
    change dot (ambientAct A x) (ambientAct A x)=1
    rw [actualOrthogonalMatrixDot A (hΓ.2.1 A hA),show dot x x=1 from hx]
  have hd := actualMetricBetweenForwardDistance F F D hD x (ambientAct A x) hx hAx
  change forwardDistance F (ambientAct U x) (ambientAct U (ambientAct A x))=_ at hd
  change forwardDistance F y (ambientAct A y)=_
  rw [←hxy]
  have mul (B C : CWMatrix n) : ambientAct (B*C) x = ambientAct B (ambientAct C x) := matrixActMulActual B C x
  rw [←mul U A,hcomm A hA,mul A U] at hd
  exact hd

end
end HomogeneousRanders
