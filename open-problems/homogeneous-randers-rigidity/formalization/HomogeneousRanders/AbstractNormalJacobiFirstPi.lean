import HomogeneousRanders.AbstractNormalJacobiGram
import HomogeneousRanders.QuaternionicPhaseSolution

/-! The actual global normal Jacobi Gram scalar at unit flag
curvature is sin²(t) times the initial derivative Gram. Thus
the first positive zero is exactly pi in the genuine general
manifold atlas, with no assumed scalar solution field. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff BigOperators
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (γ : ℝ→AbstractManifoldUnitState A) (J : ℝ→AbstractManifoldTangent A)

def abstractNormalJacobiZeroAt (t : ℝ) : Prop :=
  ∀ i,abstractUnitStateBase A (γ t)∈(A.chart i).source →
    abstractTangentCoordinateVelocity A i (J t)=0

theorem abstractNormalJacobiGramZeroIff
    (hJ : AbstractAtlasNormalJacobi A γ J) (t : ℝ) :
    abstractAtlasGram A (γ t) (J t) (J t)=0 ↔ abstractNormalJacobiZeroAt A γ J t := by
  constructor
  · intro h i hi
    rw [abstractAtlasGramInChart A i (γ t) (J t) (J t) (hJ.1 t) (hJ.1 t) hi] at h
    by_contra hn
    have hpos := A.strongConvex i (abstractStatePosition A i (γ t))
      (abstractStateVelocity A i (γ t)) (abstractTangentCoordinateVelocity A i (J t))
      (abstractUnitStateSlit A i (γ t) hi).1 (abstractUnitStateSlit A i (γ t) hi).2 hn
    exact (ne_of_gt hpos) h
  · intro h
    obtain ⟨i,hi⟩ := A.cover (abstractUnitStateBase A (γ t))
    rw [abstractAtlasGramInChart A i (γ t) (J t) (J t) (hJ.1 t) (hJ.1 t) hi]
    unfold abstractAtlasChartGram
    rw [h i hi]
    simp [bilinear]

def abstractNormalJacobiInitialDerivativeGram (i : I) : ℝ :=
  bilinear (gMatrix (abstractAtlasEnergy A i) (abstractStatePosition A i (γ 0))
      (abstractStateVelocity A i (γ 0)))
    (deriv (fun r=>abstractTangentCoordinateVelocity A i (J r)) 0)
    (deriv (fun r=>abstractTangentCoordinateVelocity A i (J r)) 0)

theorem abstractConstantJacobiNormInitial
    (hγ : AbstractAtlasGlobalUnitGeodesic A γ) (hJ : AbstractAtlasNormalJacobi A γ J)
    (hK : AbstractAtlasConstantFlag A 1) (h0 : abstractNormalJacobiZeroAt A γ J 0)
    (i : I) (hi : abstractUnitStateBase A (γ 0)∈(A.chart i).source) :
    let N := fun r=>abstractAtlasGram A (γ r) (J r) (J r)
    N 0=0 ∧ deriv N 0=0 ∧
      deriv (deriv N) 0=2*abstractNormalJacobiInitialDerivativeGram A γ J i := by
  let N := fun r=>abstractAtlasGram A (γ r) (J r) (J r)
  let q := fun r=>abstractStatePosition A i (γ r)
  let v := fun r=>abstractStateVelocity A i (γ r)
  let j := fun r=>abstractTangentCoordinateVelocity A i (J r)
  let L := abstractAtlasEnergy A i
  let G := fun r=>gMatrix L (q r) (v r)
  let C := fun r=>sprayVerticalMatrix L (q r) (v r)
  let D := covariantFieldValue C j
  let P := fun r=>bilinear (G r) (j r) (j r)
  let B := fun r=>bilinear (G r) (D r) (j r)
  let E := fun r=>bilinear (G r) (D r) (D r)
  have hj0 : j 0=0 := h0 i hi
  have hD0 : D 0=deriv j 0 := by
    unfold D covariantFieldValue
    rw [hj0];simp;funext k;simp [matrixAct]
  have hnear : ∀ᶠ r in nhds (0:ℝ),abstractUnitStateBase A (γ r)∈(A.chart i).source :=
    ((abstractUnitStateBaseContinuous A).continuousAt.comp (hγ 0).1).eventually
      ((A.chart i).open_source.mem_nhds hi)
  have hNP : N=ᶠ[nhds 0] P := by
    filter_upwards [hnear] with r hr
    exact abstractAtlasGramInChart A i (γ r) (J r) (J r) (hJ.1 r) (hJ.1 r) hr
  have h1 : deriv N=ᶠ[nhds 0](fun r=>2*B r) := by
    filter_upwards [hnear,hNP.eventuallyEq_nhds] with r hr he
    exact he.deriv_eq.trans (abstractAtlasConstantJacobiMetricRates A γ J hγ hJ hK i r hr).1.deriv
  have h2 : deriv (deriv N)=ᶠ[nhds 0](fun r=>2*(E r-P r)) := by
    filter_upwards [hnear,h1.eventuallyEq_nhds] with r hr he
    exact he.deriv_eq.trans (((abstractAtlasConstantJacobiMetricRates A γ J hγ hJ hK i r hr).2.1).const_mul 2).deriv
  refine ⟨(abstractNormalJacobiGramZeroIff A γ J hJ 0).mpr h0,?_,?_⟩
  · rw [h1.eq_of_nhds]
    unfold B
    rw [hj0]
    simp [bilinear]
  · rw [h2.eq_of_nhds]
    unfold E P abstractNormalJacobiInitialDerivativeGram
    rw [hj0,hD0]
    simp [bilinear,G,L,q,v,j]

theorem abstractConstantNormalJacobiSinSquare
    (hγ : AbstractAtlasGlobalUnitGeodesic A γ) (hJ : AbstractAtlasNormalJacobi A γ J)
    (hK : AbstractAtlasConstantFlag A 1) (h0 : abstractNormalJacobiZeroAt A γ J 0)
    (i : I) (hi : abstractUnitStateBase A (γ 0)∈(A.chart i).source) :
    ∀ t,abstractAtlasGram A (γ t) (J t) (J t)=
      (Real.sin t)^2*abstractNormalJacobiInitialDerivativeGram A γ J i := by
  let N := fun r=>abstractAtlasGram A (γ r) (J r) (J r)
  let B := abstractNormalJacobiInitialDerivativeGram A γ J i
  obtain ⟨hN0,hN1,hN2⟩ := abstractConstantJacobiNormInitial A γ J hγ hJ hK h0 i hi
  change N 0 = 0 at hN0
  change deriv N 0 = 0 at hN1
  change deriv (deriv N) 0 = 2 * B at hN2
  have hrates := abstractAtlasConstantJacobiNormRates A γ J hγ hJ hK
  let E := fun r=>deriv (deriv N) r+4*N r
  have hEd : ∀ r,HasDerivAt E 0 r := by
    intro r
    obtain ⟨ha,hb,hc⟩ := hrates r
    have h := hc.add (ha.const_mul 4)
    convert h using 1; ring
  have hE0 : E 0=2*B := by unfold E B;rw [hN2,hN0];ring
  have hE : ∀ r,deriv (deriv N) r+4*N r=2*B :=
    fun r=>(zeroDerivativeGlobal E hEd r 0).trans hE0
  let X := fun r=>N r-B/2
  let P := fun r=>deriv N r/2
  have hX : ∀ r,HasDerivAt X (2*P r) r := by
    intro r
    have h := (hrates r).1.sub_const (B/2)
    convert h using 1; unfold P; ring
  have hP : ∀ r,HasDerivAt P (-2*X r) r := by
    intro r
    have h := (hrates r).2.1.div_const 2
    convert h using 1
    unfold X
    linarith [hE r]
  intro t
  have h := scalarRotationSolution X P 2 hX hP t
  change N t-B/2=(N 0-B/2)*Real.cos (2*t)+(deriv N 0/2)*Real.sin (2*t) at h
  rw [hN0,hN1,Real.cos_two_mul] at h
  have hs := Real.sin_sq_add_cos_sq t
  change N t=(Real.sin t)^2*B
  nlinarith [congrArg (fun z=>B*z) hs]

theorem abstractConstantNormalJacobiFirstPi
    (hγ : AbstractAtlasGlobalUnitGeodesic A γ) (hJ : AbstractAtlasNormalJacobi A γ J)
    (hK : AbstractAtlasConstantFlag A 1) (h0 : abstractNormalJacobiZeroAt A γ J 0)
    (i : I) (hi : abstractUnitStateBase A (γ 0)∈(A.chart i).source)
    (hder : deriv (fun r=>abstractTangentCoordinateVelocity A i (J r)) 0≠0) :
    abstractNormalJacobiZeroAt A γ J Real.pi ∧
      ∀ t,0<t→t<Real.pi→¬abstractNormalJacobiZeroAt A γ J t := by
  have hS := abstractConstantNormalJacobiSinSquare A γ J hγ hJ hK h0 i hi
  have hB : 0<abstractNormalJacobiInitialDerivativeGram A γ J i :=
    A.strongConvex i _ _ _ (abstractUnitStateSlit A i (γ 0) hi).1
      (abstractUnitStateSlit A i (γ 0) hi).2 hder
  constructor
  · apply (abstractNormalJacobiGramZeroIff A γ J hJ Real.pi).mp
    rw [hS,Real.sin_pi]
    ring
  · intro t ht htπ hzero
    have he := (abstractNormalJacobiGramZeroIff A γ J hJ t).mpr hzero
    rw [hS] at he
    have hp := Real.sin_pos_of_pos_of_lt_pi ht htπ
    exact (ne_of_gt (mul_pos (sq_pos_of_pos hp) hB)) he

end
end HomogeneousRanders
