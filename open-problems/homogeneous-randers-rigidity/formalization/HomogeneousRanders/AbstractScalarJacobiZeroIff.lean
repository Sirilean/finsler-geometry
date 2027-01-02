import HomogeneousRanders.AbstractScalarNormalJacobiGram

/-! General-manifold variable scalar equation: the exact Gram of a
normal Jacobi field initially zero is g² times the genuine initial
normal derivative Gram. At every later scalar zero its terminal
normal derivative is nonzero if the initial derivative was nonzero. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff BigOperators
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (γ : ℝ→AbstractManifoldUnitState A) (J : ℝ→AbstractManifoldTangent A)

theorem abstractScalarJacobiZeroGramExpansion
    (hγ : AbstractAtlasGlobalUnitGeodesic A γ) (hJ : AbstractAtlasNormalJacobi A γ J)
    (κ f fp g gp : ℝ→ℝ) (hK : AbstractAtlasScalarAlong A γ κ)
    (hf0 : f 0=1) (hfp0 : fp 0=0) (hg0 : g 0=0) (hgp0 : gp 0=1)
    (hf : ∀ t,HasDerivAt f (fp t) t) (hfp : ∀ t,HasDerivAt fp (-κ t*f t) t)
    (hg : ∀ t,HasDerivAt g (gp t) t) (hgp : ∀ t,HasDerivAt gp (-κ t*g t) t)
    (hW : ∀ t,f t*gp t-fp t*g t=1) (hzero : abstractNormalJacobiZeroAt A γ J 0)
    (i : I) (hi : abstractUnitStateBase A (γ 0)∈(A.chart i).source) :
    let C₀ := abstractNormalJacobiInitialDerivativeGram A γ J i
    ∀ t, abstractScalarJacobiGram A γ J t=g t^2*C₀ ∧
      abstractScalarJacobiMixed A γ J t=g t*gp t*C₀ ∧
      abstractScalarJacobiDerivativeGram A γ J κ t=gp t^2*C₀ := by
  let P := abstractScalarJacobiGram A γ J
  let B := abstractScalarJacobiMixed A γ J
  let C := abstractScalarJacobiDerivativeGram A γ J κ
  let C₀ := abstractNormalJacobiInitialDerivativeGram A γ J i
  have hP0 : P 0=0 := (abstractNormalJacobiGramZeroIff A γ J hJ 0).mpr hzero
  obtain ⟨hB0,hC0⟩ := abstractScalarJacobiDerivativeGramAtZeroOfField A γ J hγ hJ κ hK 0 hzero i hi
  have h := abstractScalarJacobiGlobalRates A γ J hγ hJ κ hK
  have hN : ∀ t, P t=g t^2*C₀ := by
    intro t
    have he := scalarJacobiGlobalGramFormula κ P B B C f fp g gp
      (fun t=>(h t).1) (fun t=>(h t).2.1) (fun t=>(h t).2.1) (fun t=>(h t).2.2)
      hf0 hfp0 hg0 hgp0 hf hfp hg hgp hW t
    rw [hP0,show B 0=0 from hB0,show C 0=C₀ from hC0] at he
    simpa using he
  have hM : ∀ t,B t=g t*gp t*C₀ := by
    intro t
    have he : P=(fun r=>g r^2*C₀) := funext hN
    have hD := ((hg t).pow 2).mul_const C₀
    have hP := (h t).1
    rw [show abstractScalarJacobiGram A γ J=P from rfl,he] at hP
    have hx := hP.unique hD
    linear_combination hx / 2
  have hE : ∀ t,C t=gp t^2*C₀ := by
    intro t
    have he : B=(fun r=>g r*gp r*C₀) := funext hM
    have hD := ((hg t).mul (hgp t)).mul_const C₀
    have hB := (h t).2.1
    rw [show abstractScalarJacobiMixed A γ J=B from rfl,he] at hB
    have hx := hB.unique hD
    change C t-κ t*P t=_ at hx
    rw [hN t] at hx
    linear_combination hx
  exact fun t=>⟨hN t,hM t,hE t⟩

theorem abstractScalarNormalJacobiZeroAndTerminalDerivative
    (hγ : AbstractAtlasGlobalUnitGeodesic A γ) (hJ : AbstractAtlasNormalJacobi A γ J)
    (κ f fp g gp : ℝ→ℝ) (hK : AbstractAtlasScalarAlong A γ κ)
    (hf0 : f 0=1) (hfp0 : fp 0=0) (hg0 : g 0=0) (hgp0 : gp 0=1)
    (hf : ∀ t,HasDerivAt f (fp t) t) (hfp : ∀ t,HasDerivAt fp (-κ t*f t) t)
    (hg : ∀ t,HasDerivAt g (gp t) t) (hgp : ∀ t,HasDerivAt gp (-κ t*g t) t)
    (hW : ∀ t,f t*gp t-fp t*g t=1) (hzero : abstractNormalJacobiZeroAt A γ J 0)
    (i : I) (hi : abstractUnitStateBase A (γ 0)∈(A.chart i).source)
    (hJ0 : deriv (fun r=>abstractTangentCoordinateVelocity A i (J r)) 0≠0) :
    (∀ t,abstractNormalJacobiZeroAt A γ J t↔g t=0) ∧
      ∀ t, g t=0→∀ j,abstractUnitStateBase A (γ t)∈(A.chart j).source→
        deriv (fun r=>abstractTangentCoordinateVelocity A j (J r)) t≠0 := by
  let C₀ := abstractNormalJacobiInitialDerivativeGram A γ J i
  have hC₀ : 0<C₀ := A.strongConvex i (abstractStatePosition A i (γ 0))
    (abstractStateVelocity A i (γ 0)) _ (abstractUnitStateSlit A i (γ 0) hi).1
    (abstractUnitStateSlit A i (γ 0) hi).2 hJ0
  have h := abstractScalarJacobiZeroGramExpansion A γ J hγ hJ κ f fp g gp hK
    hf0 hfp0 hg0 hgp0 hf hfp hg hgp hW hzero i hi
  have hzeroIff : ∀ t,abstractNormalJacobiZeroAt A γ J t↔g t=0 := by
    intro t
    rw [←abstractNormalJacobiGramZeroIff A γ J hJ t]
    change abstractScalarJacobiGram A γ J t=0↔g t=0
    rw [(h t).1]
    constructor
    · intro he
      have hz := (mul_eq_zero.mp he).resolve_right hC₀.ne'
      nlinarith
    · intro he;rw [he,zero_pow (by decide : 2≠0),zero_mul]
  refine ⟨hzeroIff,?_⟩
  intro t hgt j hj
  have hgpt : gp t≠0 := by
    intro he
    have hW' := hW t
    rw [hgt,he] at hW';norm_num at hW'
  have hpositive : 0<abstractScalarJacobiDerivativeGram A γ J κ t := by
    rw [(h t).2.2]
    exact mul_pos (sq_pos_of_ne_zero hgpt) hC₀
  have hreg := (abstractScalarJacobiDerivativeGramAtZeroOfField A γ J hγ hJ κ hK t
    ((hzeroIff t).mpr hgt) j hj).2
  intro he
  rw [hreg,he] at hpositive
  simp [bilinear] at hpositive

end
end HomogeneousRanders
