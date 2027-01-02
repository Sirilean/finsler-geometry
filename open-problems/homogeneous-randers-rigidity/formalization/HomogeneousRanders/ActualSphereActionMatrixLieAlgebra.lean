import HomogeneousRanders.ActualSphereActionMatrixLogGerm

/-! The infinitesimal one-parameter directions in a closed
multiplicative set of a real Banach algebra form a real vector
subspace. Closure under addition follows directly from the
local logarithm of exp(sX)exp(sY): its derivative at zero is
X+Y, and large natural powers converge to exp(t(X+Y)).
This supplies the Trotter step without assuming a product
formula for noncommuting operators. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff

variable {A:Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

def actualMatrixOneParameterDirections (H:Set A):Set A:=
  {x | ∀ t:ℝ,NormedSpace.exp ℝ (t • x)∈H}

theorem actualMatrixOneParameterDirections_closed (H:Set A) (hH:IsClosed H):
    IsClosed (actualMatrixOneParameterDirections H):=by
  have he:actualMatrixOneParameterDirections H=⋂ t:ℝ,(fun x:A=>NormedSpace.exp ℝ (t • x)) ⁻¹' H:=by ext x;simp [actualMatrixOneParameterDirections]
  rw [he]
  exact isClosed_iInter fun t=>hH.preimage (NormedSpace.exp_continuous.comp (continuous_const.smul continuous_id))

theorem actualMatrixExpCurve_derivative (x:A):
    HasDerivAt (fun t:ℝ=>NormedSpace.exp ℝ (t • x)) x 0:=by
  have hd : HasDerivAt (fun t:ℝ=>t • x) x 0 := by simpa using (hasDerivAt_id (0:ℝ) |>.smul_const x)
  have h : HasFDerivAt (NormedSpace.exp ℝ : A → A) (1 : A →L[ℝ] A) ((0:ℝ) • x) := by rw [zero_smul];exact hasFDerivAt_exp_zero
  exact h.comp_hasDerivAt 0 hd

theorem actualMatrixLogProduct_derivative (x y:A):
    HasDerivAt (fun t:ℝ=>actualMatrixLogGerm (NormedSpace.exp ℝ (t • x)*NormedSpace.exp ℝ (t • y))) (x+y) 0:=by
  have hx:=actualMatrixExpCurve_derivative x
  have hy:=actualMatrixExpCurve_derivative y
  have hp:=hx.mul hy
  have hp':HasDerivAt (fun t:ℝ=>NormedSpace.exp ℝ (t • x)*NormedSpace.exp ℝ (t • y)) (x+y) 0:=by
    simpa [zero_smul,NormedSpace.exp_zero] using hp
  have h:=actualMatrixLogGerm_derivative (A:=A)
  have H : HasFDerivAt (actualMatrixLogGerm (A:=A)) (ContinuousLinearMap.id ℝ A) (NormedSpace.exp ℝ ((0:ℝ) • x)*NormedSpace.exp ℝ ((0:ℝ) • y)) := by simpa using h
  exact H.comp_hasDerivAt 0 hp'

theorem actualMatrixOneParameterDirections_add (H:Set A) (hH:IsClosed H)
    (hMul:∀ a∈H,∀ b∈H,a*b∈H)
    (x y:A) (hx:x∈actualMatrixOneParameterDirections H) (hy:y∈actualMatrixOneParameterDirections H):
    x+y∈actualMatrixOneParameterDirections H:=by
  intro t
  let X:=t • x
  let Y:=t • y
  let q:=fun s:ℝ=>actualMatrixLogGerm (NormedSpace.exp ℝ (s • X)*NormedSpace.exp ℝ (s • Y))
  have hq:=actualMatrixLogProduct_derivative X Y
  have hq0:q 0=0:=by simp [q,NormedSpace.exp_zero,actualMatrixLogGerm_one]
  let a:=fun n:ℕ=>((n:ℝ)+1)⁻¹
  have ha:Tendsto a atTop (nhds 0):=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hap:∀ n,0<a n:=fun n=>by unfold a;positivity
  have haRight:Tendsto a atTop (nhdsWithin 0 (Ioi 0)):=tendsto_nhdsWithin_iff.mpr
    ⟨ha,Eventually.of_forall hap⟩
  have hlim:Tendsto (fun n:ℕ=>(n+1:ℕ) • q (a n)) atTop (nhds (X+Y)):=by
    change HasDerivAt q (X+Y) 0 at hq
    have H:=hq.tendsto_slope_zero_right.comp haRight
    convert H using 1
    funext n
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    simp [a,hq0]
  have hp0:Tendsto (fun n:ℕ=>NormedSpace.exp ℝ (a n • X)*NormedSpace.exp ℝ (a n • Y)) atTop (nhds 1):=by
    have hX := (NormedSpace.exp_continuous (𝕂:=ℝ)).continuousAt.tendsto.comp (ha.smul (tendsto_const_nhds (x:=X)))
    have hY := (NormedSpace.exp_continuous (𝕂:=ℝ)).continuousAt.tendsto.comp (ha.smul (tendsto_const_nhds (x:=Y)))
    simpa using hX.mul hY
  have hNear:∀ᶠ n in atTop,NormedSpace.exp ℝ (q (a n))=
      NormedSpace.exp ℝ (a n • X)*NormedSpace.exp ℝ (a n • Y):=
    hp0.eventually actualMatrixExpLog_eventually
  have hPow:∀ᶠ n in atTop,NormedSpace.exp ℝ ((n+1:ℕ) • q (a n))∈H:=by
    filter_upwards [hNear] with n hn
    rw [NormedSpace.exp_nsmul,hn]
    have hP:NormedSpace.exp ℝ (a n • X)*NormedSpace.exp ℝ (a n • Y)∈H:=by
      apply hMul
      · unfold X;rw [smul_smul];exact hx _
      · unfold Y;rw [smul_smul];exact hy _
    have hPowMem:∀ k:ℕ,(NormedSpace.exp ℝ (a n • X)*NormedSpace.exp ℝ (a n • Y))^(k+1)∈H:=by
      intro k
      induction k with
      | zero=>simpa using hP
      | succ k ih=>rw [pow_succ];exact hMul _ ih _ hP
    exact hPowMem n
  have hExp : Tendsto (fun n : ℕ => NormedSpace.exp ℝ ((n+1:ℕ) • q (a n))) atTop (nhds (NormedSpace.exp ℝ (X+Y))) := (NormedSpace.exp_continuous (𝕂:=ℝ) (𝔸:=A)).continuousAt.tendsto.comp hlim
  have Hlim:=hH.mem_of_tendsto hExp hPow
  simpa [X,Y,smul_add] using Hlim

def actualMatrixOneParameterSubspace (H:Set A) (hH:IsClosed H)
    (h1:(1:A)∈H) (hMul:∀ a∈H,∀ b∈H,a*b∈H):Submodule ℝ A where
  carrier:=actualMatrixOneParameterDirections H
  zero_mem':=fun t=>by rw [smul_zero,NormedSpace.exp_zero];exact h1
  add_mem':=fun hx hy=>actualMatrixOneParameterDirections_add H hH hMul _ _ hx hy
  smul_mem':=fun r x hx t=>by rw [smul_smul];exact hx _

end
end HomogeneousRanders
