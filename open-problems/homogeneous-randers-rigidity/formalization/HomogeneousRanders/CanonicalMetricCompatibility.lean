import HomogeneousRanders.CanonicalMixedPartial

/-!
# Actual canonical spray metric compatibility

Differentiate the defining equation 2g G= L_yx v-L_x in a
velocity coordinate. Actual mixed-partial symmetry turns the
derivative of the right-hand side into the time derivative of g
plus the skew part of L_yx. This establishes the metric connection
identity on the actual chart.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology
open scoped BigOperators

def chartMetricRate {n : ℕ} (L : LocalL n) (q v : Vec (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (∑ k, dX (fun a b => gMatrix L a b i j) q v k*v k)-
    (∑ k, 2*dY (fun a b => gMatrix L a b i j) q v k*spray L q v k)

def chartMixedMatrix {n : ℕ} (L : LocalL n) (q v : Vec (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ := fun i j => mixedXY L q v i j

theorem actualSprayMetricForce {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (q v : Vec (Fin n)) (hq : q∈C.U) (hv : v≠0) :
    (2:ℝ) • matrixAct (gMatrix (chartEnergy F C) q v) (spray (chartEnergy F C) q v)=
      elForce (chartEnergy F C) q v := by
  let L := chartEnergy F C
  have h := sprayForceIdentity L q v (actualChartMatrixDet F C q v hq hv)
  rw [matrixActSmulVector] at h
  funext i
  have he := congrFun h i
  change (-2:ℝ)*matrixAct (gMatrix L q v) (spray L q v) i= -elForce L q v i at he
  change (2:ℝ)*matrixAct (gMatrix L q v) (spray L q v) i=elForce L q v i
  linarith

/-- Actual third-derivative identities needed in the first-order
coefficient comparison. Both follow from symmetry of the
appropriate first scalar derivative. -/
theorem actualGDerivativeSymmetry {n : ℕ} (L : LocalL n) (q v : Vec (Fin n))
    (hL : ContDiffAt ℝ ∞ (Function.uncurry L) (q,v))
    (i j k : Fin n) :
    dY (fun a b => mixedXY L a b i k) q v j=
      dX (fun a b => gMatrix L a b i j) q v k ∧
    dY (fun a b => gMatrix L a b i k) q v j=
      dY (fun a b => gMatrix L a b i j) q v k := by
  let A := fun a b => dY L a b i
  have hA := localSmoothPartialY L q v hL i
  constructor
  · exact (scalarMixedPartialCommute A q v j k hA).symm
  · exact localVelocityHessianSymm A q v k j hA

/-- Coordinate derivative of the canonical matrix force with respect
to v_j. The proof is finite product differentiation plus the
original mixed-partial identities. -/
theorem actualForceVelocityDerivative {n : ℕ} (L : LocalL n) (q v : Vec (Fin n))
    (hL : ContDiffAt ℝ ∞ (Function.uncurry L) (q,v))
    (i j : Fin n) :
    HasDerivAt (fun t : ℝ => elForce L q (v+t • localBasis j) i)
      ((∑ k, dX (fun a b => gMatrix L a b i j) q v k*v k)+
        mixedXY L q v i j-mixedXY L q v j i) 0 := by
  have hline := affineHasDerivAt v (localBasis j) 0
  have hhold : ∀ f : LocalL n, ContDiffAt ℝ ∞ (Function.uncurry f) (q,v) →
      HasDerivAt (fun t : ℝ => f q (v+t • localBasis j)) (dY f q v j) 0 := by
    intro f hf
    have hmap : ContDiffAt ℝ ∞ (fun w : Vec (Fin n) => (q,w)) v := by fun_prop
    have hb : HasFDerivAt (f q) (fderiv ℝ (f q) v) (v+(0:ℝ) • localBasis j) := by rw [zero_smul,add_zero]; exact ((hf.comp v hmap).differentiableAt (by simp)).hasFDerivAt
    have hd := hb.comp_hasDerivAt (0:ℝ) hline
    simpa [dY] using hd
  have hS : ∀ k, HasDerivAt (fun t : ℝ => mixedXY L q (v+t • localBasis j) i k)
      (dY (fun a b => mixedXY L a b i k) q v j) 0 := by
    intro k
    exact hhold _ (localSmoothPartialX (fun a b => dY L a b i) q v
      (localSmoothPartialY L q v hL i) k)
  have hvk : ∀ k, HasDerivAt (fun t : ℝ => (v+t • localBasis j) k) (localBasis j k) 0 := by
    intro k
    exact (ContinuousLinearMap.proj k).hasFDerivAt.comp_hasDerivAt (0:ℝ) hline
  have hx := hhold (fun a b => dX L a b i) (localSmoothPartialX L q v hL i)
  have hd := (HasDerivAt.fun_sum (u:=Finset.univ) (fun k _ => (hS k).mul (hvk k))).sub hx
  convert hd using 1
  simp only [zero_smul,add_zero]
  rw [Finset.sum_add_distrib]
  have h1 : (∑ k, dY (fun a b => mixedXY L a b i k) q v j*v k)=
      ∑ k, dX (fun a b => gMatrix L a b i j) q v k*v k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [(actualGDerivativeSymmetry L q v hL i j k).1]
  have h2 : (∑ k, mixedXY L q v i k*localBasis j k)=
      mixedXY L q v i j := by
    classical
    simp [localBasis,mul_ite]
  rw [h1,h2,←scalarMixedPartialCommute L q v j i hL]
  rfl

/-- Actual connection coefficient identity 2gN=g'+S-Sᵀ,
obtained by differentiating the canonical spray equation.
The g' here is the exact derivative along q'=v,v'=-2G. -/
theorem actualCanonicalConnectionMetricIdentity {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (q v : Vec (Fin n)) (hq : q∈C.U) (hv : v≠0) :
    (2:ℝ) • (gMatrix (chartEnergy F C) q v*sprayVerticalMatrix (chartEnergy F C) q v)=
      chartMetricRate (chartEnergy F C) q v+
      chartMixedMatrix (chartEnergy F C) q v-
      (chartMixedMatrix (chartEnergy F C) q v).transpose := by
  let L := chartEnergy F C
  have hL := actualChartEnergyJointSmooth F C q v hq hv
  have hSpray := actualCanonicalSpraySmooth F C q v hq hv
  ext i j
  let w := fun t : ℝ => v+t • localBasis j
  have hline := affineHasDerivAt v (localBasis j) 0
  have hhold : ∀ f : LocalL n, ContDiffAt ℝ ∞ (Function.uncurry f) (q,v) →
      HasDerivAt (fun t : ℝ => f q (w t)) (dY f q v j) 0 := by
    intro f hf
    have hmap : ContDiffAt ℝ ∞ (fun a : Vec (Fin n) => (q,a)) v := by fun_prop
    have hb : HasFDerivAt (f q) (fderiv ℝ (f q) v) (v+(0:ℝ) • localBasis j) := by rw [zero_smul,add_zero]; exact ((hf.comp v hmap).differentiableAt (by simp)).hasFDerivAt
    have hd := hb.comp_hasDerivAt (0:ℝ) hline
    simpa [w,dY] using hd
  have hg : ∀ k, HasDerivAt (fun t : ℝ => gMatrix L q (w t) i k)
      (dY (fun a b => gMatrix L a b i k) q v j) 0 :=
    fun k => hhold (fun a b => gMatrix L a b i k) (localGMatrixEntriesSmooth L q v hL i k)
  have hs : ∀ k, HasDerivAt (fun t : ℝ => spray L q (w t) k)
      (dY (sprayComp L k) q v j) 0 :=
    fun k => hhold (sprayComp L k) ((contDiffAt_pi.1 hSpray) k)
  have hsum := (HasDerivAt.fun_sum (u:=Finset.univ) (fun k _ => (hg k).mul (hs k))).const_mul 2
  have hforce := actualForceVelocityDerivative L q v hL i j
  have hnear : ∀ᶠ t : ℝ in nhds 0, w t≠0 := by
    have hc : Continuous w := by unfold w; fun_prop
    exact hc.continuousAt.eventually (isOpen_compl_singleton.mem_nhds (by simpa [w] using hv))
  have hevent : (fun t : ℝ => elForce L q (w t) i) =ᶠ[nhds 0]
      (fun t => 2*∑ k, gMatrix L q (w t) i k*spray L q (w t) k) := by
    filter_upwards [hnear] with t ht
    have h := congrFun (actualSprayMetricForce F C q (w t) hq ht) i
    exact h.symm
  have he := hsum.unique (hforce.congr_of_eventuallyEq hevent.symm)
  simp only [w,zero_smul,add_zero,Finset.sum_add_distrib] at he
  have he' : (∑ k, dY (fun a b => gMatrix L a b i k) q v j*spray L q v k)=
      ∑ k, dY (fun a b => gMatrix L a b i j) q v k*spray L q v k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [(actualGDerivativeSymmetry L q v hL i j k).2]
  rw [he'] at he
  change 2*(∑ k, gMatrix L q v i k*dY (sprayComp L k) q v j)=
    ((∑ k, dX (fun a b => gMatrix L a b i j) q v k*v k)-
      ∑ k, 2*dY (fun a b => gMatrix L a b i j) q v k*spray L q v k)+
      mixedXY L q v i j-mixedXY L q v j i
  have h2 : (∑ k, 2*dY (fun a b => gMatrix L a b i j) q v k*spray L q v k)=
      2*∑ k, dY (fun a b => gMatrix L a b i j) q v k*spray L q v k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [h2]
  linarith

end
end HomogeneousRanders
