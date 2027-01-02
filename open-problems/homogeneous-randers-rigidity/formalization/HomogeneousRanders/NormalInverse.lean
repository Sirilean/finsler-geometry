import HomogeneousRanders.SupportDifferentiability
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Algebra of the normal inverse in Lemma 1

The hypotheses of the coordinate lemma below are precisely the
differentiated Legendre identities; the separate geometric task is
to establish those identities on the intrinsic tangent space. No
positive normal Hessian or inverse on that normal space is assumed.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators

theorem dotSwapActual {ι : Type*} [Fintype ι] (u v : Vec ι) :
    dot u v=dot v u := by simp [dot,mul_comm]

/-- The following proof is the chain rule for mutually inverse
differentiable gradient maps, retaining the real derivatives. -/
theorem localDerivativeInverse {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E → G) (g : G → E) (x : E)
    (A : E →L[ℝ] G) (B : G →L[ℝ] E)
    (hf : HasFDerivAt f A x) (hg : HasFDerivAt g B (f x))
    (hinv : ∀ᶠ z in nhds x, g (f z)=z) :
    B.comp A=ContinuousLinearMap.id ℝ E := by
  have hc := hg.comp x hf
  have hid : HasFDerivAt (fun z : E => g (f z)) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).congr_of_eventuallyEq hinv
  exact hc.unique hid

theorem normalProjectionFormula {ι : Type*} [Fintype ι]
    (n z : Vec ι) (hn : dot n n=1) :
    tangentProjection n z=z-dot n z • n := by
  funext i
  simp [tangentProjection,hn]

theorem normalProjectionNormal {ι : Type*} [Fintype ι]
    (n z : Vec ι) (hn : dot n n=1) :
    dot n (tangentProjection n z)=0 := by
  rw [normalProjectionFormula n z hn,dotSubRight,dotSmulRight,hn]
  ring

theorem normalProjectionPairing {ι : Type*} [Fintype ι]
    (n z w : Vec ι) (hn : dot n n=1) (hw : dot n w=0) :
    dot (tangentProjection n z) w=dot z w := by
  rw [normalProjectionFormula n z hn,dotSubLeft,dotSmulLeft,hw]
  ring

/-- Finite-dimensional algebra of the differentiated Legendre identity.
A and C are the primal and dual energy Hessian linear maps, B is the
degree-one support Hessian, all restricted to the original fibre.
Their derivative identities produce a unique inverse on n-perp.
This theorem uses neither an assumed invertibility of B nor a
normal-Hessian conclusion as a premise. -/
theorem normalInverseFromDifferentiatedLegendre {ι : Type*} [Fintype ι]
    (A C B : Vec ι →ₗ[ℝ] Vec ι) (n y : Vec ι) (h : ℝ)
    (hh : 0<h) (hn : dot n n=1)
    (hA : ∀ z w, dot (A z) w=dot z (A w))
    (hAy : A y=h⁻¹ • n)
    (_hpos : ∀ z, z≠0 → 0<dot (A z) z)
    (hCA : ∀ z, C (A z)=z)
    (hB : B n=0)
    (_hBN : ∀ z, dot n (B z)=0)
    (hC : ∀ z, C z=dot y z • y+h • B z) :
    ∀ Z, dot n Z=0 → ∃! W, dot n W=0 ∧ B W=Z ∧
      ∀ Z', dot n Z'=0 → dot (A Z) Z'=dot W Z'/h := by
  intro Z hZ
  let W := h • tangentProjection n (A Z)
  have hnormal : dot n W=0 := by
    unfold W
    rw [dotSmulRight,normalProjectionNormal _ _ hn,mul_zero]
  have hAZy : dot y (A Z)=0 := by
    rw [dotSwapActual y (A Z),hA Z y,hAy,dotSmulRight,dotSwapActual Z n,hZ,mul_zero]
  have hBw : B W=Z := by
    unfold W
    rw [map_smul,normalProjectionFormula _ _ hn,map_sub,map_smul,hB,smul_zero,sub_zero]
    have ht := hCA Z
    rw [hC,hAZy,zero_smul,zero_add] at ht
    exact ht
  have hp : ∀ Z', dot n Z'=0 → dot (A Z) Z'=dot W Z'/h := by
    intro Z' hZ'
    unfold W
    rw [dotSmulLeft,normalProjectionPairing n (A Z) Z' hn hZ']
    field_simp [ne_of_gt hh]
  refine ⟨W,⟨hnormal,hBw,hp⟩,?_⟩
  intro V hV
  let u := V-W
  have huN : dot n u=0 := by
    unfold u
    rw [dotSubRight,hV.1,hnormal,sub_zero]
  have huB : B u=0 := by
    unfold u
    rw [map_sub,hV.2.1,hBw,sub_self]
  have huPair : dot u u=0 := by
    have h1 := hV.2.2 u huN
    have h2 := hp u huN
    unfold u at *
    rw [dotSubLeft]
    have hEq : dot V (V-W)=dot W (V-W) := by
      exact (div_left_inj' (ne_of_gt hh)).mp (h1.symm.trans h2)
    linarith
  have hu0 : u=0 := roundDotSelfZero u huPair
  exact sub_eq_zero.mp hu0

/-- Euler identity of the primal energy at a nonzero tangent vector.
The radial line is positive in a neighborhood of one, so the
positive homogeneity axiom suffices without reversibility. -/
theorem energyEulerActual {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x y : Vec ι)
    (hx : OnSphere x) (hy : Tangent x y) (hne : y≠0) :
    fderiv ℝ (energy F.F x) y y=2*energy F.F x y := by
  have hd := (fibreEnergyContDiffAt F x y hx hy hne).differentiableAt (by simp)
  have hline : HasDerivAt (fun t : ℝ => t • y) y 1 := by
    simpa using (hasDerivAt_id (1:ℝ)).smul_const y
  have h1 : HasDerivAt (fun t : ℝ => energy F.F x (t • y))
      (fderiv ℝ (energy F.F x) y y) 1 := by
    have hbase : HasFDerivAt (energy F.F x) (fderiv ℝ (energy F.F x) y) ((1:ℝ) • y) := by simpa using hd.hasFDerivAt
    exact hbase.comp_hasDerivAt (1:ℝ) hline
  have h2 : HasDerivAt (fun t : ℝ => t^2*energy F.F x y)
      (2*energy F.F x y) 1 := by
    simpa using ((hasDerivAt_id (1:ℝ)).pow 2).mul_const (energy F.F x y)
  have he : (fun t : ℝ => t^2*energy F.F x y) =ᶠ[nhds 1]
      (fun t : ℝ => energy F.F x (t • y)) := by
    filter_upwards [lt_mem_nhds (show (0:ℝ)<1 by norm_num)] with t ht
    exact (energyNonnegativeScale F x y hx hy t ht.le).symm
  exact h1.unique (h2.congr_of_eventuallyEq he.symm)

end
end HomogeneousRanders
