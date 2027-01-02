import HomogeneousRanders.Goals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import HomogeneousRanders.Support

/-!
# Nontrivial intermediate propositions

Statements with suffix Goal are not proven. They encode the main
irreducible geometric and analytic steps using the actual metric,
support function, canonical curvature, and geodesic equation.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open scoped BigOperators
open MeasureTheory

def supportHessian {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x n u v : Vec ι) : ℝ :=
  ((fderiv ℝ (fderiv ℝ (support F.F x)) n) u) v

/-- Convex regularity and the actual Legendre velocity existence. -/
def DualVelocityGoal : Prop :=
  ∀ n : ℕ, 1<n → ∀ F : SphereMetric (Fin (n+1)),
    ∀ x p, OnSphere x → Tangent x p → p≠0 →
      0<support F.F x p ∧ ∃! y, DualVelocity F x p y

/-- Equation (2.1): the inverse restricted to the normal hyperplane.
The unknown W is solved for by the dual Hessian, not prescribed. -/
def RestrictedDualInverseGoal : Prop :=
  ∀ n : ℕ, 1<n → ∀ F : SphereMetric (Fin (n+1)),
    ∀ x p y, OnSphere x → Tangent x p → dot p p=1 →
      DualVelocity F x p y →
      ∀ Z, Tangent x Z → dot p Z=0 →
        ∃! W, Tangent x W ∧ dot p W=0 ∧
          (∀ V, Tangent x V → dot p V=0 →
            supportHessian F x p W V=dot Z V) ∧
          (∀ Z', Tangent x Z' → dot p Z'=0 →
            fibreHessian F.F x y Z Z'=
              dot W Z'/support F.F x p)

/-- Infinitesimal isometry through an actual smooth one-parameter group. -/
structure KillingVariation {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) where
  flow : ℝ → SphereDiffeomorphism ι
  isometric : ∀ t, MetricIsometry F (flow t)
  initial : ∀ x, OnSphere x → (flow 0).f x=x
  groupLaw : ∀ s t x, OnSphere x →
    (flow (s+t)).f x=(flow s).f ((flow t).f x)
  smoothOrbit : ∀ x, OnSphere x → ContDiff ℝ ∞ (fun t => (flow t).f x)

def KillingField {ι : Type*} [Fintype ι] {F : SphereMetric ι}
    (X : KillingVariation F) (x : Vec ι) : Vec ι :=
  deriv (fun t => (X.flow t).f x) 0

/-- The momentum of an actual Killing field along an actual unit geodesic. -/
def KillingMomentum {ι : Type*} [Fintype ι] {F : SphereMetric ι}
    (X : KillingVariation F) (γ : ℝ → Vec ι) (t : ℝ) : ℝ :=
  (fderiv ℝ (energy F.F (γ t)) (deriv γ t)) (KillingField X (γ t))

def KillingMomentumGoal : Prop :=
  ∀ n : ℕ, 1<n → ∀ F : SphereMetric (Fin (n+1)),
    ∀ X : KillingVariation F, ∀ γ, UnitGeodesic n F γ →
      ∀ t, KillingMomentum X γ t=KillingMomentum X γ 0

/-- Killing field restricted to a unit geodesic is normal Jacobi
if and only if its conserved tangent momentum vanishes; the
forward implication is the one used by the proof. -/
def NormalKillingJacobiGoal : Prop :=
  ∀ n : ℕ, 1<n → ∀ F : SphereMetric (Fin (n+1)),
    ∀ X : KillingVariation F, ∀ γ, UnitGeodesic n F γ →
      KillingMomentum X γ 0=0 →
      NormalJacobi n F γ (fun t => KillingField X (γ t))

/-- Covariant derivative along a coordinate geodesic:
    dJ/dt + N J, where N=∂G/∂y from its canonical spray. -/
def covariantAlong {n : ℕ} (L : LocalL n)
    (q J : ℝ → Vec (Fin n)) (t : ℝ) : Vec (Fin n) :=
  deriv J t + fderiv ℝ (spray L (q t)) (deriv q t) (J t)

/-- Coordinate Wronskian of actual Jacobi fields.
To be linked to the infinitesimal cotangent-lift momentum bracket. -/
def jacobiWronskian {n : ℕ} (L : LocalL n)
    (q J K : ℝ → Vec (Fin n)) (t : ℝ) : ℝ :=
  let g := gMatrix L (q t) (deriv q t)
  bilinear g (covariantAlong L q J t) (K t)
    - bilinear g (J t) (covariantAlong L q K t)

/-- Quaternionic basepoint and first horizontal direction.
The second coordinate exists because k≥2 is an explicit assumption. -/
def baseX {k : ℕ} (_hk : 1≤k) : Vec (QIndex k) :=
  fun ij => if ij.1.val=0 ∧ ij.2.val=0 then 1 else 0

def baseE {k : ℕ} (_hk : 2≤k) : Vec (QIndex k) :=
  fun ij => if ij.1.val=1 ∧ ij.2.val=0 then 1 else 0

def imag3 (v : Vec (Fin 3)) : Q4 := ⟨0,v 0,v 1,v 2⟩

def bodySupport (F : SphereMetric (QIndex 1)) (v : Vec (Fin 3)) : ℝ :=
  support F.F (baseX (by decide : 1≤1))
      (rightAct (baseX (by decide : 1≤1)) (imag3 v))

/-- Standard area coordinates on the body two-sphere. -/
def bodyDirection (θ z : ℝ) : Vec (Fin 3) :=
  fun i => if i.val=0 then Real.sqrt (1-z^2)*Real.cos θ
    else if i.val=1 then Real.sqrt (1-z^2)*Real.sin θ else z

/-- The integral in Proposition 6, written in the area coordinates of
its actual unit 2-sphere. -/
def bodyAreaIntegral (F : SphereMetric (QIndex 1)) : ℝ :=
  ∫ z in (-1:ℝ)..1, ∫ θ in (0:ℝ)..(2*Real.pi),
    bodySupport F (bodyDirection θ z)

def NormalizedScalar (F : SphereMetric (QIndex 1)) : Prop :=
  ScalarFlag 3 F ∧
  ∀ γ, UnitGeodesic 3 F γ → FirstConjugateAt 3 F γ Real.pi

/-- The antipodal mean identity needs common time and no return.
The latter are supplied by the actual CommonFirstTimeGoal. -/
def BodyMeanGoal : Prop :=
  ∀ F : SphereMetric (QIndex 1), SpInvariant F →
    NormalizedScalar F →
    (∀ x, OnSphere x → ∃ z, z≠x ∧
      ∀ γ, UnitGeodesic 3 F γ → γ 0=x →
       γ Real.pi=z ∧ ∀ t, 0<t → t≤Real.pi → γ t≠x) →
    bodyAreaIntegral F=4*Real.pi

/-- Equality case in the two-dimensional area/trace squeeze. -/
def BodyHessianGoal : Prop :=
  ∀ F : SphereMetric (QIndex 1), SpInvariant F →
    NormalizedScalar F → bodyAreaIntegral F=4*Real.pi →
    ∀ x n u v, OnSphere x → Tangent x n → dot n n=1 →
      Tangent x u → dot n u=0 →
      Tangent x v → dot n v=0 →
      supportHessian F x n u v=dot u v

/-- φ in the quaternionic model is extracted from the actual support
function at the fixed point and chosen horizontal line. -/
def phiFromSupport {k : ℕ} (hk : 2≤k)
    (F : SphereMetric (QIndex k)) (v : Vec (Fin 3)) : ℝ :=
  let x := baseX (by omega : 1≤k)
  support F.F x
    (rightAct x (imag3 v)+Real.sqrt (1-dot v v) • baseE hk)

def phiGrad {k : ℕ} (hk : 2≤k) (F : SphereMetric (QIndex k))
    (v : Vec (Fin 3)) : Vec (Fin 3) :=
  fun i => fderiv ℝ (phiFromSupport hk F) v (localBasis i)

def phiHess {k : ℕ} (hk : 2≤k) (F : SphereMetric (QIndex k))
    (v : Vec (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => (fderiv ℝ (fun w => phiGrad hk F w i) v) (localBasis j)

def phiC {k : ℕ} (hk : 2≤k) (F : SphereMetric (QIndex k))
    (v : Vec (Fin 3)) : ℝ :=
  phiFromSupport hk F v-dot v (phiGrad hk F v)

def mixedM (v : Vec (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  1-Matrix.of (fun i j => v i*v j)

/-- D=-c^{-1}(cI+QM)^{-1}Q, exactly as in equation (4.4). -/
def mixedD {k : ℕ} (hk : 2≤k) (F : SphereMetric (QIndex k))
    (v : Vec (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  let c := phiC hk F v
  let Q := phiHess hk F v
  (-c⁻¹) • (((c • (1 : Matrix (Fin 3) (Fin 3) ℝ))+Q*mixedM v)⁻¹*Q)

/-- Invertibility arises from actual fibre strong convexity, not from
assuming the Hessian Q is invertible. -/
def MixedCPositiveGoal : Prop :=
  ∀ k : ℕ, ∀ hk : 2≤k, ∀ F : SphereMetric (QIndex k),
    SpInvariant F → ∀ v : Vec (Fin 3), dot v v<1 →
      0<phiC hk F v ∧
      Matrix.det ((phiC hk F v • (1 : Matrix (Fin 3) (Fin 3) ℝ))+
        phiHess hk F v*mixedM v)≠0

/-- Proposition 8: the scalarity conclusion of the mixed three-field
Gram identity. No D scalar premise appears here. -/
def MixedDScalarGoal : Prop :=
  ∀ k : ℕ, ∀ hk : 2≤k, ∀ F : SphereMetric (QIndex k),
    SpInvariant F → ScalarFlag (4*k-1) F →
    ∀ v : Vec (Fin 3), dot v v<1 →
      ∃ d : ℝ, mixedD hk F v=d • (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- The intermediate analytic consequence follows from D scalar;
proving the hypothesis from curvature is precisely MixedDScalarGoal. -/
def RadialSupportGoal : Prop :=
  ∀ k : ℕ, ∀ hk : 2≤k, ∀ F : SphereMetric (QIndex k),
    SpInvariant F →
      (∀ v : Vec (Fin 3), dot v v<1 →
        ∃ d : ℝ, mixedD hk F v=d • (1 : Matrix (Fin 3) (Fin 3) ℝ)) →
    ∃ (ψ : ℝ → ℝ) (w : Vec (Fin 3)),
      deriv ψ 0=0 ∧ ∀ v : Vec (Fin 3), dot v v<1 →
       phiFromSupport hk F v=ψ (roundLength v)+dot w v

/-- Geodesic reconstruction in equation (4.8) after establishing
radiality. The actual geodesic solves UnitGeodesic; q is not
an arbitrarily assumed right symmetry. -/
def MixedPhaseGoal : Prop :=
  ∀ k : ℕ, ∀ hk : 2≤k, ∀ F : SphereMetric (QIndex k),
    SpInvariant F →
      (∀ v : Vec (Fin 3), dot v v<1 →
        ∃ d : ℝ, mixedD hk F v=d • (1 : Matrix (Fin 3) (Fin 3) ℝ)) →
      ∀ γ x n e v y, UnitGeodesic (4*k-1) F γ →
        QuaternionicMixedParameters x n e v →
        DualVelocity F x n y → γ 0=x → deriv γ 0=y →
      ∃ q : ℝ → Q4, q 0=Q4.one ∧
        (∀ t, Q4.sqNorm (q t)=1) ∧
        ∀ t, γ t=
           rightAct
             (Real.cos (phiC hk F (fun i => if i.val=0 then v.i else
                 if i.val=1 then v.j else v.k)*t) • x+
              Real.sin (phiC hk F (fun i => if i.val=0 then v.i else
                 if i.val=1 then v.j else v.k)*t) • n) (q t)

end
end HomogeneousRanders
