import HomogeneousRanders.Quaternion
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Intrinsic hypotheses and coordinate curvature definitions

Finite real coordinate spaces carry their usual finite-dimensional
topology. The round inner product is defined explicitly; we do not
use the supremum norm of a function space as the round length.

This file gives executable definitions for the mathematical objects of
the main statement. No theorem about the resulting geodesic flow,
regularity, covering, or flag curvature is assumed.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open scoped BigOperators

abbrev Vec (ι : Type*) := ι → ℝ

def dot {ι : Type*} [Fintype ι] (x y : Vec ι) : ℝ :=
  ∑ i, x i * y i

def roundLength {ι : Type*} [Fintype ι] (x : Vec ι) : ℝ :=
  Real.sqrt (dot x x)

def OnSphere {ι : Type*} [Fintype ι] (x : Vec ι) : Prop := dot x x=1

def Tangent {ι : Type*} [Fintype ι] (x y : Vec ι) : Prop := dot x y=0

def tangentProjection {ι : Type*} [Fintype ι] (x y : Vec ι) : Vec ι :=
  fun i => y i - (dot x y/dot x x)*x i

/-- Full slit-tangent regularity is described by a smooth ambient
extension on the open set where the base direction and projected
tangent direction are both nonzero. -/
def slitAmbient {ι : Type*} [Fintype ι] :
    Set (Vec ι × Vec ι) :=
  {z | dot z.1 z.1>0 ∧ tangentProjection z.1 z.2 ≠ 0}

def energy {ι : Type*} (F : Vec ι → Vec ι → ℝ)
    (x y : Vec ι) : ℝ := (F x y)^2/2

def fibreHessian {ι : Type*} [Fintype ι]
    (F : Vec ι → Vec ι → ℝ) (x y u v : Vec ι) : ℝ :=
  ((fderiv ℝ (fderiv ℝ (energy F x)) y) u) v

/-- A smooth strongly convex Finsler norm on the sphere, recorded by
its ambient extension. Only actual metric assumptions are fields:
no endpoint, Jacobi, Randers, or curvature condition is a field.
The unused normal extension never enters the intrinsic chart energy. -/
structure SphereMetric (ι : Type*) [Fintype ι] where
  F : Vec ι → Vec ι → ℝ
  smoothSlit : ContDiffOn ℝ ∞ (fun z : Vec ι × Vec ι => F z.1 z.2) slitAmbient
  zero : ∀ x, OnSphere x → F x 0=0
  positive : ∀ x y, OnSphere x → Tangent x y → y≠0 → 0<F x y
  posHomogeneous : ∀ x y (t : ℝ), OnSphere x → Tangent x y →
      0<t → F x (t • y)=t*F x y
  strongConvex : ∀ x y u, OnSphere x → Tangent x y → y≠0 →
      Tangent x u → u≠0 → 0<fibreHessian F x y u u

/-- Actual convex support function of the tangent unit ball. -/
def support {ι : Type*} [Fintype ι]
    (F : Vec ι → Vec ι → ℝ) (x p : Vec ι) : ℝ :=
  sSup {z : ℝ | ∃ y : Vec ι, Tangent x y ∧ F x y≤1 ∧ z=dot p y}

/-- g_y(u,v) from the fibre Hessian; written explicitly for charts. -/
def localBasis {n : ℕ} (i : Fin n) : Vec (Fin n) :=
  fun j => if j=i then 1 else 0

/-- A local smooth parametrization of the sphere, with full-rank tangent
map and a smooth inverse on its image. These are atlas properties,
not curvature or rigidity assumptions. -/
structure SphereChart (ι : Type*) [Fintype ι] (n : ℕ) where
  U : Set (Vec (Fin n))
  X : Vec (Fin n) → Vec ι
  Y : Vec ι → Vec (Fin n)
  openU : IsOpen U
  sphereImage : ∀ q∈U, OnSphere (X q)
  smoothX : ContDiffOn ℝ ∞ X U
  Ydomain : Set (Vec ι)
  YdomainOpen : IsOpen Ydomain
  imageInYdomain : X '' U ⊆ Ydomain
  smoothY : ContDiffOn ℝ ∞ Y Ydomain
  leftInverse : ∀ q∈U, Y (X q)=q
  rightInverse : ∀ x∈X '' U, X (Y x)=x
  relativelyOpen : ∃ V : Set (Vec ι), IsOpen V ∧
    X '' U = V ∩ {x | OnSphere x}
  tangentImage : ∀ q∈U, ∀ v, Tangent (X q) (fderiv ℝ X q v)
  tangentBijective : ∀ q∈U, ∀ w, Tangent (X q) w →
    ∃! v, fderiv ℝ X q v=w

abbrev LocalL (n : ℕ) := Vec (Fin n) → Vec (Fin n) → ℝ

def chartEnergy {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) : LocalL n :=
  fun q v => energy F.F (C.X q) (fderiv ℝ C.X q v)

def dX {n : ℕ} (L : LocalL n) (q v : Vec (Fin n)) (j : Fin n) : ℝ :=
  fderiv ℝ (fun p => L p v) q (localBasis j)

def dY {n : ℕ} (L : LocalL n) (q v : Vec (Fin n)) (j : Fin n) : ℝ :=
  fderiv ℝ (L q) v (localBasis j)

def gMatrix {n : ℕ} (L : LocalL n) (q v : Vec (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => fderiv ℝ (fun w => dY L q w i) v (localBasis j)

def mixedXY {n : ℕ} (L : LocalL n) (q v : Vec (Fin n)) (i j : Fin n) : ℝ :=
  fderiv ℝ (fun p => dY L p v i) q (localBasis j)

def elForce {n : ℕ} (L : LocalL n) (q v : Vec (Fin n)) : Vec (Fin n) :=
  fun i => (∑ j, mixedXY L q v i j * v j) - dX L q v i

/-- Canonical spray from the Euler--Lagrange equation for L=F²/2:
    y' = -2 G.  Strong convexity must supply invertibility of g. -/
def spray {n : ℕ} (L : LocalL n) (q v : Vec (Fin n)) : Vec (Fin n) :=
  fun i => (1/2 : ℝ) * ∑ j, ((gMatrix L q v)⁻¹) i j * elForce L q v j

def sprayComp {n : ℕ} (L : LocalL n) (i : Fin n) : LocalL n :=
  fun q v => spray L q v i

/-- R^i_j of the canonical spray, not an unconstrained curvature field. -/
def curvatureMatrix {n : ℕ} (L : LocalL n) (q v : Vec (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ := fun i j =>
  2*dX (sprayComp L i) q v j
  - (∑ k, v k * dX (fun p w => dY (sprayComp L i) p w j) q v k)
  + (∑ k, 2*spray L q v k * dY (fun p w => dY (sprayComp L i) p w j) q v k)
  - (∑ k, dY (sprayComp L i) q v k * dY (sprayComp L k) q v j)

def bilinear {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ)
    (u v : Vec (Fin n)) : ℝ :=
  ∑ i, ∑ j, g i j*u i*v j

def matrixAct {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Vec (Fin n)) : Vec (Fin n) := fun i => ∑ j, A i j*v j

/-- Scalar flag equation at fixed flagpole; all g-normal transverse
vectors are tested, not merely the Ricci trace. -/
def FlagEquation {n : ℕ} (L : LocalL n) (q v : Vec (Fin n))
    (κ : ℝ) : Prop :=
  ∀ u : Vec (Fin n), bilinear (gMatrix L q v) v u=0 →
    bilinear (gMatrix L q v) (matrixAct (curvatureMatrix L q v) u) u =
      κ*(2*L q v)*bilinear (gMatrix L q v) u u

/-- The atlas covers every sphere point. A chart-independent
curvature target cannot hold merely because there are no charts. -/
def HasAtlas {ι : Type*} [Fintype ι] (n : ℕ) : Prop :=
  ∀ x : Vec ι, OnSphere x →
    ∃ (C : SphereChart ι n) (q : Vec (Fin n)), q∈C.U ∧ C.X q=x

def ConstantFlag {ι : Type*} [Fintype ι] (n : ℕ)
    (F : SphereMetric ι) (κ : ℝ) : Prop :=
  HasAtlas (ι:=ι) n ∧
  ∀ (C : SphereChart ι n) (q v : Vec (Fin n)), q∈C.U → v≠0 →
    FlagEquation (chartEnergy F C) q v κ

def ScalarFlag {ι : Type*} [Fintype ι] (n : ℕ)
    (F : SphereMetric ι) : Prop :=
  HasAtlas (ι:=ι) n ∧
  ∀ (C : SphereChart ι n) (q v : Vec (Fin n)), q∈C.U → v≠0 →
    ∃ κ : ℝ, FlagEquation (chartEnergy F C) q v κ

/-- Smooth diffeomorphisms represented by ambient smooth extensions. -/
structure SphereDiffeomorphism (ι : Type*) [Fintype ι] where
  f : Vec ι → Vec ι
  inv : Vec ι → Vec ι
  smoothF : ContDiff ℝ ∞ f
  smoothInv : ContDiff ℝ ∞ inv
  intoSphere : ∀ x, OnSphere x → OnSphere (f x)
  invIntoSphere : ∀ x, OnSphere x → OnSphere (inv x)
  leftInverse : ∀ x, OnSphere x → inv (f x)=x
  rightInverse : ∀ x, OnSphere x → f (inv x)=x

def MetricIsometry {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (A : SphereDiffeomorphism ι) : Prop :=
  ∀ x y, OnSphere x → Tangent x y →
    F.F (A.f x) (fderiv ℝ A.f x y)=F.F x y

def Homogeneous {ι : Type*} [Fintype ι] (F : SphereMetric ι) : Prop :=
  ∀ x z, OnSphere x → OnSphere z →
    ∃ A : SphereDiffeomorphism ι, MetricIsometry F A ∧ A.f x=z

/-- Pullback function, without assuming proof of its inherited
regularity. This is enough to state the exact support equality. -/
def pullbackNorm {ι : Type*} [Fintype ι] (F : SphereMetric ι)
    (A : SphereDiffeomorphism ι) : Vec ι → Vec ι → ℝ :=
  fun x y => F.F (A.f x) (fderiv ℝ A.f x y)

def ambientAct {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (x : Vec ι) : Vec ι :=
  fun i => ∑ j, A i j*x j

def Skew {ι : Type*} (A : Matrix ι ι ℝ) : Prop := A.transpose= -A

def ConstantLength {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ℝ) : Prop :=
  A.transpose*A=(b^2) • (1 : Matrix ι ι ℝ)

def NavigationSupport {ι : Type*} [Fintype ι]
    (F : Vec ι → Vec ι → ℝ) (A : Matrix ι ι ℝ) : Prop :=
  ∀ x p, OnSphere x → Tangent x p →
    support F x p=roundLength p+dot p (ambientAct A x)

end
end HomogeneousRanders
