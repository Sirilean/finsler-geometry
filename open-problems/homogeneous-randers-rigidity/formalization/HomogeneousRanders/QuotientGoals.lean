import HomogeneousRanders.Goals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Quotient and trace criterion statements

These are pending propositions, not theorem proofs. The CW predicate
uses the forward path distance of the actual norm; the round-specific
algebra uses the actual dot product. The lifting and contact-volume
identification steps are tracked in the proof map.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open MeasureTheory

/-- Piecewise C¹ curves on the sphere, with a finite partition. -/
structure PiecewiseCurve {ι : Type*} [Fintype ι] (x y : Vec ι) where
  γ : ℝ → Vec ι
  start : γ 0=x
  finish : γ 1=y
  staysOnSphere : ∀ t∈Set.Icc (0:ℝ) 1, OnSphere (γ t)
  continuous : ContinuousOn γ (Set.Icc (0:ℝ) 1)
  partitionCount : ℕ
  partition : Fin (partitionCount+2) → ℝ
  partitionStart : partition 0=0
  partitionEnd : partition (Fin.last (partitionCount+1))=1
  partitionStrict : StrictMono partition
  differentiablePieces : ∀ i : Fin (partitionCount+1),
    ContDiffOn ℝ 1 γ (Set.Icc (partition i.castSucc) (partition i.succ))

def curveLength {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) {x y : Vec ι} (p : PiecewiseCurve x y) : ℝ :=
  ∫ t in (0:ℝ)..1, F.F (p.γ t) (deriv p.γ t)

def forwardDistance {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x y : Vec ι) : ℝ :=
  sInf {s : ℝ | ∃ p : PiecewiseCurve x y, s=curveLength F p}

/-- The simultaneous condition on each element and its inverse is encoded
by subgroup closure, essential in the nonreversible case. -/
def MatrixSubgroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Γ : Set (Matrix ι ι ℝ)) : Prop :=
  1∈Γ ∧ (∀ A∈Γ, Orthogonal A) ∧
    (∀ A∈Γ, A.transpose∈Γ) ∧ (∀ A∈Γ, ∀ B∈Γ,A*B∈Γ)

def MatrixGroupIsometric {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (Γ : Set (Matrix ι ι ℝ)) : Prop :=
  ∀ A∈Γ, ∀ x y, OnSphere x → Tangent x y →
    F.F (ambientAct A x) (ambientAct A y)=F.F x y

def MatrixCW {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (A : Matrix ι ι ℝ) : Prop :=
  ∃ d : ℝ, ∀ x, OnSphere x →
    forwardDistance F x (ambientAct A x)=d

def CentralizerTransitive {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : SphereMetric ι) (Γ : Set (Matrix ι ι ℝ)) : Prop :=
  ∀ x y, OnSphere x → OnSphere y →
    ∃ U : Matrix ι ι ℝ, Orthogonal U ∧
      (∀ A∈Γ,U*A=A*U) ∧ ambientAct U x=y ∧
      (∀ z v, OnSphere z → Tangent z v →
        F.F (ambientAct U z) (ambientAct U v)=F.F z v)

/-- Exact CW/centralizer criterion on the classified sphere.
Identification of homogeneous quotients with the transitive lifted
centralizer needs independent covering theory. -/
def CWCentralizerGoal : Prop :=
  ∀ n : ℕ, 1<n → ∀ F : SphereMetric (Fin (n+1)),
    Homogeneous F → ConstantFlag n F 1 →
    ∀ Γ : Set (Matrix (Fin (n+1)) (Fin (n+1)) ℝ),
      MatrixSubgroup Γ → Set.Finite Γ → MatrixGroupIsometric F Γ →
      (∀ A∈Γ, A≠1 → ∀ x, OnSphere x → ambientAct A x≠x) →
      ((∀ A∈Γ, MatrixCW F A) ↔ CentralizerTransitive F Γ)

/-- Scalar unitary subgroup when wind is nonzero. -/
def NonzeroWindCWGoal : Prop :=
  ∀ n : ℕ, 1<n → ∀ F : SphereMetric (Fin (n+1)),
    ∀ (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (b : ℝ),
      Skew A → ConstantLength A b → 0<b → b<1 →
      NavigationSupport F.F A →
      ∀ Γ : Set (Matrix (Fin (n+1)) (Fin (n+1)) ℝ),
        MatrixSubgroup Γ → MatrixGroupIsometric F Γ →
        (∀ U∈Γ, MatrixCW F U) →
        ∀ U∈Γ, ∃ u v : ℝ, u^2+v^2=1 ∧
          U=u • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)+(v/b) • A

/-- CW group property for the round sphere, expressed by constant real
inner products. The resulting real/complex/quaternionic algebras are
embedded by 1,J,K,J*K with the respective relations. -/
def RoundCWAlgebraGoal : Prop :=
  ∀ n : ℕ, 1<n →
    ∀ Γ : Set (Matrix (Fin (n+1)) (Fin (n+1)) ℝ),
      MatrixSubgroup Γ →
      (∀ U∈Γ, ∃ s : ℝ, ∀ x, OnSphere x → dot x (ambientAct U x)=s) →
      (∀ U∈Γ, U=1 ∨ U= -1) ∨
      (∃ J : Matrix (Fin (n+1)) (Fin (n+1)) ℝ,
        Skew J ∧ J*J= -1 ∧
        ∀ U∈Γ, ∃ a b : ℝ, a^2+b^2=1 ∧ U=a • 1+b • J) ∨
      (∃ J K : Matrix (Fin (n+1)) (Fin (n+1)) ℝ,
        Skew J ∧ Skew K ∧ J*J= -1 ∧ K*K= -1 ∧ J*K= -(K*J) ∧
        ∀ U∈Γ, ∃ a b c d : ℝ, a^2+b^2+c^2+d^2=1 ∧
          U=a • 1+b • J+c • K+d • (J*K))

/-- The raw trace of the canonical spray curvature in a chart. -/
def RicciTrace {n : ℕ} (L : LocalL n) (q v : Vec (Fin n)) : ℝ :=
  ∑ i, curvatureMatrix L q v i i

/-- State space of tangent unit vectors using actual F, not round
normalization. Canonical contact volume construction is still pending. -/
abbrev UnitTangent {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) : Type _ :=
  {z : Vec ι × Vec ι // OnSphere z.1 ∧ Tangent z.1 z.2 ∧ F.F z.1 z.2=1}

/-- Coordinate-independent Ricci trace existence and equality is an
actual proof obligation, before constructing the invariant integrand. -/
def RicciWellDefinedGoal : Prop :=
  ∀ n : ℕ, 1<n → ∀ F : SphereMetric (Fin (n+1)),
    ∀ C D : SphereChart (Fin (n+1)) n,
      ∀ q v r w, q∈C.U → r∈D.U → C.X q=D.X r →
        fderiv ℝ C.X q v=fderiv ℝ D.X r w →
        RicciTrace (chartEnergy F C) q v=RicciTrace (chartEnergy F D) r w

/-- Coordinate Ricci trace extracted through actual smooth sphere charts.
The singleton property of the set is the separate RicciWellDefinedGoal,
and nonemptiness must come from the atlas and its tangent isomorphism. -/
def stateRicci {n : ℕ} (F : SphereMetric (Fin (n+1)))
    (z : UnitTangent F) : ℝ :=
  sSup {r : ℝ |
    ∃ (C : SphereChart (Fin (n+1)) n) (q v : Vec (Fin n)),
      q∈C.U ∧ C.X q=z.val.1 ∧
      fderiv ℝ C.X q v=z.val.2 ∧ r=RicciTrace (chartEnergy F C) q v}

/-- A realization of actual geodesic flow on the F-unit tangent bundle.
This is raw dynamical data plus the actual Euler--Lagrange geodesic
equation; no preservation or curvature conclusion is a field. -/
structure UnitFlow (n : ℕ) (F : SphereMetric (Fin (n+1))) where
  flow : ℝ → UnitTangent F → UnitTangent F
  initial : ∀ z, flow 0 z=z
  groupLaw : ∀ s t z, flow (s+t) z=flow s (flow t z)
  actualGeodesic : ∀ z, UnitGeodesic n F (fun t => (flow t z).val.1)
  actualVelocity : ∀ z t, deriv (fun r => (flow r z).val.1) t=(flow t z).val.2

/-- The trace estimate is valid for any full-support invariant
probability measure, in particular the actual normalized contact
volume once its construction and invariance are proved.
The first endpoint and absence of earlier conjugacy are explicit.
Neither Einstein nor the averaged trace forces these prerequisites. -/
def LiouvilleTraceCriterionGoal : Prop :=
  ∀ n : ℕ, 1<n → ∀ F : SphereMetric (Fin (n+1)),
    ∀ (fl : UnitFlow n F) (Ψ : SphereDiffeomorphism (Fin (n+1)))
       (μ : Measure (UnitTangent F)),
      μ Set.univ=1 →
      (∀ U : Set (UnitTangent F), IsOpen U → U.Nonempty → μ U≠0) →
      (∀ t, MeasurePreserving (fl.flow t) μ μ) →
      Integrable (stateRicci F) μ →
      (∀ z, (fl.flow Real.pi z).val.1=Ψ.f z.val.1) →
      (∀ z t, 0<t → t<Real.pi →
        ¬ ConjugateAt n F (fun r => (fl.flow r z).val.1) t) →
      (∫ z, stateRicci F z ∂μ)≤((n-1:ℕ):ℝ) ∧
        ((∫ z, stateRicci F z ∂μ)=((n-1:ℕ):ℝ) ↔ ConstantFlag n F 1)

end
end HomogeneousRanders
