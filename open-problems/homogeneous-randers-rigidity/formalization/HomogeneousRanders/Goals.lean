import HomogeneousRanders.Geometry
import HomogeneousRanders.MixedHessian
import HomogeneousRanders.Clifford

/-!
# Paper theorem statements and unresolved geometric dependency graph

A declaration ending in Goal is a proposition, not a proof of that
proposition. This source intentionally supplies no artificial witnesses
for the hard geometric stages. Curvature is computed by the canonical
spray in Geometry.lean. Every hypothesis in these main statements is
present in the mathematical paper.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open scoped BigOperators

abbrev QVec (k : ℕ) := Fin k → Q4
abbrev QMat (k : ℕ) := Fin k → Fin k → Q4
abbrev QIndex (k : ℕ) := Fin k × Fin 4

def qSum {k : ℕ} (f : Fin k → Q4) : Q4 :=
  ⟨∑ i, (f i).r, ∑ i, (f i).i, ∑ i, (f i).j, ∑ i, (f i).k⟩

def qAct {k : ℕ} (A : QMat k) (x : QVec k) : QVec k :=
  fun i => qSum (fun j => Q4.mul (A i j) (x j))

def qHerm {k : ℕ} (x y : QVec k) : Q4 :=
  qSum (fun i => Q4.mul (Q4.conj (x i)) (y i))

/-- Quaternionic-linear transformations preserving the Hermitian form. -/
def IsSp {k : ℕ} (A : QMat k) : Prop :=
  ∀ x y, qHerm (qAct A x) (qAct A y)=qHerm x y

def fromReal {k : ℕ} (x : Vec (QIndex k)) : QVec k :=
  fun i => ⟨x (i,0),x (i,1),x (i,2),x (i,3)⟩

def toReal {k : ℕ} (x : QVec k) : Vec (QIndex k) :=
  fun ij => if ij.2.val=0 then (x ij.1).r
    else if ij.2.val=1 then (x ij.1).i
    else if ij.2.val=2 then (x ij.1).j else (x ij.1).k

def spAct {k : ℕ} (A : QMat k) (x : Vec (QIndex k)) : Vec (QIndex k) :=
  toReal (qAct A (fromReal x))

def rightAct {k : ℕ} (x : Vec (QIndex k)) (w : Q4) : Vec (QIndex k) :=
  toReal (fun i => Q4.mul (fromReal x i) w)

def SpInvariant {k : ℕ} (F : SphereMetric (QIndex k)) : Prop :=
  ∀ (A : QMat k), IsSp A → ∀ x y, OnSphere x → Tangent x y →
    F.F (spAct A x) (spAct A y)=F.F x y

/-- Exact support-function conclusion, including uniqueness of w. -/
def QuaternionicConclusion {k : ℕ} (F : SphereMetric (QIndex k)) : Prop :=
  ∃! w : Q4, Q4.Imaginary w ∧ Q4.sqNorm w<1 ∧
    ∀ x p, OnSphere x → Tangent x p →
      support F.F x p=roundLength p+dot p (rightAct x w)

/-- Theorem 1 (constant curvature 1), in the original coordinates.
The full isometry-group statement is additionally recorded below. -/
def QuaternionicRigidityGoal : Prop :=
  ∀ k : ℕ, 1≤k → ∀ F : SphereMetric (QIndex k),
    SpInvariant F → ConstantFlag (4*k-1) F 1 →
    QuaternionicConclusion F

/-- Scalar version after normalization. The scaled support relation
uses scaling F by s>0, hence support(F') = support(F)/s. -/
def QuaternionicScalarGoal : Prop :=
  ∀ k : ℕ, 1≤k → ∀ F : SphereMetric (QIndex k),
    SpInvariant F → ScalarFlag (4*k-1) F →
    ∃ s : ℝ, 0<s ∧ ConstantFlag (4*k-1) F (s^2) ∧
      ∃ w : Q4, Q4.Imaginary w ∧ Q4.sqNorm w<1 ∧
        ∀ x p, OnSphere x → Tangent x p →
          support F.F x p=s*(roundLength p+dot p (rightAct x w))

/-- Full sphere classification up to a smooth sphere coordinate change. -/
def ConstantClassificationGoal : Prop :=
  ∀ m : ℕ, 1<m → ∀ F : SphereMetric (Fin (m+1)),
    Homogeneous F → ConstantFlag m F 1 →
    ∃ (φ : SphereDiffeomorphism (Fin (m+1)))
      (A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) (b : ℝ),
      Skew A ∧ ConstantLength A b ∧ 0≤b ∧ b<1 ∧
        NavigationSupport (pullbackNorm F φ) A

/-- Theorem 3: positivity and constancy follow, not hypotheses. -/
def ScalarClassificationGoal : Prop :=
  ∀ m : ℕ, 1<m → ∀ F : SphereMetric (Fin (m+1)),
    Homogeneous F → ScalarFlag m F →
    ∃ (s : ℝ) (φ : SphereDiffeomorphism (Fin (m+1)))
      (A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) (b : ℝ),
      0<s ∧ ConstantFlag m F (s^2) ∧ Skew A ∧
      ConstantLength A b ∧ 0≤b ∧ b<1 ∧
        (∀ x p, OnSphere x → Tangent x p →
          support (pullbackNorm F φ) x p =
            s*(roundLength p+dot p (ambientAct A x)))

/-- Converse navigation direction. -/
def NavigationConverseGoal : Prop :=
  ∀ m : ℕ, 1<m → ∀ F : SphereMetric (Fin (m+1)),
    ∀ (A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) (b : ℝ),
      Skew A → ConstantLength A b → 0≤b → b<1 →
      NavigationSupport F.F A → Homogeneous F ∧ ConstantFlag m F 1

/-- Ambient orthogonality, not simply unit-length preservation of one vector. -/
def Orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) : Prop :=
  U.transpose*U=1 ∧ U*U.transpose=1

/-- Exact full-isometry result: the sphere isometry is the restriction
of an orthogonal matrix centralizing the skew wind. -/
def FullIsometryCentralizerGoal : Prop :=
  ∀ m : ℕ, 1<m → ∀ F : SphereMetric (Fin (m+1)),
    ∀ (A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) (b : ℝ),
      Skew A → ConstantLength A b → 0≤b → b<1 →
      NavigationSupport F.F A →
      ∀ φ : SphereDiffeomorphism (Fin (m+1)),
        MetricIsometry F φ ↔
        ∃ U : Matrix (Fin (m+1)) (Fin (m+1)) ℝ,
          Orthogonal U ∧ U*A=A*U ∧
          ∀ x, OnSphere x → φ.f x=ambientAct U x

/-- Actual local geodesic equation, not a stipulated endpoint map. -/
def UnitGeodesic {ι : Type*} [Fintype ι] (n : ℕ)
    (F : SphereMetric ι) (γ : ℝ → Vec ι) : Prop :=
  ContDiff ℝ ∞ γ ∧
  (∀ t, OnSphere (γ t) ∧ Tangent (γ t) (deriv γ t) ∧
       F.F (γ t) (deriv γ t)=1) ∧
  (∀ (C : SphereChart ι n) (t : ℝ), γ t∈C.X '' C.U →
    let q := fun r => C.Y (γ r)
    deriv (deriv q) t = (-2:ℝ) • spray (chartEnergy F C) (q t) (deriv q t))

/-- Intrinsic normal Jacobi field expressed by linearizing the actual
coordinate spray along γ. -/
def NormalJacobi {ι : Type*} [Fintype ι] (n : ℕ)
    (F : SphereMetric ι) (γ J : ℝ → Vec ι) : Prop :=
  ContDiff ℝ ∞ J ∧
  (∀ t, Tangent (γ t) (J t) ∧
      fibreHessian F.F (γ t) (deriv γ t) (deriv γ t) (J t)=0) ∧
  (∀ (C : SphereChart ι n) (t : ℝ), γ t∈C.X '' C.U →
    let q := fun r => C.Y (γ r)
    let j := fun r => fderiv ℝ C.Y (γ r) (J r)
    let L := chartEnergy F C
    deriv (deriv j) t =
      (-2:ℝ) •
       (fderiv ℝ (fun p => spray L p (deriv q t)) (q t) (j t)
       +fderiv ℝ (spray L (q t)) (deriv q t) (deriv j t)))

def ConjugateAt {ι : Type*} [Fintype ι] (n : ℕ)
    (F : SphereMetric ι) (γ : ℝ → Vec ι) (T : ℝ) : Prop :=
  ∃ J : ℝ → Vec ι, NormalJacobi n F γ J ∧
    J 0=0 ∧ J T=0 ∧ deriv J 0≠0

def FirstConjugateAt {ι : Type*} [Fintype ι] (n : ℕ)
    (F : SphereMetric ι) (γ : ℝ → Vec ι) (T : ℝ) : Prop :=
  0<T ∧ ConjugateAt n F γ T ∧
    ∀ t, 0<t → t<T → ¬ ConjugateAt n F γ t

/-- Common-time lemma specialized to the actual sphere (all directions)
and complete realization of each unit initial direction. -/
def CommonFirstTimeGoal : Prop :=
  ∀ n : ℕ, 3≤n → ∀ F : SphereMetric (Fin (n+1)),
    ScalarFlag n F →
    ∀ x, OnSphere x → ∃ T : ℝ, ∃ z : Vec (Fin (n+1)),
      0<T ∧ OnSphere z ∧ z≠x ∧
      (∀ y, Tangent x y → F.F x y=1 →
        ∃ γ, UnitGeodesic n F γ ∧ γ 0=x ∧ deriv γ 0=y) ∧
      (∀ γ, UnitGeodesic n F γ → γ 0=x →
        FirstConjugateAt n F γ T ∧ γ T=z ∧
        ∀ t, 0<t → t≤T → γ t≠x)

/-- Constant-curvature variant also holds for dimension two. -/
def ConstantFirstTimeGoal : Prop :=
  ∀ n : ℕ, 1<n → ∀ F : SphereMetric (Fin (n+1)),
    ConstantFlag n F 1 →
    ∀ x, OnSphere x → ∃ z : Vec (Fin (n+1)), OnSphere z ∧ z≠x ∧
      ∀ γ, UnitGeodesic n F γ → γ 0=x →
        FirstConjugateAt n F γ Real.pi ∧ γ Real.pi=z ∧
        ∀ t, 0<t → t≤Real.pi → γ t≠x

/-- The dual Legendre velocity is stated using the differential of
the actual support function and a tangent vector, rather than
postulated in the curvature equation. -/
def DualVelocity {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x p y : Vec ι) : Prop :=
  Tangent x y ∧ F.F x y=1 ∧
    ∀ z, Tangent x z →
       fderiv ℝ (support F.F x) p z=dot y z

def QuaternionicMixedParameters {k : ℕ}
    (x n e : Vec (QIndex k)) (v : Q4) : Prop :=
  OnSphere x ∧ Tangent x n ∧ dot n n=1 ∧
  v=qHerm (fromReal x) (fromReal n) ∧
  Q4.Imaginary v ∧ Q4.sqNorm v<1 ∧
  qHerm (fromReal x) (fromReal e)=Q4.zero ∧ dot e e=1 ∧
  n=rightAct x v + Real.sqrt (1-Q4.sqNorm v) • e

/-- Flags at the actual mixed quaternionic direction and the three
isotropy directions e ξ. Predicate is intrinsic coordinate curvature. -/
def MixedFlagValue {k : ℕ}
    (F : SphereMetric (QIndex k)) (x n e : Vec (QIndex k))
    (ξ : Q4) (K : ℝ) : Prop :=
  Q4.Imaginary ξ ∧ Q4.sqNorm ξ=1 ∧
  ∃ y, DualVelocity F x n y ∧
  ∃ (C : SphereChart (QIndex k) (4*k-1))
    (q v u : Vec (Fin (4*k-1))),
    q∈C.U ∧ C.X q=x ∧ fderiv ℝ C.X q v=y ∧
    fderiv ℝ C.X q u=rightAct e ξ ∧
    bilinear (gMatrix (chartEnergy F C) q v) v u=0 ∧
    bilinear (gMatrix (chartEnergy F C) q v)
      (matrixAct (curvatureMatrix (chartEnergy F C) q v) u) u =
      K * bilinear (gMatrix (chartEnergy F C) q v) u u

/-- Proposition 9 exact mixed-flag rigidity upper-level statement.
No whole-curvature assumption or preset radiality is inserted. -/
def MixedFlagRigidityGoal : Prop :=
  ∀ k : ℕ, 2≤k → ∀ F : SphereMetric (QIndex k),
    SpInvariant F →
    (∀ x n e v, QuaternionicMixedParameters x n e v →
      ∃ K, ∀ ξ, Q4.Imaginary ξ → Q4.sqNorm ξ=1 →
        MixedFlagValue F x n e ξ K) →
    ∃ (a τ : ℝ) (w : Q4), 0<a ∧ 0<a+τ ∧
      Q4.Imaginary w ∧ Q4.sqNorm w<a+τ ∧
      ∀ x p, OnSphere x → Tangent x p →
        support F.F x p =
        Real.sqrt (a*dot p p+τ*Q4.sqNorm (qHerm (fromReal x) (fromReal p)))
          +dot p (rightAct x w)

/-- If all tested flag curvatures are one, obtain the unsquashed support. -/
def MixedFlagUnitGoal : Prop :=
  ∀ k : ℕ, 2≤k → ∀ F : SphereMetric (QIndex k), SpInvariant F →
    (∀ x n e v, QuaternionicMixedParameters x n e v →
      ∀ ξ, Q4.Imaginary ξ → Q4.sqNorm ξ=1 →
        MixedFlagValue F x n e ξ 1) →
    QuaternionicConclusion F

/-- Isometric normalized navigation models have the same speed parameter. -/
def NavigationParameterUniqueGoal : Prop :=
  ∀ m : ℕ, 1<m → ∀ F : SphereMetric (Fin (m+1)),
    ∀ φ ψ : SphereDiffeomorphism (Fin (m+1)),
    ∀ A B : Matrix (Fin (m+1)) (Fin (m+1)) ℝ, ∀ b d : ℝ,
      Skew A → ConstantLength A b → 0≤b → b<1 →
      Skew B → ConstantLength B d → 0≤d → d<1 →
      NavigationSupport (pullbackNorm F φ) A →
      NavigationSupport (pullbackNorm F ψ) B → b=d

/-- Orthogonal complex structures are conjugate; used in the converse
parameter classification. -/
def OrthogonalComplexConjugacyGoal : Prop :=
  ∀ n : ℕ, ∀ J K : Matrix (Fin n) (Fin n) ℝ,
    Skew J → Skew K → J*J= -1 → K*K= -1 →
    ∃ U : Matrix (Fin n) (Fin n) ℝ, Orthogonal U ∧ U*J=K*U

/-- A real orthogonal complex structure requires even dimension. -/
def OrthogonalComplexEvenGoal : Prop :=
  ∀ n : ℕ, ∀ J : Matrix (Fin n) (Fin n) ℝ,
    Skew J → J*J= -1 → Even n

end
end HomogeneousRanders
