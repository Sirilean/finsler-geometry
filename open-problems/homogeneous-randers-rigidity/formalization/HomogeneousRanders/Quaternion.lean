import HomogeneousRanders.Algebra

/-!
# Explicit quaternionic calculations

Use four real coordinates rather than relying upon library-specific
quaternion APIs. This is the actual Hamilton quaternion algebra.
The geometric application is through its real Euclidean norm, not a
numerical test of a few examples.
-/
namespace HomogeneousRanders
set_option autoImplicit false

structure Q4 where
  r : ℝ
  i : ℝ
  j : ℝ
  k : ℝ

namespace Q4

def add (a b : Q4) : Q4 :=
  ⟨a.r+b.r,a.i+b.i,a.j+b.j,a.k+b.k⟩
def neg (a : Q4) : Q4 := ⟨-a.r,-a.i,-a.j,-a.k⟩
def sub (a b : Q4) : Q4 := add a (neg b)
def scale (x : ℝ) (a : Q4) : Q4 := ⟨x*a.r,x*a.i,x*a.j,x*a.k⟩
def one : Q4 := ⟨1,0,0,0⟩
def zero : Q4 := ⟨0,0,0,0⟩
def mul (a b : Q4) : Q4 :=
  ⟨a.r*b.r-a.i*b.i-a.j*b.j-a.k*b.k,
    a.r*b.i+a.i*b.r+a.j*b.k-a.k*b.j,
    a.r*b.j-a.i*b.k+a.j*b.r+a.k*b.i,
    a.r*b.k+a.i*b.j-a.j*b.i+a.k*b.r⟩
def conj (a : Q4) : Q4 := ⟨a.r,-a.i,-a.j,-a.k⟩
def ip (a b : Q4) : ℝ := a.r*b.r+a.i*b.i+a.j*b.j+a.k*b.k
def sqNorm (a : Q4) : ℝ := ip a a
def Imaginary (a : Q4) : Prop := a.r=0
def cross (a b : Q4) : Q4 :=
  ⟨0,a.j*b.k-a.k*b.j,a.k*b.i-a.i*b.k,a.i*b.j-a.j*b.i⟩

theorem extCoordinates {a b : Q4}
    (hr : a.r=b.r) (hi : a.i=b.i) (hj : a.j=b.j) (hk : a.k=b.k) : a=b := by
  cases a
  cases b
  simp_all

theorem mulAssoc (a b c : Q4) :
    mul (mul a b) c=mul a (mul b c) := by
  apply extCoordinates <;> simp [mul] <;> ring

theorem mulOne (a : Q4) : mul a one=a := by
  apply extCoordinates <;> simp [mul,one]

theorem oneMul (a : Q4) : mul one a=a := by
  apply extCoordinates <;> simp [mul,one]

theorem conjMul (a b : Q4) : conj (mul a b)=mul (conj b) (conj a) := by
  apply extCoordinates <;> simp [mul,conj] <;> ring

theorem conjConj (a : Q4) : conj (conj a)=a := by
  apply extCoordinates <;> simp [conj]

theorem sqNormNonneg (a : Q4) : 0≤sqNorm a := by
  unfold sqNorm ip
  nlinarith [sq_nonneg a.r,sq_nonneg a.i,sq_nonneg a.j,sq_nonneg a.k]

theorem sqNormMul (a b : Q4) : sqNorm (mul a b)=sqNorm a * sqNorm b := by
  simp [sqNorm,ip,mul]
  ring

theorem sqNormConj (a : Q4) : sqNorm (conj a)=sqNorm a := by
  simp [sqNorm,ip,conj]

theorem mulConj (a : Q4) :
    mul a (conj a)=scale (sqNorm a) one := by
  apply extCoordinates <;> simp [mul,conj,scale,sqNorm,ip,one] <;> ring

theorem conjMulSelf (a : Q4) :
    mul (conj a) a=scale (sqNorm a) one := by
  apply extCoordinates <;> simp [mul,conj,scale,sqNorm,ip,one] <;> ring

theorem rightMulInner (a b q : Q4) :
    ip (mul a q) (mul b q)=sqNorm q * ip a b := by
  simp [ip,mul,sqNorm]
  ring

theorem leftMulInner (a b q : Q4) :
    ip (mul q a) (mul q b)=sqNorm q * ip a b := by
  simp [ip,mul,sqNorm]
  ring

/-- The commutator of two imaginary quaternions is twice their cross product. -/
theorem commutatorCross (a b : Q4) :
    sub (mul a b) (mul b a)=scale 2 (cross a b) := by
  apply extCoordinates <;> simp [sub,add,neg,mul,scale,cross] <;> ring

/-- Conjugation by q, not necessarily unit, preserves the imaginary subspace. -/
theorem conjugateImaginary (q a : Q4) (ha : Imaginary a) :
    Imaginary (mul (mul (conj q) a) q) := by
  unfold Imaginary at ha ⊢
  simp [mul,conj,ha]
  ring

/-- The exact |q|^4 inner-product coefficient appearing in the mixed Gram. -/
theorem conjugateInner (q a b : Q4) :
    ip (mul (mul (conj q) a) q) (mul (mul (conj q) b) q)
       = (sqNorm q)^2 * ip a b := by
  rw [rightMulInner,leftMulInner,sqNormConj]
  ring

/-- The quaternionic commutator is tangent to every radial sphere. -/
theorem commutatorRadial (a b : Q4) :
    ip a (sub (mul a b) (mul b a))=0 := by
  simp [ip,sub,add,neg,mul]
  ring

end Q4
end HomogeneousRanders
