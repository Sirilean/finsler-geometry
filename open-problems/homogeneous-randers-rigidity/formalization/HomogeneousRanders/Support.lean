import HomogeneousRanders.Geometry

/-!
# Support functions and spherical inner products

Exact finite sums and order arguments. The Euclidean ball support
identity is reduced to its Cauchy--Schwarz upper bound and exhibited
maximizer; those are not assumptions of the final classification.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators

theorem dotAddRight {ι : Type*} [Fintype ι] (p u v : Vec ι) :
    dot p (u+v)=dot p u+dot p v := by
  simp only [dot,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem dotAddLeft {ι : Type*} [Fintype ι] (p u v : Vec ι) :
    dot (u+v) p=dot u p+dot v p := by
  simp only [dot,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem dotSmulRight {ι : Type*} [Fintype ι] (p u : Vec ι) (s : ℝ) :
    dot p (s • u)=s*dot p u := by
  simp only [dot,Pi.smul_apply,smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem dotComm {ι : Type*} [Fintype ι] (p u : Vec ι) :
    dot p u=dot u p := by
  simp only [dot]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem pairingSeparates {ι : Type*} [Fintype ι] (u v : Vec ι)
    (h : ∀ p : Vec ι, dot p u=dot p v) : u=v := by
  classical
  funext i
  specialize h (fun j => if j=i then 1 else 0)
  simpa [dot,ite_mul] using h

/-- Polarization recovers the center of a translated centrally symmetric
support function from its odd part. -/
theorem shiftedSupportUnique {ι : Type*} [Fintype ι] (w z : Vec ι)
    (h : ∀ p, roundLength p+dot p w=roundLength p+dot p z) :
    w=z := by
  apply pairingSeparates
  intro p
  linarith [h p]

/-- Suprema are not assumed attained: the following needs an actual
maximizer and an independently proved upper estimate. -/
theorem exactSupFromMax (S : Set ℝ) (s : ℝ)
    (hs : s∈S) (hu : ∀ z∈S, z≤s) :
    sSup S=s := by
  apply le_antisymm
  · exact csSup_le ⟨s,hs⟩ hu
  · exact le_csSup ⟨s,hu⟩ hs

/-- The translated-ball support calculation, with the explicit
maximizer and bound on the original centered ball.
This is a convex-analysis lemma, not a replacement for the
geometric premise that the unknown Finsler ball is translated. -/
theorem supportTranslate {ι : Type*} [Fintype ι]
    (B : Set (Vec ι)) (p w z : Vec ι) (s : ℝ)
    (hz : z∈B) (he : dot p z=s) (hu : ∀ y∈B, dot p y≤s) :
    sSup {r : ℝ | ∃ u∈B, r=dot p (u+w)} = s+dot p w := by
  apply exactSupFromMax
  · exact ⟨z,hz,by rw [dotAddRight,he]⟩
  · intro a ha
    rcases ha with ⟨u,huB,rfl⟩
    rw [dotAddRight]
    linarith [hu u huB]

/-- Constant length and the unit condition extend to all nonzero real
vectors only after homogeneity; this identity supplies the scalar part. -/
theorem normalizedSquaredLength (r u : ℝ) (hr : r ≠ 0)
    (h : u/r^2=1) : u=r^2 := by
  calc
    u=1*r^2 := (div_eq_iff (pow_ne_zero 2 hr)).mp h
    _=r^2 := one_mul _

end
end HomogeneousRanders
