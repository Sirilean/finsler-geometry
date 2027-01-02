import HomogeneousRanders.ActualSU2InitialNormalCoefficients

/-! Constructive positive 2×2 initial Gram factorization.
The Cholesky parameters are explicit square roots/divisions.
Transport the actual derivative coefficient matrix by this
factor, preserving its Wronskian and determinant polynomial. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

theorem positiveGramCholesky (m n p : ℝ) (hm : 0<m) (hdet : 0<m*p-n^2) :
    ∃ r s t : ℝ, 0<r ∧ 0<t ∧ r^2=m ∧ r*s=n ∧ s^2+t^2=p := by
  let r := Real.sqrt m
  let s := n/r
  have hr : 0<r := Real.sqrt_pos.mpr hm
  have hr2 : r^2=m := Real.sq_sqrt hm.le
  have hs : r*s=n := by unfold s;field_simp [ne_of_gt hr]
  have hpos : 0<p-s^2 := by
    have hss : m*s^2=n^2 := by rw [←hr2,←mul_pow,hs]
    apply (mul_pos_iff_of_pos_left hm).mp
    nlinarith
  let t := Real.sqrt (p-s^2)
  have ht : 0<t := Real.sqrt_pos.mpr hpos
  have ht2 : t^2=p-s^2 := Real.sq_sqrt hpos.le
  exact ⟨r,s,t,hr,ht,hr2,hs,by linarith⟩

theorem conjugatedInitialJacobiCoefficients (r s t a b c d : ℝ) (hr : 0<r) (ht : 0<t) :
    ∃ A B C D : ℝ,
      A*r=r*a+s*c ∧ C*r=t*c ∧
      A*s+B*t=r*b+s*d ∧ C*s+D*t=t*d := by
  let A := (r*a+s*c)/r
  let C := t*c/r
  let B := (r*b+s*d-A*s)/t
  let D := (t*d-C*s)/t
  refine ⟨A,B,C,D,?_,?_,?_,?_⟩ <;> dsimp only [A,B,C,D] <;>
    field_simp [ne_of_gt hr,ne_of_gt ht] <;> ring

theorem initialJacobiWronskianCholesky (m n p r s t a b c d A B C D : ℝ)
    (hm : r^2=m) (hn : r*s=n) (hp : s^2+t^2=p)
    (hA : A*r=r*a+s*c) (hC : C*r=t*c)
    (hB : A*s+B*t=r*b+s*d) (hD : C*s+D*t=t*d) :
    a*n+c*p-b*m-d*n=(C-B)*(r*t) := by
  have _ := hD.symm
  rw [←hm,←hn,←hp]
  calc
    _ = (r*a+s*c)*s+(t*c)*t-r*(r*b+s*d) := by ring
    _ = (A*r)*s+(C*r)*t-r*(A*s+B*t) := by rw [hA,hC,hB]
    _ = _ := by ring

theorem jacobiGramCholeskyDeterminant (r s t A B C D f g : ℝ) :
    let p := (f+g*A)*r
    let q := (f+g*A)*s+g*B*t
    let u := g*C*r
    let v := g*C*s+(f+g*D)*t
    (p^2+u^2)*(q^2+v^2)-(p*q+u*v)^2=
      ((r*t)*((f+g*A)*(f+g*D)-(g*B)*(g*C)))^2 := by
  dsimp only
  ring

theorem jacobiGramCholeskyEntryFormula (m n p r s t a b c d A B C D f g : ℝ)
    (hm : r^2=m) (hn : r*s=n) (hp : s^2+t^2=p)
    (hA : A*r=r*a+s*c) (hC : C*r=t*c)
    (hB : A*s+B*t=r*b+s*d) (hD : C*s+D*t=t*d) :
    let U := (f+g*A)*r
    let W := (f+g*A)*s+g*B*t
    let V := g*C*r
    let X := g*C*s+(f+g*D)*t
    U^2+V^2=(f+g*a)^2*m+2*(f+g*a)*(g*c)*n+(g*c)^2*p ∧
    W^2+X^2=(g*b)^2*m+2*(g*b)*(f+g*d)*n+(f+g*d)^2*p ∧
    U*W+V*X=(f+g*a)*(g*b)*m+
       ((f+g*a)*(f+g*d)+(g*c)*(g*b))*n+(g*c)*(f+g*d)*p := by
  dsimp only
  have hU : (f+g*A)*r=r*(f+g*a)+s*(g*c) := by
    linear_combination g*hA
  have hV : g*C*r=t*(g*c) := by linear_combination g*hC
  have hW : (f+g*A)*s+g*B*t=r*(g*b)+s*(f+g*d) := by linear_combination g*hB
  have hX : g*C*s+(f+g*D)*t=t*(f+g*d) := by linear_combination g*hD
  rw [hU,hV,hW,hX,←hm,←hn,←hp]
  refine ⟨?_,?_,?_⟩ <;> ring

end
end HomogeneousRanders
