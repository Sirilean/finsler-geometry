import HomogeneousRanders.ActualHomogeneousScalarNormalization

/-! The actual quaternionic support formula is a genuine skew
constant-length ambient wind. Coordinate relabeling preserves
support by exact correspondence of tangent unit balls. The matrix
of right multiplication by the imaginary quaternion has the
actual skew and AᵀA=b²I identities, not assumed as an action label. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Set Function

theorem actualReindexSupport {ι κ : Type*} [Fintype ι] [Fintype κ]
    (F : SphereMetric ι) (e : ι≃κ) (x p : Vec ι) :
    support (actualReindexedMetric F e).F (actualVecReindex e x) (actualVecReindex e p)=support F.F x p := by
  let A := actualVecReindex e
  unfold support
  congr 1
  ext a
  constructor
  · rintro ⟨v,hv,hF,ha⟩
    refine ⟨A.symm v,?_,?_,?_⟩
    · change dot x (A.symm v)=0
      have h := actualVecReindexDot e x (A.symm v)
      rw [A.apply_symm_apply] at h
      exact h ▸ hv
    · change F.F (A.symm (A x)) (A.symm v)≤1 at hF
      simpa using hF
    · rw [←actualVecReindexDot e p (A.symm v),A.apply_symm_apply]
      exact ha
  · rintro ⟨v,hv,hF,ha⟩
    refine ⟨A v,?_,?_,?_⟩
    · unfold Tangent at *;rwa [actualVecReindexDot]
    · change F.F (A.symm (A x)) (A.symm (A v))≤1
      simpa using hF
    · rw [actualVecReindexDot];exact ha

theorem actualMatrixFromLinearAction {n : ℕ} (K : Vec (Fin n)→ₗ[ℝ]Vec (Fin n)) :
    let A : Matrix (Fin n) (Fin n) ℝ:=fun i j=>K (localBasis j) i
    ∀ x,ambientAct A x=K x := by
  intro A x
  have hsum : (∑ j : Fin n,x j • localBasis j)=x := by
    funext i
    simp [localBasis,Pi.smul_apply,smul_eq_mul,mul_ite]
  funext i
  have hh := congrArg (fun v => K v i) hsum
  dsimp only at hh
  rw [map_sum,Finset.sum_apply] at hh
  rw [←hh]
  change (∑ j : Fin n,K (localBasis j) i*x j)=∑ j : Fin n,(K (x j • localBasis j)) i
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_smul]
  exact mul_comm _ _

theorem actualMatrixSkewFromAction {n : ℕ} (K : Vec (Fin n)→ₗ[ℝ]Vec (Fin n))
    (hSkew : ∀ x y,dot (K x) y= -dot x (K y)) :
    Skew (fun i j=>K (localBasis j) i : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  have h := hSkew (localBasis i) (localBasis j)
  simp [dot,localBasis,mul_ite,ite_mul,Finset.sum_ite_eq'] at h
  exact h

theorem actualMatrixLengthFromAction {n : ℕ} (K : Vec (Fin n)→ₗ[ℝ]Vec (Fin n)) (b : ℝ)
    (hNorm : ∀ x,dot (K x) (K x)=b^2*dot x x) :
    ConstantLength (fun i j=>K (localBasis j) i : Matrix (Fin n) (Fin n) ℝ) b := by
  have hPair : ∀ x y,dot (K x) (K y)=b^2*dot x y := by
    intro x y
    have h := hNorm (x+y)
    rw [map_add,dotAddLeft,dotAddRight,dotAddRight,dotAddLeft,dotAddRight,dotAddRight,
      hNorm x,hNorm y,dotSwapActual (K y) (K x),dotSwapActual y x] at h
    nlinarith
  ext i j
  have h := hPair (localBasis i) (localBasis j)
  change (∑ l : Fin n,K (localBasis i) l*K (localBasis j) l)=b^2*dot (localBasis i) (localBasis j) at h
  simpa [Matrix.mul_apply,Matrix.one_apply,dot,localBasis,Pi.smul_apply,smul_eq_mul,mul_ite,ite_mul,eq_comm] using h

theorem actualQuaternionicSupportNavigation {k n : ℕ}
    (e : QIndex k≃Fin n) (F : SphereMetric (QIndex k)) (w : Q4)
    (hw : Q4.Imaginary w) (hwN : Q4.sqNorm w<1)
    (hW : ∀ x p,OnSphere x→Tangent x p→
      support F.F x p=roundLength p+dot p (rightAct x w)) :
    ∃ (A : Matrix (Fin n) (Fin n) ℝ) (b : ℝ),
      Skew A ∧ ConstantLength A b ∧ 0≤b ∧ b<1 ∧
      NavigationSupport (actualReindexedMetric F e).F A := by
  let E := actualVecReindex e
  let K : Vec (Fin n)→ₗ[ℝ]Vec (Fin n) :=
    { toFun:=fun x=>E (rightAct (E.symm x) w)
      map_add':=by intro a b;rw [map_add,rightActAddActual,map_add]
      map_smul':=by intro r a;rw [map_smul,rightActScaleActual,map_smul];rfl }
  let A : Matrix (Fin n) (Fin n) ℝ:=fun i j=>K (localBasis j) i
  let b := Real.sqrt (Q4.sqNorm w)
  have hWn : 0≤Q4.sqNorm w := by unfold Q4.sqNorm Q4.ip;exact add_nonneg (add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)) (mul_self_nonneg _)
  have hb2 : b^2=Q4.sqNorm w := Real.sq_sqrt hWn
  have hb0 : 0≤b := Real.sqrt_nonneg _
  have hb1 : b<1 := by nlinarith
  have hAct := actualMatrixFromLinearAction K
  have hdot : ∀ x y,dot (E.symm x) (E.symm y)=dot x y := by
    intro x y
    have h := actualVecReindexDot e (E.symm x) (E.symm y)
    rw [E.apply_symm_apply,E.apply_symm_apply] at h
    exact h.symm
  have hSkew : ∀ x y,dot (K x) y= -dot x (K y) := by
    intro x y
    change dot (E (rightAct (E.symm x) w)) y= -dot x (E (rightAct (E.symm y) w))
    have h1 := actualVecReindexDot e (rightAct (E.symm x) w) (E.symm y)
    have h2 := actualVecReindexDot e (E.symm x) (rightAct (E.symm y) w)
    rw [E.apply_symm_apply] at h1 h2
    rw [h1,h2]
    exact rightActSkewActual _ _ w hw
  have hNorm : ∀ x,dot (K x) (K x)=b^2*dot x x := by
    intro x
    change dot (E (rightAct (E.symm x) w)) (E (rightAct (E.symm x) w))=_
    rw [actualVecReindexDot,realRightActionNorm,hdot,hb2]
    ring
  refine ⟨A,b,actualMatrixSkewFromAction K hSkew,actualMatrixLengthFromAction K b hNorm,hb0,hb1,?_⟩
  intro x p hx hp
  have hx' : OnSphere (E.symm x) := by unfold OnSphere;rwa [hdot]
  have hp' : Tangent (E.symm x) (E.symm p) := by unfold Tangent;rwa [hdot]
  have h := actualReindexSupport F e (E.symm x) (E.symm p)
  rw [E.apply_symm_apply,E.apply_symm_apply,hW _ _ hx' hp'] at h
  rw [hAct]
  change support (actualReindexedMetric F e).F x p=roundLength p+dot p (E (rightAct (E.symm x) w))
  rw [←show E (E.symm p)=p from E.apply_symm_apply p,actualVecReindexDot]
  simpa [roundLength,hdot, E.symm_apply_apply] using h

end
end HomogeneousRanders
