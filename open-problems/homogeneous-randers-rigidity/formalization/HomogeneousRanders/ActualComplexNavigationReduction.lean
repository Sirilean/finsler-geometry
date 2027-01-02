import HomogeneousRanders.ActualComplexRigidity
import HomogeneousRanders.ActualQuaternionicNavigationMatrix
import HomogeneousRanders.ActualNavigationConverseGoal

/-! Connect the actual complex standard-action proof to precisely
the same skew, constant-length matrix navigation model as the
quaternionic branch. Scalar flag normalization is derived from
the actual homogeneous geometry, not added as a hypothesis. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

theorem actualComplexSupportNavigation {l n : ℕ}
    (e : CIndex l≃Fin n) (F : SphereMetric (CIndex l)) (b : ℝ)
    (hb : |b|<1)
    (hW : ∀ x p,OnSphere x→Tangent x p→
      support F.F x p=roundLength p+dot p (b • cVertical x)) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ,
      Skew A ∧ ConstantLength A |b| ∧ NavigationSupport (actualReindexedMetric F e).F A := by
  have _bound := hb
  let E := actualVecReindex e
  let K : Vec (Fin n)→ₗ[ℝ]Vec (Fin n) :=
    { toFun:=fun x=>E (b • cVertical (E.symm x))
      map_add':=by intro x y;rw [map_add,cVertical_add,smul_add,map_add]
      map_smul':=by intro r x;rw [E.symm.map_smul,cVertical_smul,smul_comm b r,map_smul];rfl }
  let A : Matrix (Fin n) (Fin n) ℝ:=fun i j=>K (localBasis j) i
  have hAct := actualMatrixFromLinearAction K
  have hdot : ∀ x y,dot (E.symm x) (E.symm y)=dot x y := by
    intro x y
    have h := actualVecReindexDot e (E.symm x) (E.symm y)
    rw [E.apply_symm_apply,E.apply_symm_apply] at h
    exact h.symm
  have hSkew : ∀ x y,dot (K x) y= -dot x (K y) := by
    intro x y
    change dot (E (b • cVertical (E.symm x))) y= -dot x (E (b • cVertical (E.symm y)))
    have h1 := actualVecReindexDot e (b • cVertical (E.symm x)) (E.symm y)
    have h2 := actualVecReindexDot e (E.symm x) (b • cVertical (E.symm y))
    rw [E.apply_symm_apply] at h1 h2
    rw [h1,h2,dotSmulLeft,dotSmulRight,cVertical_skew]
    ring
  have hNorm : ∀ x,dot (K x) (K x)=|b|^2*dot x x := by
    intro x
    change dot (E (b • cVertical (E.symm x))) (E (b • cVertical (E.symm x)))=_
    rw [actualVecReindexDot,dotSmulLeft,dotSmulRight,cVertical_preserves_dot,hdot,sq_abs]
    ring
  refine ⟨A,actualMatrixSkewFromAction K hSkew,actualMatrixLengthFromAction K |b| hNorm,?_⟩
  intro x p hx hp
  have hx' : OnSphere (E.symm x) := by unfold OnSphere;rwa [hdot]
  have hp' : Tangent (E.symm x) (E.symm p) := by unfold Tangent;rwa [hdot]
  have h := actualReindexSupport F e (E.symm x) (E.symm p)
  rw [E.apply_symm_apply,E.apply_symm_apply,hW _ _ hx' hp'] at h
  rw [hAct]
  change support (actualReindexedMetric F e).F x p=roundLength p+dot p (E (b • cVertical (E.symm x)))
  rw [←show E (E.symm p)=p from E.apply_symm_apply p,actualVecReindexDot]
  simpa [roundLength,hdot,E.symm_apply_apply] using h

theorem actualComplexConstantNavigation {l : ℕ}
    (hl : 2≤l) (special : Bool) (hls : special=true→3≤l)
    (F : SphereMetric (CIndex l)) (hF : ComplexStandardInvariant special F)
    (hK : ConstantFlag (2*l-1) F 1)
    (e : CIndex l≃Fin ((2*l-1)+1)) :
    ∃ (A : Matrix (Fin ((2*l-1)+1)) (Fin ((2*l-1)+1)) ℝ) (b : ℝ),
      Skew A ∧ ConstantLength A b ∧ 0≤b ∧ b<1 ∧ NavigationSupport (actualReindexedMetric F e).F A := by
  obtain ⟨b,hb,hW⟩ := actual_complex_constant_support hl (by omega : 2≤2*l-1) special hls F hF hK
  obtain ⟨A,hA,hB,hS⟩ := actualComplexSupportNavigation e F b hb hW
  exact ⟨A,|b|,hA,hB,abs_nonneg b,hb,hS⟩

theorem actualComplexScalarNavigation {l : ℕ}
    (hl : 2≤l) (special : Bool) (hls : special=true→3≤l)
    (F : SphereMetric (CIndex l)) (hF : ComplexStandardInvariant special F)
    (hH : Homogeneous F) (hK : ScalarFlag (2*l-1) F)
    (e : CIndex l≃Fin ((2*l-1)+1)) :
    ∃ s>0,∃ (A : Matrix (Fin ((2*l-1)+1)) (Fin ((2*l-1)+1)) ℝ) (b : ℝ),
      ConstantFlag (2*l-1) F (s^2) ∧ Skew A ∧ ConstantLength A b ∧ 0≤b ∧ b<1 ∧
      ∀ x p,OnSphere x→Tangent x p→support (actualReindexedMetric F e).F x p=
        s*(roundLength p+dot p (ambientAct A x)) := by
  obtain ⟨hx,_,_,_⟩ := complex_base_pair hl
  obtain ⟨s,hs,z,hz,hzn,hG,hAll,hEnd⟩ :=
    actualHomogeneousScalarNormalization (by omega : 3≤2*l-1) e F hK hH (complexBaseX hl) hx
  let G := actualScaledSphereMetric F s hs
  have hFG : ComplexStandardInvariant special G := by
    intro A hA hdet x p hx hp
    change s*F.F (complexMatrixAct A x) (complexMatrixAct A p)=s*F.F x p
    rw [hF A hA hdet x p hx hp]
  obtain ⟨b,hb,hW⟩ := actual_complex_normalized_support hl (by omega : 2≤2*l-1) special hls G hFG hG hAll
  obtain ⟨A,hA,hB,hS⟩ := actualComplexSupportNavigation e G b hb hW
  have hRG := actualNavigationConverseConstantFlag (actualReindexedMetric G e) A |b| hA hB hS
    (actualReindexAtlas e hG.1)
  have hU := actualReindexConstantFlag (actualReindexedMetric G e) e.symm 1 hRG
  rw [actualReindexedMetricInverse] at hU
  have hC := (actualConstantFlagMetricScaleIff (2*l-1) F s hs 1).mp hU
  rw [mul_one] at hC
  refine ⟨s,hs,A,|b|,hC,hA,hB,abs_nonneg b,hb,?_⟩
  intro x p hx hp
  let E := actualVecReindex e
  have hx' : OnSphere (E.symm x) := by
    have h := actualVecReindexDot e (E.symm x) (E.symm x)
    rw [E.apply_symm_apply] at h
    exact h.symm.trans hx
  have hp' : Tangent (E.symm x) (E.symm p) := by
    have h := actualVecReindexDot e (E.symm x) (E.symm p)
    rw [E.apply_symm_apply,E.apply_symm_apply] at h
    exact h.symm.trans hp
  have hh := hS x p hx hp
  rw [←show E (E.symm x)=x from E.apply_symm_apply x,←show E (E.symm p)=p from E.apply_symm_apply p,
    actualReindexSupport,actualSupportMetricScale F s hs _ _ hx' hp'] at hh
  have hh' := congrArg (fun t : ℝ=>s*t) hh
  dsimp only at hh'
  rw [←mul_assoc,mul_inv_cancel₀ hs.ne',one_mul,E.apply_symm_apply,E.apply_symm_apply] at hh'
  have he := actualReindexSupport F e (E.symm x) (E.symm p)
  rw [E.apply_symm_apply,E.apply_symm_apply] at he
  exact he.trans hh'

end
end HomogeneousRanders
