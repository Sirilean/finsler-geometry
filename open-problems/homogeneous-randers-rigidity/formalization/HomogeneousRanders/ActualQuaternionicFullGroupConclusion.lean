import HomogeneousRanders.ActualNavigationParameterConverse
import HomogeneousRanders.ActualQuaternionicStrictIsometry
import HomogeneousRanders.ActualQuaternionicConstantRigidity
import HomogeneousRanders.ActualQuaternionicNavigationMatrix

/-! The quaternionic theorem's original unique wind is exactly the
one whose real skew matrix determines the full identity component.
This connects the actual group result to the original k≥1 branch,
not merely to an unrelated abstract navigation presentation. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Topology

theorem actualQuaternionicWindMatrixRegistration {k n : ℕ}
    (F : SphereMetric (QIndex k)) (e : QIndex k≃Fin n) (w : Q4)
    (hw : Q4.Imaginary w)
    (hW : ∀ x p,OnSphere x→Tangent x p→support F.F x p=roundLength p+dot p (rightAct x w))
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Skew A)
    (hNav : NavigationSupport (actualReindexedMetric F e).F A)
    (x : Vec (QIndex k)) (hx : OnSphere x) :
    ambientAct A (actualVecReindex e x)=actualVecReindex e (rightAct x w) := by
  let E := actualVecReindex e
  let X := E x
  let a := ambientAct A X
  let b := E (rightAct x w)
  have hX : OnSphere X := by unfold OnSphere X;rw [actualVecReindexDot];exact hx
  have ha : Tangent X a := actualNavigationWindTangent A hA X
  have hb : Tangent X b := by unfold Tangent X b;rw [actualVecReindexDot];exact qWindTangent x w hw
  have hdiff : Tangent X (a-b) := by
    change dot X (a-b)=0
    rw [dotSubRight,show dot X a=0 from ha,show dot X b=0 from hb,sub_zero]
  let p := E.symm (a-b)
  have hp : Tangent x p := by
    change dot x p=0
    have h := actualVecReindexDot e x p
    rw [show E p=a-b from E.apply_symm_apply _] at h
    exact h.symm.trans hdiff
  have h := actualReindexSupport F e x p
  rw [hNav (E x) (E p) hX (by rw [show E p=a-b from E.apply_symm_apply _];exact hdiff),hW x p hx hp] at h
  have hlen : roundLength (E p)=roundLength p := by unfold roundLength;rw [actualVecReindexDot]
  rw [hlen,←actualVecReindexDot e p (rightAct x w),show E p=a-b from E.apply_symm_apply _] at h
  change roundLength p+dot (a-b) a=roundLength p+dot (a-b) b at h
  have h0 : dot (a-b) (a-b)=0 := by rw [dotSubRight];linarith
  exact sub_eq_zero.mp (roundDotSelfZero _ h0)

theorem actualQuaternionicWindSpeedRegistration {k n : ℕ} (hk : 1≤k)
    (F : SphereMetric (QIndex k)) (e : QIndex k≃Fin n) (w : Q4)
    (hw : Q4.Imaginary w)
    (hW : ∀ x p,OnSphere x→Tangent x p→support F.F x p=roundLength p+dot p (rightAct x w))
    (A : Matrix (Fin n) (Fin n) ℝ) (b : ℝ) (hA : Skew A) (hAl : ConstantLength A b)
    (hNav : NavigationSupport (actualReindexedMetric F e).F A) : b^2=Q4.sqNorm w := by
  let x := baseX hk
  have hx := quaternionicBaseXUnit hk
  have he := actualQuaternionicWindMatrixRegistration F e w hw hW A hA hNav x hx
  have h := navigationWindLengthPairing A b hAl (actualVecReindex e x) (actualVecReindex e x)
  rw [he,actualVecReindexDot,actualVecReindexDot,realRightActionNorm,show dot x x=1 from hx] at h
  linarith

theorem actualQuaternionicFullGroupMatrixConclusion {k : ℕ} (hk : 1≤k)
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F) (hK : ConstantFlag (4*k-1) F 1)
    (e : QIndex k≃Fin ((4*k-1)+1)) :
    ∃ (w : Q4) (A : Matrix (Fin ((4*k-1)+1)) (Fin ((4*k-1)+1)) ℝ) (b : ℝ),
      Q4.Imaginary w ∧ Q4.sqNorm w<1 ∧ (∀ x p,OnSphere x→Tangent x p→
      support F.F x p=roundLength p+dot p (rightAct x w)) ∧
      b^2=Q4.sqNorm w ∧ Skew A ∧ ConstantLength A b ∧ 0≤b ∧ b<1 ∧
      NavigationSupport (actualReindexedMetric F e).F A ∧
      let G := actualReindexedMetric F e
      letI := actualIsometryGroupTopology G
      (b=0→actualIsometryOnBasisMatrix '' connectedComponent (1:ActualFinslerIsometryGroup G)=
        actualSOMatrixSet ((4*k-1)+1)) ∧
      (0<b→actualIsometryOnBasisMatrix '' connectedComponent (1:ActualFinslerIsometryGroup G)=
        actualWindCentralizerSet A) := by
  obtain ⟨w,⟨hw,hw1,hW⟩,hunique⟩ := actualQuaternionicConstantRigidity k hk F hF hK
  obtain ⟨A,b,hA,hAl,hb,hb1,hNav⟩ := actualQuaternionicSupportNavigation e F w hw hw1 hW
  have hbW := actualQuaternionicWindSpeedRegistration hk F e w hw hW A b hA hAl hNav
  let G := actualReindexedMetric F e
  letI := actualIsometryGroupTopology G
  have hn : 2≤4*k-1 := by omega
  refine ⟨w,A,b,hw,hw1,hW,hbW,hA,hAl,hb,hb1,hNav,?_,?_⟩
  · intro h0
    have hAl0 : ConstantLength A 0 := by simpa [h0] using hAl
    have hAA := actualZeroWindMatrix A hAl0
    rw [hAA] at hNav
    exact actualNavigationZeroIdentityComponent hn G hNav
  · intro hp
    exact actualNavigationNonzeroIdentityComponent hn G A b hA hAl hp hb1 hNav

theorem actualNonzeroWindCentralizerUnitary {n l : ℕ}
    (hn : n=2*l) (A : Matrix (Fin n) (Fin n) ℝ) (b : ℝ)
    (hA : Skew A) (hAl : ConstantLength A b) (hb : 0<b) :
    Nonempty (actualUnitaryMatrixSet l ≃ₜ actualWindCentralizerSet A) := by
  let J := b⁻¹ • A
  have hJ : Skew J := by unfold Skew J;rw [Matrix.transpose_smul,show A.transpose= -A from hA,smul_neg]
  have hJJ : J*J= -1 := by
    have h : A.transpose*A=b^2 • (1:Matrix (Fin n) (Fin n) ℝ) := hAl
    rw [show A.transpose= -A from hA,neg_mul] at h
    have ha : A*A= -(b^2) • (1:Matrix (Fin n) (Fin n) ℝ) := by simpa [neg_smul] using congrArg Neg.neg h
    unfold J
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,ha,smul_smul,show (b⁻¹*b⁻¹)*-(b^2)= -1 by field_simp [hb.ne'],neg_one_smul]
  obtain ⟨e⟩ := actualComplexFrameExists J hJ hJJ l (by omega)
  have he : actualWindCentralizerSet A=actualOrthogonalComplexCentralizerSet J := by
    ext U
    constructor
    · intro h
      refine ⟨h.1,?_⟩
      change U*(b⁻¹ • A)=(b⁻¹ • A)*U
      rw [Matrix.mul_smul,Matrix.smul_mul,h.2]
    · intro h
      refine ⟨h.1,?_⟩
      have hc := h.2
      change U*(b⁻¹ • A)=(b⁻¹ • A)*U at hc
      rw [Matrix.mul_smul,Matrix.smul_mul] at hc
      exact smul_right_injective _ (inv_ne_zero hb.ne') hc
  rw [he]
  exact ⟨actualUnitaryRealCentralizerHomeomorph J hJ hJJ e hn⟩

theorem actualQuaternionicNonzeroWindCentralizerUnitary {k : ℕ} (hk : 1≤k)
    (A : Matrix (Fin ((4*k-1)+1)) (Fin ((4*k-1)+1)) ℝ) (b : ℝ)
    (hA : Skew A) (hAl : ConstantLength A b) (hb : 0<b) :
    Nonempty (actualUnitaryMatrixSet (2*k) ≃ₜ actualWindCentralizerSet A) :=
  actualNonzeroWindCentralizerUnitary (by omega) A b hA hAl hb

theorem actualQuaternionicWindZeroIffSpeedZero (w : Q4) (b : ℝ)
    (h : b^2=Q4.sqNorm w) : b=0↔w=Q4.zero := by
  constructor
  · intro hb
    apply qSquareNormZero
    rw [←h,hb]; norm_num
  · intro hw
    rw [hw] at h
    have hQ : Q4.sqNorm Q4.zero=0 := by norm_num [Q4.sqNorm,Q4.ip,Q4.zero]
    rw [hQ] at h
    nlinarith

end
end HomogeneousRanders
