import HomogeneousRanders.ActualSpin9Rigidity
import HomogeneousRanders.ActualComplexAction

/-! Actual special orthogonal standard action: reflection matrices,
their determinant, oriented two-frame transitivity in dimension at
least three, and the round invariant norm. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Set

def actualRealReflectionMatrix {m:ℕ} (a:Vec (Fin m)):Matrix (Fin m) (Fin m) ℝ:=
  1+Matrix.replicateCol Unit (fun i=>(-2/dot a a)*a i)*Matrix.replicateRow Unit a

theorem actualRealReflectionMatrix_action {m:ℕ} (a z:Vec (Fin m)):
    (actualRealReflectionMatrix a).mulVec z=reflectRound a z:=by
  unfold actualRealReflectionMatrix reflectRound
  rw [Matrix.add_mulVec, Matrix.one_mulVec, ←Matrix.mulVec_mulVec]
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,Matrix.replicateCol_apply,Matrix.replicateRow_apply,Finset.univ_unique,Finset.sum_singleton,dot]
  ring

theorem actualRealReflectionMatrix_det {m:ℕ} (a:Vec (Fin m)) (ha:a≠0):
    (actualRealReflectionMatrix a).det= -1:=by
  unfold actualRealReflectionMatrix
  rw [Matrix.det_one_add_replicateCol_mul_replicateRow]
  change 1+∑ i,a i*((-2/dot a a)*a i)= -1
  have he:∑ i,a i*((-2/dot a a)*a i)=(-2/dot a a)*dot a a:=by
    unfold dot;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i hi;ring
  rw [he];field_simp [(roundDotSelfPositive a ha).ne'];norm_num

def RealPairingMatrix {m:ℕ} (A:Matrix (Fin m) (Fin m) ℝ):Prop:=
  Function.Surjective A.mulVec ∧ ∀ x y,dot (A.mulVec x) (A.mulVec y)=dot x y

theorem realPairingMatrix_reflection {m:ℕ} (a:Vec (Fin m)) (ha:a≠0):
    RealPairingMatrix (actualRealReflectionMatrix a):=by
  constructor
  · intro y;refine ⟨reflectRound a y,?_⟩
    rw [actualRealReflectionMatrix_action,reflectRoundInvolution a y ha]
  · intro x y
    rw [actualRealReflectionMatrix_action,actualRealReflectionMatrix_action,reflectRoundPreservesDot a x y ha]

theorem realPairingMatrix_one {m:ℕ}:RealPairingMatrix (1:Matrix (Fin m) (Fin m) ℝ):=by
  constructor
  · intro y;exact ⟨y,Matrix.one_mulVec y⟩
  · intro x y;rw [Matrix.one_mulVec,Matrix.one_mulVec]

theorem realPairingMatrix_mul {m:ℕ} {A B:Matrix (Fin m) (Fin m) ℝ}
    (hA:RealPairingMatrix A) (hB:RealPairingMatrix B):RealPairingMatrix (A*B):=by
  constructor
  · intro y;obtain ⟨v,hv⟩:=hA.1 y;obtain ⟨u,hu⟩:=hB.1 v
    exact ⟨u,by rw [←Matrix.mulVec_mulVec,hu,hv]⟩
  · intro x y
    rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,hA.2,hB.2]

theorem realPairing_matrix_map_frame {m:ℕ} (x n z w:Vec (Fin m))
    (hx:OnSphere x) (hn:OnSphere n) (hz:OnSphere z) (hw:OnSphere w)
    (hxn:Tangent x n) (hzw:Tangent z w):
    ∃ A:Matrix (Fin m) (Fin m) ℝ,RealPairingMatrix A ∧ (A.det=1∨A.det= -1) ∧
      A.mulVec x=z ∧ A.mulVec n=w:=by
  obtain ⟨R,hR,hRd,hRx⟩:∃ R:Matrix (Fin m) (Fin m) ℝ,RealPairingMatrix R ∧ (R.det=1∨R.det= -1) ∧ R.mulVec x=z:=by
    by_cases h:x=z
    · exact ⟨1,realPairingMatrix_one,Or.inl (by simp),by simpa using h⟩
    · let a:=x-z
      have ha:a≠0:=sub_ne_zero.mpr h
      exact ⟨actualRealReflectionMatrix a,realPairingMatrix_reflection a ha,
        Or.inr (actualRealReflectionMatrix_det a ha),by rw [actualRealReflectionMatrix_action];exact reflectRoundMapSpherePair x z hx hz h⟩
  let u:=R.mulVec n
  have hu:OnSphere u:=by unfold OnSphere u;rw [hR.2];exact hn
  have hzu:Tangent z u:=by unfold Tangent u;rw [←hRx,hR.2];exact hxn
  obtain ⟨S,hS,hSd,hSz,hSu⟩:∃ S:Matrix (Fin m) (Fin m) ℝ,RealPairingMatrix S ∧ (S.det=1∨S.det= -1) ∧
      S.mulVec z=z ∧ S.mulVec u=w:=by
    by_cases h:u=w
    · exact ⟨1,realPairingMatrix_one,Or.inl (by simp),by simp,by simpa using h⟩
    · let a:=u-w
      have ha:a≠0:=sub_ne_zero.mpr h
      have hO:dot a z=0:=by unfold a;rw [dotSubLeft,dotSwapActual u z,dotSwapActual w z,hzu,hzw,sub_self]
      refine ⟨actualRealReflectionMatrix a,realPairingMatrix_reflection a ha,Or.inr (actualRealReflectionMatrix_det a ha),?_,?_⟩
      · rw [actualRealReflectionMatrix_action];simp [reflectRound,hO]
      · rw [actualRealReflectionMatrix_action];exact reflectRoundMapSpherePair u w hu hw h
  refine ⟨S*R,realPairingMatrix_mul hS hR,?_,?_,?_⟩
  · rw [Matrix.det_mul]
    rcases hSd with h|h <;> rcases hRd with k|k <;> simp [h,k]
  · rw [←Matrix.mulVec_mulVec,hRx,hSz]
  · rw [←Matrix.mulVec_mulVec];exact hSu

theorem realPairing_frame_perpendicular {m:ℕ} (hm:3≤m) (x y:Vec (Fin m)):
    ∃ a:Vec (Fin m),a≠0 ∧ dot x a=0 ∧ dot y a=0:=by
  let D:Vec (Fin m)→ₗ[ℝ]Vec (Fin 2):={
    toFun:=fun a i=>if i=0 then dot x a else dot y a
    map_add':=by intro a b;funext i;fin_cases i <;> simp [dotAddRight]
    map_smul':=by intro r a;funext i;fin_cases i <;> simp [dotSmulRight] }
  by_contra! h
  have hi:Function.Injective D:=by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm
    · intro a ha
      change D a=0 at ha
      have hx:=congrFun ha 0;have hy:=congrFun ha 1
      change dot x a=0 at hx
      change dot y a=0 at hy
      have ha0:a=0:=by by_contra hn;exact h a hn hx hy
      simp [ha0]
    · exact bot_le
  have hdim:=LinearMap.finrank_le_finrank_of_injective hi
  simp at hdim
  omega

theorem actualSO_frame_transitive {m:ℕ} (hm:3≤m) (x n z w:Vec (Fin m))
    (hx:OnSphere x) (hn:OnSphere n) (hz:OnSphere z) (hw:OnSphere w)
    (hxn:Tangent x n) (hzw:Tangent z w):
    ∃ A:Matrix (Fin m) (Fin m) ℝ,RealPairingMatrix A ∧ A.det=1 ∧ A.mulVec x=z ∧ A.mulVec n=w:=by
  obtain ⟨A,hA,hAd,hAx,hAn⟩:=realPairing_matrix_map_frame x n z w hx hn hz hw hxn hzw
  rcases hAd with hAd|hAd
  · exact ⟨A,hA,hAd,hAx,hAn⟩
  obtain ⟨b,hbn,hbz,hbw⟩:=realPairing_frame_perpendicular hm z w
  let R:=actualRealReflectionMatrix b
  have hR:=realPairingMatrix_reflection b hbn
  refine ⟨R*A,realPairingMatrix_mul hR hA,?_,?_,?_⟩
  · rw [Matrix.det_mul,actualRealReflectionMatrix_det b hbn,hAd];norm_num
  · rw [←Matrix.mulVec_mulVec,hAx,actualRealReflectionMatrix_action]
    rw [dotSwapActual z b] at hbz
    simp [reflectRound,hbz]
  · rw [←Matrix.mulVec_mulVec,hAn,actualRealReflectionMatrix_action]
    rw [dotSwapActual w b] at hbw
    simp [reflectRound,hbw]

def SOStandardInvariant {m:ℕ} (F:SphereMetric (Fin m)):Prop:=
  ∀ A:Matrix (Fin m) (Fin m) ℝ,RealPairingMatrix A→A.det=1→∀ x y,
    OnSphere x→Tangent x y→F.F (A.mulVec x) (A.mulVec y)=F.F x y

theorem actualSO_norm_round {m:ℕ} (hm:3≤m) (F:SphereMetric (Fin m)) (hF:SOStandardInvariant F)
    (x n:Vec (Fin m)) (hx:OnSphere x) (hn:OnSphere n) (ht:Tangent x n):
    ∃ c>0,∀ z w,OnSphere z→Tangent z w→F.F z w=c*roundLength w:=by
  let c:=F.F x n
  have hnn:n≠0:=by intro h;rw [h] at hn;norm_num [OnSphere,dot] at hn
  have hc:0<c:=F.positive x n hx ht hnn
  refine ⟨c,hc,?_⟩
  intro z w hz hw
  by_cases h0:w=0
  · subst w;rw [F.zero z hz];simp [roundLength,dot]
  let r:=roundLength w
  have hr:0<r:=roundLengthPositive w h0
  let u:=r⁻¹ • w
  have hU:Tangent z u:=tangentScaled z w _ hw
  have hU1:OnSphere u:=by
    unfold OnSphere u
    rw [dotSmulLeft,dotSmulRight,←actualRoundLengthSquare]
    change r⁻¹*(r⁻¹*r^2)=1
    field_simp [hr.ne']
  obtain ⟨A,hA,hAd,hAx,hAn⟩:=actualSO_frame_transitive hm x n z u hx hn hz hU1 ht hU
  have he:=hF A hA hAd x n hx ht
  rw [hAx,hAn] at he
  have hW:r • u=w:=by unfold u;rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  rw [←hW,F.posHomogeneous z u r hz hU hr,he,hW]
  change r*c=c*r
  ring

end
end HomogeneousRanders
