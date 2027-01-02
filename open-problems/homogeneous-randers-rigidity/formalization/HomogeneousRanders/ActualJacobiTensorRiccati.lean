import HomogeneousRanders.ActualNormalJacobiTensor

/-! Constructive real matrix Riccati algebra from a genuine
Jacobi tensor. The no-conjugacy determinant is used exactly
where inversion is needed, and the Wronskian is derived from
the symmetric curvature equation. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set
open scoped BigOperators

theorem actualMatrixCurveProductDerivative {k : ℕ}
    (A B : ℝ→Matrix (Fin k) (Fin k) ℝ) (Ad Bd : Matrix (Fin k) (Fin k) ℝ) (t : ℝ)
    (hA : ∀ i j,HasDerivAt (fun r=>A r i j) (Ad i j) t)
    (hB : ∀ i j,HasDerivAt (fun r=>B r i j) (Bd i j) t) (i j : Fin k) :
    HasDerivAt (fun r=>(A r*B r) i j) ((Ad*B t+A t*Bd) i j) t := by
  have h := HasDerivAt.sum (u:=Finset.univ) (fun l _=>(hA i l).mul (hB l j))
  rw [show (∑ l,(fun r=>A r i l)*(fun r=>B r l j))=(fun r=>∑ l,A r i l*B r l j) from by funext; simp [Finset.sum_apply]] at h
  simpa [Matrix.mul_apply,Finset.sum_add_distrib] using h

theorem actualMatrixDetContinuousAt {k : ℕ}
    (Y : ℝ→Matrix (Fin k) (Fin k) ℝ) (t : ℝ)
    (hY : ∀ i j,ContinuousAt (fun r=>Y r i j) t) :
    ContinuousAt (fun r=>(Y r).det) t := by
    classical
    simp only [Matrix.det_apply']
    unfold ContinuousAt
    dsimp only
    apply tendsto_finset_sum
    intro σ _
    apply tendsto_const_nhds.mul
    apply tendsto_finset_prod
    exact fun l _ => hY _ _

theorem actualMatrixInverseDifferentiableAt {k : ℕ}
    (Y : ℝ→Matrix (Fin k) (Fin k) ℝ) (t : ℝ)
    (hY : ∀ i j,DifferentiableAt ℝ (fun r=>Y r i j) t) (hdet : (Y t).det≠0) (i j : Fin k) :
    DifferentiableAt ℝ (fun r=>(Y r)⁻¹ i j) t := by
  have hD : DifferentiableAt ℝ (fun r=>(Y r).det) t := by
    classical
    simp only [Matrix.det_apply']
    apply DifferentiableAt.fun_sum
    intro σ _
    refine DifferentiableAt.mul (differentiableAt_const _) ?_
    apply DifferentiableAt.fun_finset_prod
    exact fun l _ => hY _ _
  have hA : DifferentiableAt ℝ (fun r=>(Y r).adjugate i j) t := by
    classical
    simp only [Matrix.adjugate_apply]
    have hy : ∀ a b,DifferentiableAt ℝ (fun r=>((Y r).updateRow j (Pi.single i 1)) a b) t := by
      intro a b
      by_cases ha : a=j
      · subst a;simp [Matrix.updateRow]
      · simpa [Matrix.updateRow,ha] using hY a b
    simp only [Matrix.det_apply']
    apply DifferentiableAt.fun_sum
    intro σ _
    refine DifferentiableAt.mul (differentiableAt_const _) ?_
    apply DifferentiableAt.fun_finset_prod
    exact fun l _ => hy _ _
  simpa [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul] using (hD.inv hdet).mul hA

theorem actualJacobiWronskianZero {k : ℕ} (T : ℝ) (hT : 0<T)
    (Y V R : ℝ→Matrix (Fin k) (Fin k) ℝ)
    (hY : ∀ t∈Ioo 0 T,∀ i j,HasDerivAt (fun r=>Y r i j) (V t i j) t)
    (hV : ∀ t∈Ioo 0 T,∀ i j,HasDerivAt (fun r=>V r i j) ((-R t*Y t) i j) t)
    (hYc : ∀ i j,ContinuousOn (fun r=>Y r i j) (Icc 0 T))
    (hVc : ∀ i j,ContinuousOn (fun r=>V r i j) (Icc 0 T))
    (hR : ∀ t∈Ioo 0 T,(R t).transpose=R t)
    (hY0 : Y 0=0) :
    ∀ t∈Icc 0 T,(Y t).transpose*V t=(V t).transpose*Y t := by
  have _hp := hT.ne'
  intro t ht
  ext i j
  let f := fun r=>((Y r).transpose*V r-(V r).transpose*Y r) i j
  have hf : ContinuousOn f (Icc 0 T) := by unfold f; simp only [Matrix.sub_apply,Matrix.mul_apply,Matrix.transpose_apply];fun_prop
  have hd : ∀ r∈Ioo 0 T,HasDerivAt f 0 r := by
    intro r hr
    have h1 := actualMatrixCurveProductDerivative (fun s=>(Y s).transpose) V (V r).transpose
      (-R r*Y r) r (fun a b=>hY r hr b a) (hV r hr) i j
    have h2 := actualMatrixCurveProductDerivative (fun s=>(V s).transpose) Y ((-R r*Y r).transpose)
      (V r) r (fun a b=>hV r hr b a) (hY r hr) i j
    have hh := h1.sub h2
    have he : (V r).transpose*V r+(Y r).transpose*(-R r*Y r)-
        ((-R r*Y r).transpose*Y r+(V r).transpose*V r)=0 := by
      rw [Matrix.transpose_mul,Matrix.transpose_neg,hR r hr,Matrix.mul_assoc]
      abel
    have h := congrFun (congrFun he i) j
    rw [Matrix.sub_apply,Matrix.zero_apply] at h
    rw [h] at hh
    exact hh
  have hf0 : f 0=0 := by unfold f;rw [hY0];simp
  rcases eq_or_lt_of_le ht.1 with he|he
  · rw [←he,hY0];simp
  have hc := hf.mono (Icc_subset_Icc_right ht.2)
  have hdiff : DifferentiableOn ℝ f (Ioo 0 t) := fun r hr=>
    (hd r ⟨hr.1,hr.2.trans_le ht.2⟩).differentiableAt.differentiableWithinAt
  obtain ⟨r,hr,hh⟩ := exists_deriv_eq_slope f he hc hdiff
  rw [(hd r ⟨hr.1,hr.2.trans_le ht.2⟩).deriv,hf0,sub_zero] at hh
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hh.symm).resolve_right (ne_of_gt (sub_pos.mpr he)))

theorem actualJacobiRiccatiSymmetric {k : ℕ} (Y V : Matrix (Fin k) (Fin k) ℝ)
    (hdet : Y.det≠0) (hW : Y.transpose*V=V.transpose*Y) :
    (V*Y⁻¹).transpose=V*Y⁻¹ := by
  have hi : Y*Y⁻¹=1 := Matrix.mul_nonsing_inv Y (isUnit_iff_ne_zero.mpr hdet)
  have hi' : (Y⁻¹).transpose*Y.transpose=1 := by
    rw [←Matrix.transpose_mul,hi,Matrix.transpose_one]
  have hh := congrArg (fun A=>(Y⁻¹).transpose*A*Y⁻¹) hW
  change (Y⁻¹).transpose*(Y.transpose*V)*Y⁻¹=
    (Y⁻¹).transpose*(V.transpose*Y)*Y⁻¹ at hh
  rw [←Matrix.mul_assoc (Y⁻¹).transpose Y.transpose V,hi',Matrix.one_mul,
    Matrix.mul_assoc,Matrix.mul_assoc,hi,Matrix.mul_one] at hh
  rw [Matrix.transpose_mul]
  exact hh.symm

theorem actualJacobiRiccatiDerivative {k : ℕ}
    (Y V R : ℝ→Matrix (Fin k) (Fin k) ℝ)
    (t : ℝ) (hdet : (Y t).det≠0)
    (hY : ∀ i j,HasDerivAt (fun r=>Y r i j) (V t i j) t)
    (hV : ∀ i j,HasDerivAt (fun r=>V r i j) ((-R t*Y t) i j) t) :
    let B := fun r=>V r*(Y r)⁻¹
    ∀ i j,HasDerivAt (fun r=>B r i j) ((-B t*B t-R t) i j) t := by
  let B := fun r=>V r*(Y r)⁻¹
  have hB : ∀ i j,DifferentiableAt ℝ (fun r=>B r i j) t := by
    intro i j
    have hinv := actualMatrixInverseDifferentiableAt Y t (fun i j=>(hY i j).differentiableAt) hdet
    unfold B
    simp only [Matrix.mul_apply]
    have hv : ∀ a b,DifferentiableAt ℝ (fun r=>V r a b) t := fun a b => (hV a b).differentiableAt
    apply DifferentiableAt.fun_sum
    exact fun l _ => (hv i l).mul (hinv l j)
  let Bd : Matrix (Fin k) (Fin k) ℝ:=fun i j=>deriv (fun r=>B r i j) t
  have hBd : ∀ i j,HasDerivAt (fun r=>B r i j) (Bd i j) t :=
    fun i j=>(hB i j).hasDerivAt
  have hDc := actualMatrixDetContinuousAt Y t (fun i j=>(hY i j).continuousAt)
  have hnear : ∀ᶠ r in nhds t,(Y r).det≠0 :=
    hDc.eventually (isOpen_compl_singleton.mem_nhds hdet)
  have hEq : ∀ i j,(fun r=>(B r*Y r) i j)=ᶠ[nhds t](fun r=>V r i j) := by
    intro i j
    filter_upwards [hnear] with r hr
    unfold B
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hr),Matrix.mul_one]
  have hProd : Bd*Y t+B t*V t= -R t*Y t := by
    ext i j
    exact (actualMatrixCurveProductDerivative B Y Bd (V t) t hBd hY i j).unique
      ((hV i j).congr_of_eventuallyEq (hEq i j))
  have hi : Y t*(Y t)⁻¹=1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  have hh := congrArg (fun A=>A*(Y t)⁻¹) hProd
  dsimp only at hh
  rw [Matrix.add_mul,Matrix.mul_assoc,hi,Matrix.mul_one,Matrix.mul_assoc (B t) (V t),Matrix.mul_assoc (-R t) (Y t),hi,Matrix.mul_one] at hh
  change Bd+B t*B t= -R t at hh
  have he : Bd= -B t*B t-R t := by rw [eq_sub_of_add_eq hh,neg_mul]; abel
  intro _ i j
  change HasDerivAt (fun r => B r i j) ((-B t*B t-R t) i j) t
  rw [←he]
  exact hBd i j

end
end HomogeneousRanders
