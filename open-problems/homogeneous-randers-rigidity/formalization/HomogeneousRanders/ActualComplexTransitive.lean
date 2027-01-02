import HomogeneousRanders.ActualComplexAction
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix

def cHermLinear {l:ℕ} (x:CVector l):CVector l→ₗ[ℂ]ℂ where
  toFun:=cHerm x
  map_add':=cHerm_add_right x
  map_smul':=by intro a y;exact cHerm_smul_right x y a

theorem c_unit_orthogonal_pair_exists {l:ℕ} (hl:3≤l) (x y:CVector l):
    ∃ e:CVector l,cHerm e e=1 ∧ cHerm e x=0 ∧ cHerm e y=0:=by
  let L: CVector l→ₗ[ℂ](ℂ × ℂ):=(cHermLinear x).prod (cHermLinear y)
  have hL:LinearMap.ker L≠⊥:=LinearMap.ker_ne_bot_of_finrank_lt (by
    simp [Module.finrank_prod,Module.finrank_fintype_fun_eq_card];omega)
  obtain ⟨u,hu,hu0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hL
  have hxu:cHerm x u=0:=congrArg Prod.fst (LinearMap.mem_ker.mp hu)
  have hyu:cHerm y u=0:=congrArg Prod.snd (LinearMap.mem_ker.mp hu)
  let r:ℝ:=Real.sqrt (cHerm u u).re
  have hr:0<r:=Real.sqrt_pos.2 (cHerm_self_pos u hu0)
  have hr2:r^2=(cHerm u u).re:=Real.sq_sqrt (cHerm_self_pos u hu0).le
  let e:CVector l:=((r:ℂ)⁻¹) • u
  have hc:cHerm u u=(r:ℂ)^2:=by
    apply Complex.ext
    · rw [←Complex.ofReal_pow,Complex.ofReal_re,hr2]
    · rw [cHerm_self_real];rw [←Complex.ofReal_pow,Complex.ofReal_im,Complex.ofReal_im]
  refine ⟨e,?_,?_,?_⟩
  · unfold e
    rw [cHerm_smul_left,cHerm_smul_right,hc]
    simp only [Complex.star_def,map_inv₀,Complex.conj_ofReal]
    field_simp [show (r:ℂ)≠0 by exact_mod_cast hr.ne']
  · unfold e;rw [cHerm_smul_left,←cHerm_conj x u,hxu,star_zero,mul_zero]
  · unfold e;rw [cHerm_smul_left,←cHerm_conj y u,hyu,star_zero,mul_zero]

theorem c_unit_orthogonal_exists {l:ℕ} (hl:2≤l) (x:CVector l):
    ∃ e:CVector l,cHerm e e=1 ∧ cHerm e x=0:=by
  have hL:LinearMap.ker (cHermLinear x)≠⊥:=LinearMap.ker_ne_bot_of_finrank_lt (by
    simp [Module.finrank_fintype_fun_eq_card];omega)
  obtain ⟨u,hu,hu0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hL
  have hxu:cHerm x u=0:=LinearMap.mem_ker.mp hu
  let r:ℝ:=Real.sqrt (cHerm u u).re
  have hr:0<r:=Real.sqrt_pos.2 (cHerm_self_pos u hu0)
  have hr2:r^2=(cHerm u u).re:=Real.sq_sqrt (cHerm_self_pos u hu0).le
  let e:CVector l:=((r:ℂ)⁻¹) • u
  have hc:cHerm u u=(r:ℂ)^2:=by
    apply Complex.ext
    · rw [←Complex.ofReal_pow,Complex.ofReal_re,hr2]
    · rw [cHerm_self_real];rw [←Complex.ofReal_pow,Complex.ofReal_im,Complex.ofReal_im]
  refine ⟨e,?_,?_⟩
  · unfold e;rw [cHerm_smul_left,cHerm_smul_right,hc]
    simp only [Complex.star_def,map_inv₀,Complex.conj_ofReal]
    field_simp [show (r:ℂ)≠0 by exact_mod_cast hr.ne']
  · unfold e;rw [cHerm_smul_left,←cHerm_conj x u,hxu,star_zero,mul_zero]

theorem complex_unit_turn {l:ℕ} (x y:CVector l) (hx:cHerm x x=1) (hy:cHerm y y=1) (hne:x≠y):
    ∃ e:CVector l,∃ a:ℂ,cHerm e e=1 ∧ ‖a‖=1 ∧ complexLineTurn e a x=y ∧
      ∀ z:CVector l,cHerm z x=cHerm z y→cHerm e z=0:=by
  let u:=x-y
  let B:=cHerm u x
  have hU:u≠0:=sub_ne_zero.mpr hne
  have hD:cHerm u u=B+star B:=by
    unfold u B
    rw [cHerm_conj,cHerm_sub_left,cHerm_sub_right,cHerm_sub_right,cHerm_sub_left,hx,hy]
    ring
  have hBP:0<B.re:=by have H:=congrArg Complex.re hD;simp [Complex.add_re] at H;linarith [cHerm_self_pos u hU]
  have hB:B≠0:=by intro h;rw [h,Complex.zero_re] at hBP;linarith
  let r:ℝ:=Real.sqrt (cHerm u u).re
  have hr:0<r:=Real.sqrt_pos.2 (cHerm_self_pos u hU)
  have hr2:r^2=(cHerm u u).re:=Real.sq_sqrt (cHerm_self_pos u hU).le
  have hc:cHerm u u=(r:ℂ)^2:=by
    apply Complex.ext
    · rw [←Complex.ofReal_pow,Complex.ofReal_re,hr2]
    · rw [cHerm_self_real];rw [←Complex.ofReal_pow,Complex.ofReal_im,Complex.ofReal_im]
  let e:CVector l:=((r:ℂ)⁻¹) • u
  let a:ℂ:=-star B/B
  have ha:‖a‖=1:=by unfold a;rw [norm_div,norm_neg,norm_star,div_self (norm_ne_zero_iff.mpr hB)]
  have he:cHerm e e=1:=by
    unfold e;rw [cHerm_smul_left,cHerm_smul_right,hc]
    simp only [Complex.star_def,map_inv₀,Complex.conj_ofReal];field_simp [show (r:ℂ)≠0 by exact_mod_cast hr.ne']
  have hcoeff:(a-1)*B=-(r:ℂ)^2:=by
    unfold a;field_simp [hB]
    rw [←hc,hD];ring
  refine ⟨e,a,he,ha,?_,?_⟩
  · unfold complexLineTurn e
    rw [cHerm_smul_left]
    have hR:(r:ℂ)≠0:=by exact_mod_cast hr.ne'
    have H:(a-1)*(star ((r:ℂ)⁻¹)*B)*(r:ℂ)⁻¹= -1:=by
      rw [Complex.star_def,map_inv₀,Complex.conj_ofReal]
      calc
        _=((a-1)*B)*(r:ℂ)⁻¹*(r:ℂ)⁻¹:=by ring
        _= -1:=by rw [hcoeff];field_simp [hR]
    rw [smul_smul,H,neg_one_smul]
    unfold u;abel
  · intro z hz
    unfold e;rw [cHerm_smul_left]
    have hZ:cHerm u z=0:=by rw [←cHerm_conj z u];unfold u;rw [cHerm_sub_right,hz,sub_self,star_zero]
    rw [hZ,mul_zero]

theorem complexUnitary_map_unit_pair {l:ℕ} (x y:CVector l) (hx:cHerm x x=1) (hy:cHerm y y=1):
    ∃ A:Matrix (Fin l) (Fin l) ℂ,ComplexUnitaryMatrix A ∧ A.mulVec x=y:=by
  by_cases h:x=y
  · exact ⟨1,⟨by intro v;exact ⟨v,by simp⟩,by simp⟩,by simp [h]⟩
  · obtain ⟨e,a,he,ha,hT,_⟩:=complex_unit_turn x y hx hy h
    exact ⟨complexLineMatrix e a,complexLineMatrix_unitary e he a ha,(complexLineMatrix_action e x a).trans hT⟩

theorem complexSpecial_map_unit_pair {l:ℕ} (hl:2≤l) (x y:CVector l)
    (hx:cHerm x x=1) (hy:cHerm y y=1):
    ∃ A:Matrix (Fin l) (Fin l) ℂ,ComplexUnitaryMatrix A ∧ A.det=1 ∧ A.mulVec x=y:=by
  by_cases h:x=y
  · exact ⟨1,⟨by intro v;exact ⟨v,by simp⟩,by simp⟩,Matrix.det_one,by simp [h]⟩
  · obtain ⟨e,a,he,ha,hT,_⟩:=complex_unit_turn x y hx hy h
    obtain ⟨f,hf,hfy⟩:=c_unit_orthogonal_exists hl y
    let A:=complexLineMatrix f a⁻¹*complexLineMatrix e a
    have hAi:‖a⁻¹‖=1:=by rw [norm_inv,ha,inv_one]
    refine ⟨A,complexUnitary_comp _ _ (complexLineMatrix_unitary f hf _ hAi) (complexLineMatrix_unitary e he a ha),?_,?_⟩
    · unfold A;rw [Matrix.det_mul,complexLineMatrix_det f hf,complexLineMatrix_det e he,inv_mul_cancel₀ (norm_ne_zero_iff.mp (by rw [ha];norm_num))]
    · unfold A;rw [←Matrix.mulVec_mulVec,complexLineMatrix_action e,hT,complexLineMatrix_action,complexLineTurn_fix f y _ hfy]

theorem complexUnitary_isotropy_transitive {l:ℕ} (special:Bool)
    (hl:special=true→3≤l) (x y z:CVector l) (hy:cHerm y y=1) (hz:cHerm z z=1)
    (hxy:cHerm x y=cHerm x z):
    ∃ A:Matrix (Fin l) (Fin l) ℂ,ComplexUnitaryMatrix A ∧ (special=true→A.det=1) ∧ A.mulVec x=x ∧ A.mulVec y=z:=by
  by_cases h:y=z
  · exact ⟨1,⟨by intro v;exact ⟨v,by simp⟩,by simp⟩,fun _=>Matrix.det_one,by simp,by simp [h]⟩
  · obtain ⟨e,a,he,ha,hT,hFix⟩:=complex_unit_turn y z hy hz h
    have hex:=hFix x hxy
    let A:=complexLineMatrix e a
    by_cases hs:special=true
    · obtain ⟨f,hf,hfx,hfz⟩:=c_unit_orthogonal_pair_exists (hl hs) x z
      let B:=complexLineMatrix f a⁻¹*A
      have hAi:‖a⁻¹‖=1:=by rw [norm_inv,ha,inv_one]
      refine ⟨B,complexUnitary_comp _ _ (complexLineMatrix_unitary f hf _ hAi) (complexLineMatrix_unitary e he a ha),?_,?_,?_⟩
      · intro _;unfold B A;rw [Matrix.det_mul,complexLineMatrix_det f hf,complexLineMatrix_det e he,inv_mul_cancel₀ (norm_ne_zero_iff.mp (by rw [ha];norm_num))]
      · unfold B A;rw [←Matrix.mulVec_mulVec,complexLineMatrix_action e,complexLineTurn_fix e x a hex,complexLineMatrix_action,complexLineTurn_fix f x _ hfx]
      · unfold B A;rw [←Matrix.mulVec_mulVec,complexLineMatrix_action e,hT,complexLineMatrix_action,complexLineTurn_fix f z _ hfz]
    · exact ⟨A,complexLineMatrix_unitary e he a ha,fun h=>False.elim (hs h),
        (complexLineMatrix_action e x a).trans (complexLineTurn_fix e x a hex),(complexLineMatrix_action e y a).trans hT⟩

theorem complexStandard_transitive {l:ℕ} (special:Bool) (hl:special=true→2≤l)
    (x y:CVector l) (hx:cHerm x x=1) (hy:cHerm y y=1):
    ∃ A:Matrix (Fin l) (Fin l) ℂ,ComplexUnitaryMatrix A ∧ (special=true→A.det=1) ∧ A.mulVec x=y:=by
  by_cases hs:special=true
  · obtain ⟨A,hA,hd,hT⟩:=complexSpecial_map_unit_pair (hl hs) x y hx hy
    exact ⟨A,hA,fun _=>hd,hT⟩
  · obtain ⟨A,hA,hT⟩:=complexUnitary_map_unit_pair x y hx hy
    exact ⟨A,hA,fun h=>False.elim (hs h),hT⟩

end
end HomogeneousRanders
