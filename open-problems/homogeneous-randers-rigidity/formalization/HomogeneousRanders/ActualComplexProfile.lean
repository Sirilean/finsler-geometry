import HomogeneousRanders.ActualComplexTransitive
import HomogeneousRanders.ActualDualSmoothness

namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators ContDiff Matrix

def cVertical {l:ℕ} (x:Vec (CIndex l)):Vec (CIndex l):=cToReal (Complex.I • cFromReal x)

theorem cVertical_formula {l:ℕ} (x:Vec (CIndex l)) (i:Fin l):
    cVertical x (i,0)= -x (i,1) ∧ cVertical x (i,1)=x (i,0):=by
  simp [cVertical,cToReal,cFromReal,Complex.mul_re,Complex.mul_im]

def cVerticalLinear {l:ℕ}:Vec (CIndex l)→ₗ[ℝ]Vec (CIndex l) where
  toFun:=cVertical
  map_add':=by
    intro x y;funext p;rcases p with ⟨i,j⟩
    fin_cases j <;> simp [cVertical_formula]
    ring
  map_smul':=by
    intro r x;funext p;rcases p with ⟨i,j⟩
    fin_cases j <;> simp [cVertical_formula]

theorem cVertical_skew {l:ℕ} (x y:Vec (CIndex l)):
    dot (cVertical x) y= -dot x (cVertical y):=by
  unfold dot;rw [Fintype.sum_prod_type,Fintype.sum_prod_type,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl;intro i hi
  simp [Fin.sum_univ_two,cVertical_formula]

theorem cVertical_square {l:ℕ} (x:Vec (CIndex l)):cVertical (cVertical x)= -x:=by
  funext p;rcases p with ⟨i,j⟩;fin_cases j <;> simp [cVertical_formula]

theorem cVertical_preserves_dot {l:ℕ} (x y:Vec (CIndex l)):
    dot (cVertical x) (cVertical y)=dot x y:=by
  rw [cVertical_skew,cVertical_square];simp [dot,Finset.sum_neg_distrib]

theorem cVertical_orthogonal {l:ℕ} (x:Vec (CIndex l)):dot x (cVertical x)=0:=by
  have H:=cVertical_skew x x
  rw [dotSwapActual (cVertical x) x] at H
  linarith

theorem cHerm_im_vertical {l:ℕ} (x y:Vec (CIndex l)):(cHerm (cFromReal x) (cFromReal y)).im=dot (cVertical x) y:=by
  unfold cHerm dot;rw [←Complex.coe_imAddGroupHom,map_sum,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl;intro i hi
  simp [Fin.sum_univ_two,cFromReal,cVertical_formula,Complex.mul_im]
  ring

theorem cHerm_tangent_formula {l:ℕ} (x y:Vec (CIndex l)) (hy:Tangent x y):
    cHerm (cFromReal x) (cFromReal y)=Complex.I*(dot y (cVertical x):ℂ):=by
  apply Complex.ext
  · rw [cHerm_real_dot,c_real_roundtrip,c_real_roundtrip]
    simp [Complex.mul_re];exact hy
  · rw [cHerm_im_vertical,dotSwapActual (cVertical x) y]
    simp [Complex.mul_im]

theorem complexMatrixAct_vertical {l:ℕ} (A:Matrix (Fin l) (Fin l) ℂ) (x:Vec (CIndex l)):
    complexMatrixAct A (cVertical x)=cVertical (complexMatrixAct A x):=by
  unfold complexMatrixAct cVertical
  rw [c_complex_roundtrip,c_complex_roundtrip]
  congr 1
  exact Matrix.mulVec_smul _ _ _

def complexBasis0 {l:ℕ} (hl:2≤l):CVector l:=fun i=>if i=⟨0,by omega⟩ then 1 else 0
def complexBasis1 {l:ℕ} (hl:2≤l):CVector l:=fun i=>if i=⟨1,by omega⟩ then 1 else 0

def complexBaseX {l:ℕ} (hl:2≤l):Vec (CIndex l):=cToReal (complexBasis0 hl)
def complexBaseE {l:ℕ} (hl:2≤l):Vec (CIndex l):=cToReal (complexBasis1 hl)

theorem complex_basis_pair {l:ℕ} (hl:2≤l):
    cHerm (complexBasis0 hl) (complexBasis0 hl)=1 ∧
    cHerm (complexBasis1 hl) (complexBasis1 hl)=1 ∧
    cHerm (complexBasis0 hl) (complexBasis1 hl)=0:=by
  classical
  have hne:(⟨0,by omega⟩:Fin l)≠⟨1,by omega⟩:=by intro h; have := congrArg Fin.val h; simp at this
  simp [cHerm,complexBasis0,complexBasis1,hne.symm]

theorem complex_base_pair {l:ℕ} (hl:2≤l):
    OnSphere (complexBaseX hl) ∧ dot (complexBaseE hl) (complexBaseE hl)=1 ∧
    Tangent (complexBaseX hl) (complexBaseE hl) ∧ dot (cVertical (complexBaseX hl)) (complexBaseE hl)=0:=by
  obtain ⟨hX,hE,hXE⟩:=complex_basis_pair hl
  refine ⟨?_,?_,?_,?_⟩
  · change dot (cToReal (complexBasis0 hl)) (cToReal (complexBasis0 hl))=1
    rw [←cHerm_real_dot,hX];rfl
  · rw [complexBaseE,←cHerm_real_dot,hE];rfl
  · change dot (cToReal (complexBasis0 hl)) (cToReal (complexBasis1 hl))=0
    rw [←cHerm_real_dot,hXE];rfl
  · rw [←cHerm_im_vertical,complexBaseX,complexBaseE,c_complex_roundtrip,c_complex_roundtrip,hXE];rfl

def complexProfileRepresentative {l:ℕ} (hl:2≤l) (s:ℝ):Vec (CIndex l):=
  s • cVertical (complexBaseX hl)+Real.sqrt (1-s^2) • complexBaseE hl

theorem complex_profile_representative {l:ℕ} (hl:2≤l) (s:ℝ) (hs:|s|≤1):
    let y:=complexProfileRepresentative hl s
    Tangent (complexBaseX hl) y ∧ dot y y=1 ∧ dot y (cVertical (complexBaseX hl))=s:=by
  obtain ⟨hX,hE,hXE,hJE⟩:=complex_base_pair hl
  have hJ:=cVertical_preserves_dot (complexBaseX hl) (complexBaseX hl)
  have hS:0≤1-s^2:=by nlinarith [abs_le.mp hs]
  have hSq:=Real.sq_sqrt hS
  unfold complexProfileRepresentative
  refine ⟨?_,?_,?_⟩
  · unfold Tangent;rw [dotAddRight,dotSmulRight,dotSmulRight,cVertical_orthogonal,hXE];ring
  · rw [dotAddLeft,dotAddRight,dotAddRight,dotSmulLeft,dotSmulLeft,dotSmulLeft,dotSmulLeft,
      dotSmulRight,dotSmulRight,dotSmulRight,dotSmulRight,hJ,hX,hE,hJE,dotSwapActual (complexBaseE hl) (cVertical (complexBaseX hl)),hJE]
    nlinarith
  · rw [dotAddLeft,dotSmulLeft,dotSmulLeft,hJ,hX,dotSwapActual (complexBaseE hl) (cVertical (complexBaseX hl)),hJE];ring

def actualComplexPhi {l:ℕ} (hl:2≤l) (F:SphereMetric (CIndex l)) (s:ℝ):ℝ:=
  support F.F (complexBaseX hl) (complexProfileRepresentative hl s)

theorem complex_vertical_parameter_bound {l:ℕ} (x y:Vec (CIndex l)) (hx:OnSphere x) (hy:dot y y=1):
    |dot y (cVertical x)|≤1:=by
  let s:=dot y (cVertical x)
  have H:=roundDotSelfNonneg (y-s • cVertical x)
  rw [dotSubLeft,dotSubRight,dotSubRight,dotSmulLeft,dotSmulRight,dotSmulRight,dotSmulLeft,
    cVertical_preserves_dot,hx,hy,dotSwapActual (cVertical x) y] at H
  change 0≤1-s*s-(s*s-s*(s*1)) at H
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem actual_complex_unit_profile {l:ℕ} (hl:2≤l) (special:Bool)
    (hls:special=true→3≤l) (F:SphereMetric (CIndex l)) (hF:ComplexStandardInvariant special F)
    (x n:Vec (CIndex l)) (hx:OnSphere x) (hn:Tangent x n) (hUnit:dot n n=1):
    support F.F x n=actualComplexPhi hl F (dot n (cVertical x)):=by
  let x0:=complexBaseX hl
  let s:=dot n (cVertical x)
  let p:=complexProfileRepresentative hl s
  obtain ⟨hx0,_,_,_⟩:=complex_base_pair hl
  have hxC:cHerm (cFromReal x) (cFromReal x)=1:=by rw [cHerm_self_real,c_real_roundtrip,hx];norm_num
  have hx0C:cHerm (cFromReal x0) (cFromReal x0)=1:=by rw [cHerm_self_real,c_real_roundtrip,hx0];norm_num
  obtain ⟨A,hA,hd,hAx⟩:=complexStandard_transitive special (fun h=>by have:=hls h;omega)
    (cFromReal x) (cFromReal x0) hxC hx0C
  let y:=complexMatrixAct A n
  have hax:complexMatrixAct A x=x0:=by unfold complexMatrixAct;rw [hAx,c_real_roundtrip]
  have hyc:cFromReal y=A.mulVec (cFromReal n):=by unfold y complexMatrixAct;rw [c_complex_roundtrip]
  have hy:Tangent x0 y:=by rw [←hax];exact (complexUnitary_real_pairing A hA x n).trans hn
  have hyU:dot y y=1:=(complexUnitary_real_pairing A hA n n).trans hUnit
  have hVert:dot y (cVertical x0)=s:=by rw [←hax,←complexMatrixAct_vertical,complexUnitary_real_pairing A hA]
  obtain ⟨hp,hpU,hpV⟩:=complex_profile_representative hl s (complex_vertical_parameter_bound x n hx hUnit)
  have H:cHerm (cFromReal x0) (cFromReal y)=cHerm (cFromReal x0) (cFromReal p):=by
    rw [cHerm_tangent_formula _ _ hy,cHerm_tangent_formula _ _ hp,hVert,hpV]
  have h1:cHerm (cFromReal y) (cFromReal y)=1:=by rw [cHerm_self_real,c_real_roundtrip,hyU];norm_num
  have h2:cHerm (cFromReal p) (cFromReal p)=1:=by rw [cHerm_self_real,c_real_roundtrip,hpU];norm_num
  obtain ⟨B,hB,hBd,hBx,hBy⟩:=complexUnitary_isotropy_transitive special hls (cFromReal x0) (cFromReal y) (cFromReal p) h1 h2 H
  have hb0:complexMatrixAct B x0=x0:=by unfold complexMatrixAct;rw [hBx,c_real_roundtrip]
  have hby:complexMatrixAct B y=p:=by unfold complexMatrixAct;rw [hBy,c_real_roundtrip]
  have h1':=complex_support_invariant special F hF A hA hd x n hx
  have h2':=complex_support_invariant special F hF B hB hBd x0 y hx0
  rw [hax] at h1';rw [hb0,hby] at h2'
  exact h1'.symm.trans h2'.symm

theorem actual_complex_support_profile {l:ℕ} (hl:2≤l) (special:Bool) (hls:special=true→3≤l)
    (F:SphereMetric (CIndex l)) (hF:ComplexStandardInvariant special F)
    (x p:Vec (CIndex l)) (hx:OnSphere x) (hp:Tangent x p) (hpn:p≠0):
    support F.F x p=roundLength p*actualComplexPhi hl F (dot ((roundLength p)⁻¹ • p) (cVertical x)):=by
  let R:=roundLength p
  let n:=R⁻¹ • p
  have hR:=roundLengthPositive p hpn
  have hn:Tangent x n:=tangentScaled x p _ hp
  have hN:dot n n=1:=normalizedRoundDirection p hpn
  have hn0:n≠0:=smul_ne_zero (inv_ne_zero hR.ne') hpn
  have H:=actual_complex_unit_profile hl special hls F hF x n hx hn hN
  have hpN:R • n=p:=by unfold n;rw [smul_smul,mul_inv_cancel₀ hR.ne',one_smul]
  conv_lhs => rw [←hpN,supportHomogeneousPositive F x n R hR hx hn hn0,H]

theorem actual_complex_profile_smooth {l:ℕ} (hl:2≤l) (F:SphereMetric (CIndex l)) (s:ℝ) (hs:|s|<1):
    ContDiffAt ℝ ∞ (actualComplexPhi hl F) s:=by
  let p:=complexProfileRepresentative hl
  obtain ⟨hx,_,_,_⟩:=complex_base_pair hl
  obtain ⟨hp,hpU,_⟩:=complex_profile_representative hl s hs.le
  have hp0:p s≠0:=by intro H;unfold p at H;rw [H] at hpU;simp [dot] at hpU
  have hf:=actualAmbientSupportSmooth F (complexBaseX hl) (p s) hx hp hp0
  have hS:0<1-s^2:=by nlinarith [abs_lt.mp hs]
  have hP:ContDiffAt ℝ ∞ p s:=by
    unfold p complexProfileRepresentative
    exact (contDiffAt_id.smul contDiffAt_const).add (((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt hS.ne').smul contDiffAt_const)
  exact hf.comp s hP

end
end HomogeneousRanders
