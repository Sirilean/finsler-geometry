import HomogeneousRanders.ActualSphereActionComplexLogLift

/-! The once-around circle loop is not contractible even in
the punctured plane. The explicit lift would have terminal
imaginary values 0 and 2π while every value is an integral
multiple of 2π, contradicting the intermediate value theorem. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology

def actualCircleLoopLog (t:unitInterval):ℂ:=
  (2*(Real.pi:ℂ)*(t.val:ℂ))*Complex.I

def actualCircleLoop (t:unitInterval):ℂ:=Complex.exp (actualCircleLoopLog t)

theorem actualCircleLoopLog_continuous:Continuous actualCircleLoopLog:=by
  unfold actualCircleLoopLog
  fun_prop

theorem actualCircleLoop_at_zero:actualCircleLoop 0=1:=by
  simp [actualCircleLoop,actualCircleLoopLog]

theorem actualCircleLoop_at_one:actualCircleLoop 1=1:=by
  unfold actualCircleLoop actualCircleLoopLog
  rw [Complex.exp_eq_one_iff]
  refine ⟨1,?_⟩
  push_cast
  simp

theorem actualCircleLoop_no_nonzero_contraction
    (F:unitInterval×unitInterval→ℂ) (hF:Continuous F) (hn:∀ p,F p≠0)
    (h0:∀ t,F (0,t)=actualCircleLoop t)
    (h1:∀ t,F (1,t)=1)
    (hL:∀ s,F (s,0)=1) (hR:∀ s,F (s,1)=1):False:=by
  obtain ⟨L,hLc,hLE,hL0,hLstat⟩:=actualCStar_logHomotopyLift F hF hn
    actualCircleLoopLog actualCircleLoopLog_continuous (fun t=>(h0 t).symm)
  have he0:L (1,0)=0:=by
    rw [hLstat 0 (fun t=>(hL t).trans (hL 0).symm) 1]
    simp [actualCircleLoopLog]
  have he1:L (1,1)=2*(Real.pi:ℂ)*Complex.I:=by
    rw [hLstat 1 (fun t=>(hR t).trans (hR 0).symm) 1]
    simp [actualCircleLoopLog]
  let g:=fun t:unitInterval=>(L (1,t)).im/(2*Real.pi)
  have hg:Continuous g:=(Complex.continuous_im.comp (hLc.comp
    (continuous_const.prodMk continuous_id))).div_const _
  have hg0:g 0=0:=by simp [g,he0]
  have hg1:g 1=1:=by
    unfold g
    rw [he1]
    simp [Complex.mul_im,Complex.mul_re]
  obtain ⟨u,hhalf⟩:=intermediate_value_univ (0:unitInterval) 1 hg
    (show (1/2:ℝ)∈Icc (g 0) (g 1) by rw [hg0,hg1];norm_num)
  have hExp:Complex.exp (L (1,u))=1:=(hLE (1,u)).trans (h1 u)
  obtain ⟨k,hk⟩:=Complex.exp_eq_one_iff.mp hExp
  have him:=congrArg Complex.im hk
  simp [Complex.mul_im,Complex.mul_re] at him
  have hden:(2*Real.pi)≠0:=by positivity
  have hh':(L (1,u)).im=1/2*(2*Real.pi):=(div_eq_iff hden).mp hhalf
  have hkReal:(k:ℝ)=1/2:=by
    have hp:=Real.pi_pos
    nlinarith [him,hh']
  have hkInt:(2:ℤ)*k=1:=by
    exact_mod_cast (show (2:ℝ)*(k:ℝ)=1 by linarith)
  omega

end
end HomogeneousRanders
