import HomogeneousRanders.ActualSphereActionCircleLoopObstruction

/-! A nontrivial path-connected subgroup of the unit complex
numbers contains the full circle. Lift a nonconstant path to
real argument, apply intermediate values to obtain a small arc,
and take finite powers. This is the concrete rank-one abelian
subgroup reduction needed for free factor stabilizers. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology

def actualUnitPhase (θ:ℝ):ℂ:=Complex.exp ((θ:ℂ)*Complex.I)

theorem actualUnitPhase_zero:actualUnitPhase 0=1:=by simp [actualUnitPhase]

theorem actualUnitPhase_neg (θ:ℝ):actualUnitPhase (-θ)=(actualUnitPhase θ)⁻¹:=by
  simp [actualUnitPhase,Complex.exp_neg,neg_mul]

theorem actualUnitPhase_add (a b:ℝ):actualUnitPhase (a+b)=actualUnitPhase a*actualUnitPhase b:=by
  simp [actualUnitPhase,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem actualUnitPhase_nat_mul (θ:ℝ) (N:ℕ):actualUnitPhase ((N:ℝ)*θ)=actualUnitPhase θ^N:=by
  induction N with
  | zero=>simp [actualUnitPhase]
  | succ N ih=>
    push_cast
    rw [show ((N:ℝ)+1)*θ=(N:ℝ)*θ+θ by ring,actualUnitPhase_add,ih,pow_succ]

theorem actualComplex_log_unit_re (z:ℂ) (hz:‖Complex.exp z‖=1):z.re=0:=by
  rw [Complex.norm_exp] at hz
  exact Real.exp_injective (hz.trans Real.exp_zero.symm)

theorem actualComplex_eq_phase_from_unit_log (z:ℂ) (hz:‖Complex.exp z‖=1):
    Complex.exp z=actualUnitPhase z.im:=by
  have h: z=(z.im:ℂ)*Complex.I:=by
    apply Complex.ext
    · simp [Complex.mul_re,actualComplex_log_unit_re z hz]
    · simp [Complex.mul_im]
  rw [show actualUnitPhase z.im=Complex.exp ((z.im:ℂ)*Complex.I) from rfl,←h]

variable {G:Type*} [Group G] [TopologicalSpace G] [PathConnectedSpace G]

theorem actualCircleSubgroup_arc (f:G→*ℂˣ)
    (hf:Continuous (fun g:G=>(f g).val))
    (hu:∀ g,‖(f g).val‖=1)
    (g:G) (hg:(f g).val≠1):
    ∃ a:ℝ,0<a∧∀ θ:ℝ,|θ|≤a→∃ h:G,(f h).val=actualUnitPhase θ:=by
  obtain ⟨x,hx⟩:=pathConnectedSpace_iff_eq.mp (inferInstance:PathConnectedSpace G)
  have ha:Joined x (1:G):=by
    change (1:G)∈pathComponent x
    rw [hx];exact mem_univ _
  have hb:Joined x g:=by
    change g∈pathComponent x
    rw [hx];exact mem_univ _
  obtain ⟨p⟩:=ha.symm.trans hb
  let F:=fun q:unitInterval×PUnit.{1}=>(f (p q.1)).val
  have hF:Continuous F:=hf.comp (p.continuous.comp continuous_fst)
  have hn:∀ q,F q≠0:=fun q=>Units.ne_zero _
  obtain ⟨L,hLc,hLE,hL0,_⟩:=actualCStar_logHomotopyLift F hF hn
    (fun _:PUnit.{1}=>(0:ℂ)) continuous_const (fun _=>by simp [F,p.source])
  let l:=fun t:unitInterval=>L (t,PUnit.unit)
  have hl:Continuous l:=hLc.comp (continuous_id.prodMk continuous_const)
  have hl0:l 0=0:=hL0 _
  have he:∀ t,Complex.exp (l t)=(f (p t)).val:=fun t=>hLE (t,PUnit.unit)
  have hPhase:∀ t,(f (p t)).val=actualUnitPhase (l t).im:=by
    intro t
    rw [←he]
    apply actualComplex_eq_phase_from_unit_log
    rw [he]
    exact hu _
  have hz:(l 1).im≠0:=by
    intro hzero
    have h:=hPhase 1
    rw [p.target,hzero,actualUnitPhase_zero] at h
    exact hg h
  let a:=|(l 1).im|
  have hapos:0<a:=abs_pos.mpr hz
  refine ⟨a,hapos,?_⟩
  let q:=fun t:unitInterval=>(l t).im
  have hq:Continuous q:=Complex.continuous_im.comp hl
  have hq0:q 0=0:=by simp [q,hl0]
  have hq1:q 1=(l 1).im:=rfl
  have hPosArc:∀ θ∈Icc (0:ℝ) a,∃ y:G,(f y).val=actualUnitPhase θ:=by
    intro θ hθ
    rcases lt_or_gt_of_ne hz with hneg|hpos
    · have ha':a=-(l 1).im:=abs_of_neg hneg
      obtain ⟨u,heq⟩:=intermediate_value_univ 1 0 hq
        (show -θ∈Icc (q 1) (q 0) by rw [hq0,hq1];constructor <;> linarith [hθ.1,hθ.2])
      have hu':(l u).im= -θ:=heq
      refine ⟨(p u)⁻¹,?_⟩
      rw [map_inv,Units.val_inv_eq_inv_val,hPhase,hu',actualUnitPhase_neg,inv_inv]
    · have ha':a=(l 1).im:=abs_of_pos hpos
      obtain ⟨u,heq⟩:=intermediate_value_univ 0 1 hq
        (show θ∈Icc (q 0) (q 1) by rw [hq0,hq1];constructor <;> linarith [hθ.1,hθ.2])
      have hu':(l u).im=θ:=heq
      exact ⟨p u,by rw [hPhase,hu']⟩
  intro θ hθ
  by_cases h:0≤θ
  · exact hPosArc θ ⟨h,by rwa [abs_of_nonneg h] at hθ⟩
  · have hneg:θ<0:=lt_of_not_ge h
    obtain ⟨y,hy⟩:=hPosArc (-θ) ⟨by linarith,by rwa [abs_of_neg hneg] at hθ⟩
    refine ⟨y⁻¹,?_⟩
    rw [map_inv,Units.val_inv_eq_inv_val,hy,actualUnitPhase_neg,inv_inv]

theorem actualCircleSubgroup_allPhases (f:G→*ℂˣ)
    (hf:Continuous (fun g:G=>(f g).val))
    (hu:∀ g,‖(f g).val‖=1)
    (g:G) (hg:(f g).val≠1):
    ∀ θ:ℝ,∃ h:G,(f h).val=actualUnitPhase θ:=by
  obtain ⟨a,ha,hArc⟩:=actualCircleSubgroup_arc f hf hu g hg
  intro θ
  obtain ⟨N,hN⟩:=exists_nat_gt (|θ|/a)
  have hn:(0:ℝ)<N:=lt_of_le_of_lt (by positivity) hN
  have hθ:|θ/(N:ℝ)|≤a:=by
    rw [abs_div,abs_of_pos hn]
    apply le_of_lt
    apply (div_lt_iff₀ hn).mpr
    have h:=(div_lt_iff₀ ha).mp hN
    linarith
  obtain ⟨y,hy⟩:=hArc (θ/(N:ℝ)) hθ
  refine ⟨y^N,?_⟩
  rw [map_pow,Units.val_pow_eq_pow_val,hy,←actualUnitPhase_nat_mul]
  congr 1
  field_simp [hn.ne']

end
end HomogeneousRanders
