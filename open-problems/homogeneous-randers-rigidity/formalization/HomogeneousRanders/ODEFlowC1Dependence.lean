import HomogeneousRanders.BoundedGlobalODE
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.HeineCantor

/-! The initial-value derivative of an actual solution family. The
remainder bound is obtained on a compact convex region from continuity
of the actual first derivative. The variational equation is treated as
an ordinary differential equation on continuous linear operators. -/
namespace HomogeneousRanders
open Set Filter Topology
open scoped NNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem compactConvexODETaylorRemainder
    (f : E → E) (s : Set E) (hc : IsCompact s) (hs : Convex ℝ s)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hf : ContinuousOn (fderiv ℝ f) s) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ s, ∀ y ∈ s, ‖y-x‖ ≤ δ →
      ‖f y-f x-fderiv ℝ f x (y-x)‖ ≤ ε*‖y-x‖ := by
  obtain ⟨δ,hδ,hδ'⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hc.uniformContinuousOn_of_continuous hf) ε hε
  refine ⟨δ,hδ,?_⟩
  intro x hx y hy hxy
  let S := s ∩ Metric.closedBall x δ
  have hS : Convex ℝ S := hs.inter (convex_closedBall x δ)
  have hxS : x ∈ S := ⟨hx,Metric.mem_closedBall_self hδ.le⟩
  have hyS : y ∈ S := ⟨hy,by simpa [Metric.mem_closedBall,dist_eq_norm] using hxy⟩
  refine hS.norm_image_sub_le_of_norm_fderiv_le' (fun w hw => hd w hw.1)
    (fun w hw => ?_) hxS hyS
  have h := hδ' w hw.1 x hx (Metric.mem_closedBall.mp hw.2)
  simpa [dist_eq_norm] using h

theorem compactConvexODEDerivativeNormBound
    (f : E → E) (s : Set E) (hc : IsCompact s)
    (hf : ContinuousOn (fderiv ℝ f) s) :
    ∃ K : ℝ, 0 < K ∧ ∀ x∈s, ‖fderiv ℝ f x‖ ≤ K := by
  have hcompact : IsCompact ((fun x => ‖fderiv ℝ f x‖) '' s) :=
    hc.image_of_continuousOn (continuous_norm.comp_continuousOn hf)
  obtain ⟨K,hK⟩ := hcompact.bddAbove
  refine ⟨max K 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro x hx
  exact (hK ⟨x,hx,rfl⟩).trans (le_max_left _ _)

theorem actualODEFlowSeparation
    (f : E → E) (s : Set E) (K T : ℝ) (hK : 0≤K)
    (hs : Convex ℝ s) (hd : ∀ x∈s, DifferentiableAt ℝ f x)
    (hb : ∀ x∈s, ‖fderiv ℝ f x‖≤K)
    (u v : ℝ → E)
    (hu : ∀ t∈Icc 0 T, HasDerivAt u (f (u t)) t)
    (hv : ∀ t∈Icc 0 T, HasDerivAt v (f (v t)) t)
    (huS : ∀ t∈Icc 0 T, u t ∈ s)
    (hvS : ∀ t∈Icc 0 T, v t ∈ s)
    (t : ℝ) (ht : t∈Icc 0 T) :
    ‖u t-v t‖≤Real.exp (K*T)*‖u 0-v 0‖ := by
  have hcont : ContinuousOn (fun t => u t-v t) (Icc 0 T) :=
    fun r hr => ((hu r hr).sub (hv r hr)).continuousAt.continuousWithinAt
  have hder : ∀ r∈Ico 0 T, HasDerivWithinAt (fun t => u t-v t)
      (f (u r)-f (v r)) (Ici r) r := by
    intro r hr
    have hr' : r∈Icc 0 T := ⟨hr.1,hr.2.le⟩
    exact ((hu r hr').sub (hv r hr')).hasDerivWithinAt
  have hbound : ∀ r∈Ico 0 T, ‖f (u r)-f (v r)‖ ≤ K*‖u r-v r‖+0 := by
    intro r hr
    have hr' : r∈Icc 0 T := ⟨hr.1,hr.2.le⟩
    simpa using hs.norm_image_sub_le_of_norm_fderiv_le hd hb (hvS r hr') (huS r hr')
  have hG := norm_le_gronwallBound_of_norm_deriv_right_le hcont hder le_rfl hbound t ht
  rw [gronwallBound_ε0,sub_zero] at hG
  calc
    ‖u t-v t‖ ≤ ‖u 0-v 0‖*Real.exp (K*t) := hG
    _ ≤ ‖u 0-v 0‖*Real.exp (K*T) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK)) (norm_nonneg _)
    _ = _ := mul_comm _ _

theorem actualODEVariationalError
    (f : E → E) (s : Set E) (K T η : ℝ) (hK : 0<K) (hη : 0≤η)
    (u v : ℝ → E) (J : ℝ → (E →L[ℝ] E))
    (hu : ∀ t∈Icc 0 T, HasDerivAt u (f (u t)) t)
    (hv : ∀ t∈Icc 0 T, HasDerivAt v (f (v t)) t)
    (hJ : ∀ t∈Icc 0 T, HasDerivAt J ((fderiv ℝ f (v t)).comp (J t)) t)
    (hJ0 : J 0=ContinuousLinearMap.id ℝ E)
    (hvS : ∀ t∈Icc 0 T, v t∈s)
    (hb : ∀ x∈s, ‖fderiv ℝ f x‖≤K)
    (hSep : ∀ t∈Icc 0 T, ‖u t-v t‖≤Real.exp (K*T)*‖u 0-v 0‖)
    (hRem : ∀ t∈Icc 0 T,
      ‖f (u t)-f (v t)-fderiv ℝ f (v t) (u t-v t)‖≤η*‖u t-v t‖)
    (t : ℝ) (ht : t∈Icc 0 T) :
    ‖u t-v t-J t (u 0-v 0)‖≤
      (η*Real.exp (K*T)*‖u 0-v 0‖/K)*(Real.exp (K*(t-0))-1) := by
  let w := u 0-v 0
  let e := fun r => u r-v r-J r w
  let D := fun r => fderiv ℝ f (v r)
  let d := fun r => f (u r)-f (v r)-D r (J r w)
  have hd : ∀ r∈Icc 0 T, HasDerivAt e (d r) r := by
    intro r hr
    have hj := (hJ r hr).clm_apply (hasDerivAt_const r w)
    simpa [e,d,D] using ((hu r hr).sub (hv r hr)).sub hj
  have he0 : e 0=0 := by simp [e,w,hJ0]
  have hb' : ∀ r∈Ico 0 T, ‖d r‖≤K*‖e r‖+η*Real.exp (K*T)*‖w‖ := by
    intro r hr
    have hr' : r∈Icc 0 T := ⟨hr.1,hr.2.le⟩
    let R := f (u r)-f (v r)-D r (u r-v r)
    have heq : d r = D r (e r)+R := by
      simp only [d,e,R,map_sub]
      abel
    rw [heq]
    calc
      ‖D r (e r)+R‖ ≤ ‖D r (e r)‖+‖R‖ := norm_add_le _ _
      _ ≤ ‖D r‖*‖e r‖+η*‖u r-v r‖ :=
        add_le_add ((D r).le_opNorm _) (hRem r hr')
      _ ≤ K*‖e r‖+η*(Real.exp (K*T)*‖w‖) :=
        add_le_add (mul_le_mul_of_nonneg_right (hb _ (hvS r hr')) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (hSep r hr') hη)
      _ = _ := by ring
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hd r ⟨hr.1,hr.2.le⟩).hasDerivWithinAt)
    (show ‖e 0‖ ≤ (0:ℝ) by simp [he0]) hb' t ht
  simpa [gronwallBound,hK.ne',e,w] using hg

/-- Once the ordinary operator-valued linear ODE is solved, its solution
is exactly the initial-value derivative, not an assumed derivative. -/
theorem actualODEFlowHasFDerivAt
    (f : E → E) (s : Set E) (hc : IsCompact s) (hs : Convex ℝ s)
    (hd : ∀ x∈s, DifferentiableAt ℝ f x)
    (hf : ContinuousOn (fderiv ℝ f) s)
    (flow : E → ℝ → E) (p : E) (r T : ℝ) (hr : 0<r) (hT : 0≤T)
    (h0 : ∀ x∈Metric.ball p r, flow x 0=x)
    (hODE : ∀ x∈Metric.ball p r, ∀ t∈Icc 0 T,
      HasDerivAt (flow x) (f (flow x t)) t)
    (hS : ∀ x∈Metric.ball p r, ∀ t∈Icc 0 T, flow x t∈s)
    (J : ℝ → (E →L[ℝ] E))
    (hJ0 : J 0=ContinuousLinearMap.id ℝ E)
    (hJ : ∀ t∈Icc 0 T, HasDerivAt J ((fderiv ℝ f (flow p t)).comp (J t)) t) :
    HasFDerivAt (fun x => flow x T) (J T) p := by
  obtain ⟨K,hK,hKb⟩ := compactConvexODEDerivativeNormBound f s hc hf
  let C := Real.exp (K*T)
  have hC : 0<C := Real.exp_pos _
  have hp : p∈Metric.ball p r := Metric.mem_ball_self hr
  apply hasFDerivAt_iff_isLittleO_nhds_zero.mpr
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  let η := ε*K/(C*(C+1))
  have hη : 0<η := by dsimp [η]; positivity
  obtain ⟨δ,hδ,hRem⟩ := compactConvexODETaylorRemainder f s hc hs hd hf η hη
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨min r (δ/C),lt_min hr (div_pos hδ hC),?_⟩
  intro h hh
  have hhn : ‖h‖<min r (δ/C) := by simpa [dist_eq_norm] using hh
  have hx : p+h∈Metric.ball p r := by
    rw [Metric.mem_ball,dist_eq_norm]
    simpa using (lt_min_iff.mp hhn).1
  have hstart : flow (p+h) 0-flow p 0=h := by rw [h0 _ hx,h0 _ hp]; abel
  have hSep : ∀ t∈Icc 0 T, ‖flow (p+h) t-flow p t‖≤C*‖h‖ := by
    intro t ht
    simpa [C,hstart] using actualODEFlowSeparation f s K T hK.le hs hd hKb
      (flow (p+h)) (flow p) (hODE _ hx) (hODE _ hp) (hS _ hx) (hS _ hp) t ht
  have hclose : C*‖h‖≤δ := by
    have := (lt_div_iff₀ hC).mp (lt_min_iff.mp hhn).2
    simpa [mul_comm] using this.le
  have hTaylor : ∀ t∈Icc 0 T,
      ‖f (flow (p+h) t)-f (flow p t)-fderiv ℝ f (flow p t) (flow (p+h) t-flow p t)‖
        ≤η*‖flow (p+h) t-flow p t‖ :=
    fun t ht => hRem _ (hS _ hp t ht) _ (hS _ hx t ht) ((hSep t ht).trans hclose)
  have hErr := actualODEVariationalError f s K T η hK hη.le
    (flow (p+h)) (flow p) J (hODE _ hx) (hODE _ hp) hJ hJ0 (hS _ hp) hKb
    (fun t ht => by simpa [C,hstart] using hSep t ht)
    hTaylor T ⟨hT,le_rfl⟩
  simp only [hstart,sub_zero] at hErr
  change ‖flow (p+h) T-flow p T-J T h‖ ≤ ε*‖h‖
  apply hErr.trans
  change (η*C*‖h‖/K)*(C-1)≤ε*‖h‖
  have hEq : η*C/K=ε/(C+1) := by
    dsimp [η]
    field_simp
  have hEq' : η*C*‖h‖/K=(ε/(C+1))*‖h‖ := by
    calc
      η*C*‖h‖/K = (η*C/K)*‖h‖ := by ring
      _ = _ := by rw [hEq]
  rw [hEq']
  have hratio : (C-1)/(C+1) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  calc
    ε/(C+1)*‖h‖*(C-1) = (ε*‖h‖)*((C-1)/(C+1)) := by ring
    _ ≤ ε*‖h‖*1 := mul_le_mul_of_nonneg_left hratio (mul_nonneg hε.le (norm_nonneg _))
    _ = _ := mul_one _

/-- Radial truncation is used only to construct the variational solution
on a finite interval, after which Grönwall proves the truncation inactive. -/
def odeRadialTruncation (R : ℝ) (x : E) : E :=
  (R/max R ‖x‖) • x

theorem odeRadialTruncationNorm (R : ℝ) (hR : 0<R) (x : E) :
    ‖odeRadialTruncation R x‖ ≤ ‖x‖ ∧ ‖odeRadialTruncation R x‖ ≤ R := by
  have ha : 0<max R ‖x‖ := hR.trans_le (le_max_left _ _)
  have hc : 0≤R/max R ‖x‖ := (div_pos hR ha).le
  have hc1 : R/max R ‖x‖≤1 := (div_le_one ha).mpr (le_max_left _ _)
  rw [odeRadialTruncation,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]
  exact ⟨by simpa using mul_le_mul_of_nonneg_right hc1 (norm_nonneg x),
    calc
      R/max R ‖x‖*‖x‖≤R/max R ‖x‖*max R ‖x‖ :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hc
      _ = R := div_mul_cancel₀ _ ha.ne'⟩

theorem odeRadialTruncationIdentity (R : ℝ) (hR : 0<R) (x : E)
    (hx : ‖x‖≤R) : odeRadialTruncation R x=x := by
  simp [odeRadialTruncation,max_eq_left hx,hR.ne']

theorem odeRadialTruncationLipschitz (R : ℝ) (hR : 0<R) :
    LipschitzWith 2 (odeRadialTruncation (E:=E) R) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  let a := max R ‖x‖
  let b := max R ‖y‖
  have ha : 0<a := hR.trans_le (le_max_left _ _)
  have hb : 0<b := hR.trans_le (le_max_left _ _)
  have hca : 0≤R/a := (div_pos hR ha).le
  have hca1 : R/a≤1 := (div_le_one ha).mpr (le_max_left _ _)
  have hba : |b-a|≤‖x-y‖ := by
    apply abs_le.mpr
    constructor
    · have hn : ‖x‖≤‖y‖+‖x-y‖ := by
        calc ‖x‖ = ‖(x-y)+y‖ := by rw [sub_add_cancel]
          _ ≤ ‖x-y‖+‖y‖ := norm_add_le _ _
          _ = _ := add_comm _ _
      have h : a≤b+‖x-y‖ := max_le
        (le_trans (le_max_left _ _) (le_add_of_nonneg_right (norm_nonneg _)))
        (le_trans hn (add_le_add_right (le_max_right _ _) _))
      linarith
    · have hn : ‖y‖≤‖x‖+‖x-y‖ := by
        calc ‖y‖ = ‖(y-x)+x‖ := by rw [sub_add_cancel]
          _ ≤ ‖y-x‖+‖x‖ := norm_add_le _ _
          _ = _ := by rw [norm_sub_rev y x,add_comm]
      have h : b≤a+‖x-y‖ := max_le
        (le_trans (le_max_left _ _) (le_add_of_nonneg_right (norm_nonneg _)))
        (le_trans hn (add_le_add_right (le_max_right _ _) _))
      linarith
  have hd : |R/a-R/b| = (R/a)*(|b-a|/b) := by
    rw [show R/a-R/b = (R/a)*((b-a)/b) by field_simp]
    rw [abs_mul,abs_of_nonneg hca,abs_div,abs_of_pos hb]
  have eq : odeRadialTruncation R x-odeRadialTruncation R y =
      (R/a) • (x-y)+(R/a-R/b) • y := by
    change (R/a) • x-(R/b) • y = _
    rw [smul_sub,sub_smul]
    abel
  rw [eq]
  calc
    ‖(R/a) • (x-y)+(R/a-R/b) • y‖ ≤
      ‖(R/a) • (x-y)‖+‖(R/a-R/b) • y‖ := norm_add_le _ _
    _ = (R/a)*‖x-y‖+(R/a)*(|b-a|/b)*‖y‖ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hca,hd]
    _ ≤ ‖x-y‖+‖x-y‖ := by
      apply add_le_add
      · simpa using mul_le_mul_of_nonneg_right hca1 (norm_nonneg (x-y))
      · calc
          (R/a)*(|b-a|/b)*‖y‖≤(R/a)*(|b-a|/b)*b :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
          _ = (R/a)*|b-a| := by rw [mul_assoc,div_mul_cancel₀ _ hb.ne']
          _ ≤ 1*‖x-y‖ := mul_le_mul hca1 hba (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
    _ = _ := by norm_num; ring

/-- Every continuous bounded linear equation has a genuine solution on
a finite time interval, by Picard--Lindelöf for a bounded truncation. -/
theorem actualLinearODEOnFiniteWindow [CompleteSpace E]
    (A : ℝ → E →L[ℝ] E) (T : ℝ) (hT : 0≤T)
    (hA : ContinuousOn A (Icc (-1) (T+1))) (z : E) :
    ∃ u : ℝ → E, u 0=z ∧ ∀ t∈Icc 0 T, HasDerivAt u (A t (u t)) t := by
  have hc : IsCompact ((fun t => ‖A t‖) '' Icc (-1) (T+1)) :=
    isCompact_Icc.image_of_continuousOn (continuous_norm.comp_continuousOn hA)
  obtain ⟨M,hM⟩ := hc.bddAbove
  let K : NNReal := ⟨max M 1,le_trans zero_le_one (le_max_right _ _)⟩
  have hK : ∀ t∈Icc (-1) (T+1), ‖A t‖≤(K:ℝ) :=
    fun t ht => (hM ⟨t,ht,rfl⟩).trans (le_max_left _ _)
  let R : NNReal := ⟨‖z‖*Real.exp ((K:ℝ)*T)+1,by positivity⟩
  have hR : 0<(R:ℝ) := by dsimp [R]; positivity
  let V := fun t x => A t (odeRadialTruncation (R:ℝ) x)
  have hVlip : ∀ t∈Icc (-1) (T+1), LipschitzWith (K*2) (V t) := by
    intro t ht
    have hl : LipschitzWith K (A t) :=
      ContinuousLinearMap.opNorm_le_iff_lipschitz.mp (hK t ht)
    exact hl.comp (odeRadialTruncationLipschitz R hR)
  have hVb : ∀ t∈Icc (-1) (T+1), ∀ x, ‖V t x‖≤((K*R:NNReal):ℝ) := by
    intro t ht x
    calc
      ‖V t x‖≤‖A t‖*‖odeRadialTruncation (R:ℝ) x‖ := (A t).le_opNorm _
      _ ≤ _ := by
        push_cast
        exact mul_le_mul (hK t ht) (odeRadialTruncationNorm _ hR x).2 (norm_nonneg _) K.2
  let τ : NNReal := ⟨T+1,by linarith⟩
  let t₀ : Icc (-1) (T+1) := ⟨0,by constructor <;> linarith⟩
  have hpl : IsPicardLindelof V t₀ z (K*R*τ) 0 (K*R) (K*2) := by
    refine ⟨fun t ht => (hVlip t ht).lipschitzOnWith,?_,fun t ht x _ => hVb t ht x,?_⟩
    · intro x hx
      exact (ContinuousLinearMap.apply ℝ E (odeRadialTruncation (R:ℝ) x)).continuous.comp_continuousOn hA
    · have hm : max (T+1) 1=T+1 := max_eq_left (by linarith)
      simp [τ,t₀,hm]
  obtain ⟨u,hu0,hu⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hdu : ∀ t∈Icc 0 T, HasDerivAt u (V t (u t)) t := by
    intro t ht
    have h1 : -1<t := by linarith [ht.1]
    have h2 : t<T+1 := by linarith [ht.2]
    exact (hu t ⟨h1.le,h2.le⟩).hasDerivAt (Icc_mem_nhds h1 h2)
  have hb : ∀ t∈Ico 0 T, ‖V t (u t)‖≤(K:ℝ)*‖u t‖+0 := by
    intro t ht
    have ht' : t∈Icc (-1) (T+1) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    calc
      ‖V t (u t)‖≤‖A t‖*‖odeRadialTruncation (R:ℝ) (u t)‖ := (A t).le_opNorm _
      _ ≤ _ := by rw [add_zero]; exact mul_le_mul (hK t ht') (odeRadialTruncationNorm _ hR _).1 (norm_nonneg _) K.2
  refine ⟨u,hu0,?_⟩
  intro t ht
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun s hs => (hdu s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hdu s ⟨hs.1,hs.2.le⟩).hasDerivWithinAt)
    (show ‖u 0‖≤‖z‖ by rw [hu0]) hb t ht
  rw [gronwallBound_ε0,sub_zero] at hg
  have hin : ‖u t‖≤(R:ℝ) := calc
    ‖u t‖≤‖z‖*Real.exp ((K:ℝ)*t) := hg
    _ ≤ ‖z‖*Real.exp ((K:ℝ)*T) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 K.2)) (norm_nonneg _)
    _ ≤ _ := by dsimp [R]; linarith
  have he := hdu t ht
  change HasDerivAt u (A t (odeRadialTruncation (R:ℝ) (u t))) t at he
  rwa [odeRadialTruncationIdentity _ hR _ hin] at he

/-- Existence of the exact (untruncated) operator-valued solution. -/
theorem actualODEVariationalExists [CompleteSpace E]
    (A : ℝ → E →L[ℝ] E) (T : ℝ) (hT : 0≤T)
    (hA : ContinuousOn A (Icc (-1) (T+1))) :
    ∃ J : ℝ → (E →L[ℝ] E), J 0=ContinuousLinearMap.id ℝ E ∧
      ∀ t∈Icc 0 T, HasDerivAt J ((A t).comp (J t)) t := by
  let B := fun t => ContinuousLinearMap.compL ℝ E E E (A t)
  have hB : ContinuousOn B (Icc (-1) (T+1)) :=
    (ContinuousLinearMap.compL ℝ E E E).continuous.comp_continuousOn hA
  obtain ⟨J,hJ0,hJ⟩ := actualLinearODEOnFiniteWindow B T hT hB (ContinuousLinearMap.id ℝ E)
  exact ⟨J,hJ0,fun t ht => by simpa [B] using hJ t ht⟩

theorem actualODEVariationalExistsOnClosed [CompleteSpace E]
    (A : ℝ → E →L[ℝ] E) (T : ℝ) (hT : 0≤T)
    (hA : ContinuousOn A (Icc 0 T)) :
    ∃ J : ℝ → (E →L[ℝ] E), J 0=ContinuousLinearMap.id ℝ E ∧
      ∀ t∈Icc 0 T, HasDerivAt J ((A t).comp (J t)) t := by
  let c := fun t : ℝ => max 0 (min T t)
  have hc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  have hcI : ∀ t : ℝ, c t∈Icc 0 T := fun t =>
    ⟨le_max_left _ _,max_le hT (min_le_left _ _)⟩
  have hcid : ∀ t∈Icc 0 T, c t=t := fun t ht => by
    simp [c,min_eq_right ht.2,max_eq_right ht.1]
  have hB : ContinuousOn (fun t => A (c t)) (Icc (-1) (T+1)) :=
    hA.comp hc.continuousOn (fun t _ => hcI t)
  obtain ⟨J,hJ0,hJ⟩ := actualODEVariationalExists (fun t => A (c t)) T hT hB
  exact ⟨J,hJ0,fun t ht => by simpa [hcid t ht] using hJ t ht⟩

theorem actualODEVariationalNorm
    (A : ℝ → E →L[ℝ] E) (K T : ℝ) (hK : 0≤K)
    (hA : ∀ t∈Icc 0 T, ‖A t‖≤K)
    (J : ℝ → E →L[ℝ] E)
    (hJ0 : J 0=ContinuousLinearMap.id ℝ E)
    (hJ : ∀ t∈Icc 0 T, HasDerivAt J ((A t).comp (J t)) t)
    (t : ℝ) (ht : t∈Icc 0 T) :
    ‖J t‖ ≤ Real.exp (K*T) := by
  have hb : ∀ t∈Ico 0 T, ‖(A t).comp (J t)‖ ≤ K*‖J t‖+0 := by
    intro t ht
    rw [add_zero]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hA t ⟨ht.1,ht.2.le⟩) (norm_nonneg _))
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun r hr => (hJ r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hJ r ⟨hr.1,hr.2.le⟩).hasDerivWithinAt)
    (show ‖J 0‖≤(1:ℝ) by rw [hJ0]; exact ContinuousLinearMap.norm_id_le)
    hb t ht
  rw [gronwallBound_ε0,one_mul,sub_zero] at hg
  exact hg.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK))

theorem actualODEVariationalSeparation
    (A B : ℝ → E →L[ℝ] E) (K T η : ℝ) (hK : 0<K) (hη : 0≤η)
    (hA : ∀ t∈Icc 0 T, ‖A t‖≤K)
    (hB : ∀ t∈Icc 0 T, ‖B t‖≤K)
    (hAB : ∀ t∈Icc 0 T, ‖A t-B t‖≤η)
    (J L : ℝ → E →L[ℝ] E)
    (hJ0 : J 0=ContinuousLinearMap.id ℝ E)
    (hL0 : L 0=ContinuousLinearMap.id ℝ E)
    (hJ : ∀ t∈Icc 0 T, HasDerivAt J ((A t).comp (J t)) t)
    (hL : ∀ t∈Icc 0 T, HasDerivAt L ((B t).comp (L t)) t)
    (t : ℝ) (ht : t∈Icc 0 T) :
    ‖J t-L t‖ ≤ (η*Real.exp (K*T)/K)*(Real.exp (K*t)-1) := by
  let d := fun t => (A t).comp (J t)-(B t).comp (L t)
  have hd : ∀ r∈Icc 0 T, HasDerivAt (fun t => J t-L t) (d r) r :=
    fun r hr => (hJ r hr).sub (hL r hr)
  have hb : ∀ r∈Ico 0 T, ‖d r‖≤K*‖J r-L r‖+η*Real.exp (K*T) := by
    intro r hr
    have hr' : r∈Icc 0 T := ⟨hr.1,hr.2.le⟩
    have heq : d r=(A r).comp (J r-L r)+(A r-B r).comp (L r) := by
      ext v
      simp only [d,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
        ContinuousLinearMap.comp_apply,map_sub]
      abel
    rw [heq]
    calc
      _ ≤ ‖(A r).comp (J r-L r)‖+‖(A r-B r).comp (L r)‖ := norm_add_le _ _
      _ ≤ ‖A r‖*‖J r-L r‖+‖A r-B r‖*‖L r‖ :=
        add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_right (hA r hr') (norm_nonneg _))
        (mul_le_mul (hAB r hr') (actualODEVariationalNorm B K T hK.le hB L hL0 hL r hr')
          (norm_nonneg _) hη)
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hd r ⟨hr.1,hr.2.le⟩).hasDerivWithinAt)
    (show ‖J 0-L 0‖≤(0:ℝ) by simp [hJ0,hL0]) hb t ht
  simpa [gronwallBound,hK.ne'] using hg

/-- Finite-time initial-value maps are C¹, and the derivative is supplied
by the genuine variational equation. Only a compact convex region
containing the actual solution family is required. -/
theorem actualODEFlowC1 [CompleteSpace E]
    (f : E → E) (s : Set E) (hc : IsCompact s) (hs : Convex ℝ s)
    (hd : ∀ x∈s, DifferentiableAt ℝ f x)
    (hf : ContinuousOn (fderiv ℝ f) s)
    (flow : E → ℝ → E) (U : Set E) (hU : IsOpen U) (T : ℝ) (hT : 0≤T)
    (h0 : ∀ x∈U, flow x 0=x)
    (hODE : ∀ x∈U, ∀ t∈Icc 0 T, HasDerivAt (flow x) (f (flow x t)) t)
    (hS : ∀ x∈U, ∀ t∈Icc 0 T, flow x t∈s) :
    ∃ J : E → ℝ → (E →L[ℝ] E),
      (∀ x∈U, J x 0=ContinuousLinearMap.id ℝ E) ∧
      (∀ x∈U, ∀ t∈Icc 0 T,
        HasDerivAt (J x) ((fderiv ℝ f (flow x t)).comp (J x t)) t) ∧
      (∀ x∈U, HasFDerivAt (fun y => flow y T) (J x T) x) ∧
      ContDiffOn ℝ 1 (fun x => flow x T) U := by
  classical
  let A := fun x t => fderiv ℝ f (flow x t)
  have hExist : ∀ x : E, x∈U →
      ∃ J : ℝ → E →L[ℝ] E, J 0=ContinuousLinearMap.id ℝ E ∧
        ∀ t∈Icc 0 T, HasDerivAt J ((A x t).comp (J t)) t := by
    intro x hx
    exact actualODEVariationalExistsOnClosed (A x) T hT
      (hf.comp (fun t ht => (hODE x hx t ht).continuousAt.continuousWithinAt) (hS x hx))
  let J := fun x : E => if h : x∈U then Classical.choose (hExist x h) else fun _ => 0
  have hJ0 : ∀ x∈U, J x 0=ContinuousLinearMap.id ℝ E := by
    intro x hx
    simp only [J,dif_pos hx]
    exact (Classical.choose_spec (hExist x hx)).1
  have hJ : ∀ x∈U, ∀ t∈Icc 0 T, HasDerivAt (J x) ((A x t).comp (J x t)) t := by
    intro x hx
    simp only [J,dif_pos hx]
    exact (Classical.choose_spec (hExist x hx)).2
  have hJD : ∀ x∈U, HasFDerivAt (fun y => flow y T) (J x T) x := by
    intro x hx
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
    exact actualODEFlowHasFDerivAt f s hc hs hd hf flow x r T hr hT
      (fun y hy => h0 y (hball hy)) (fun y hy => hODE y (hball hy))
      (fun y hy => hS y (hball hy)) (J x) (hJ0 x hx) (hJ x hx)
  refine ⟨J,hJ0,hJ,hJD,?_⟩
  obtain ⟨K,hK,hKb⟩ := compactConvexODEDerivativeNormBound f s hc hf
  let C := Real.exp (K*T)
  have hC : 0<C := Real.exp_pos _
  have hJC : ContinuousOn (fun x => J x T) U := by
    apply Metric.continuousOn_iff.mpr
    intro x hx ε hε
    let η := ε*K/(2*C*(C+1))
    have hη : 0<η := by dsimp [η]; positivity
    obtain ⟨δ,hδ,hδ'⟩ := Metric.uniformContinuousOn_iff_le.mp
      (hc.uniformContinuousOn_of_continuous hf) η hη
    refine ⟨δ/C,div_pos hδ hC,?_⟩
    intro y hy hyclose
    have hclose : C*‖y-x‖≤δ := by
      rw [dist_eq_norm] at hyclose
      simpa [mul_comm] using ((lt_div_iff₀ hC).mp hyclose).le
    have hAB : ∀ t∈Icc 0 T, ‖A y t-A x t‖≤η := by
      intro t ht
      have sep := actualODEFlowSeparation f s K T hK.le hs hd hKb (flow y) (flow x)
        (hODE y hy) (hODE x hx) (hS y hy) (hS x hx) t ht
      rw [h0 y hy,h0 x hx] at sep
      have hdist : dist (flow y t) (flow x t)≤δ := by
        rw [dist_eq_norm]
        exact sep.trans hclose
      simpa [A,dist_eq_norm] using hδ' _ (hS y hy t ht) _ (hS x hx t ht) hdist
    have hsep := actualODEVariationalSeparation (A y) (A x) K T η hK hη.le
      (fun t ht => hKb _ (hS y hy t ht)) (fun t ht => hKb _ (hS x hx t ht)) hAB
      (J y) (J x) (hJ0 y hy) (hJ0 x hx) (hJ y hy) (hJ x hx) T ⟨hT,le_rfl⟩
    rw [dist_eq_norm]
    apply hsep.trans_lt
    change (η*C/K)*(C-1)<ε
    have heq : η*C/K=ε/(2*(C+1)) := by dsimp [η]; field_simp
    rw [heq]
    have hratio : (C-1)/(2*(C+1))<1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    calc
      ε/(2*(C+1))*(C-1)=ε*((C-1)/(2*(C+1))) := by ring
      _ < ε*1 := mul_lt_mul_of_pos_left hratio hε
      _ = ε := mul_one _
  have hDfEq : ∀ x∈U, fderiv ℝ (fun y => flow y T) x=J x T :=
    fun x hx => (hJD x hx).fderiv
  have hDf : ContinuousOn (fderiv ℝ (fun y => flow y T)) U :=
    hJC.congr (fun x hx => hDfEq x hx)
  have hD : DifferentiableOn ℝ (fun y => flow y T) U :=
    fun x hx => (hJD x hx).differentiableAt.differentiableWithinAt
  change ContDiffOn ℝ ((0:WithTop ℕ∞)+1) (fun x => flow x T) U
  exact (contDiffOn_succ_iff_fderiv_of_isOpen hU).mpr
    ⟨hD,by simp,contDiffOn_zero.mpr hDf⟩

/-- The compact-region hypothesis of the preceding theorem follows
locally from the actual Picard solution and its joint continuity.
This provides the genuine smooth local-flow entrance used in charts. -/
theorem actualLocalC1ODEFlow [CompleteSpace E] [ProperSpace E]
    (f : E → E) (p : E) (hf : ContDiffAt ℝ 1 f p) :
    ∃ r > 0, ∃ ε > 0, ∃ flow : E → ℝ → E,
      (∀ x∈Metric.ball p r, flow x 0=x) ∧
      (∀ x∈Metric.ball p r, ∀ t∈Icc (-ε) ε, HasDerivAt (flow x) (f (flow x t)) t) ∧
      (∀ T∈Icc 0 ε, ∃ J : E → ℝ → E →L[ℝ] E,
        (∀ x∈Metric.ball p r, J x 0=ContinuousLinearMap.id ℝ E) ∧
        (∀ x∈Metric.ball p r, ∀ t∈Icc 0 T,
          HasDerivAt (J x) ((fderiv ℝ f (flow x t)).comp (J x t)) t) ∧
        (∀ x∈Metric.ball p r, HasFDerivAt (fun y => flow y T) (J x T) x) ∧
        ContDiffOn ℝ 1 (fun x => flow x T) (Metric.ball p r)) := by
  obtain ⟨V,hVo,hpV,hV⟩ := hf.contDiffOn' le_rfl (by simp)
  simp only [Set.insert_eq_of_mem (Set.mem_univ p),Set.univ_inter] at hV
  obtain ⟨R,hR,hRV⟩ := Metric.mem_nhds_iff.mp (hVo.mem_nhds hpV)
  let S := Metric.closedBall p (R/2)
  have hSV : S⊆V := by
    intro y hy
    apply hRV
    have hy' : dist y p≤R/2 := Metric.mem_closedBall.mp hy
    exact Metric.mem_ball.mpr (by linarith)
  have hSc : IsCompact S := isCompact_closedBall _ _
  have hSconv : Convex ℝ S := convex_closedBall _ _
  have hSd : ∀ y∈S, DifferentiableAt ℝ f y :=
    fun y hy => (hV y (hSV hy)).contDiffAt (hVo.mem_nhds (hSV hy)) |>.differentiableAt_one
  have hSf : ContinuousOn (fderiv ℝ f) S :=
    (hV.continuousOn_fderiv_of_isOpen hVo le_rfl).mono hSV
  obtain ⟨a,ha,b,r,L,K,hr,hpl⟩ := IsPicardLindelof.of_contDiffAt_one hf 0
  obtain ⟨Φ,hΦ,hΦc⟩ := hpl.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hr' : 0<(r:ℝ) := by exact_mod_cast hr
  have hpR : p∈Metric.closedBall p (r:ℝ) := Metric.mem_closedBall_self r.2
  have hΦ0 : Φ (p,0)=p := (hΦ p hpR).1
  have hD : Metric.closedBall p (r:ℝ) ×ˢ Icc (0-a) (0+a) ∈ nhds (p,(0:ℝ)) :=
    prod_mem_nhds (Metric.closedBall_mem_nhds _ hr')
      (Icc_mem_nhds (by linarith) (by linarith))
  have hΦat : ContinuousAt Φ (p,0) :=
    (hΦc (p,0) ⟨hpR,by constructor <;> linarith⟩).continuousAt hD
  obtain ⟨d,hd,hd'⟩ := Metric.continuousAt_iff.mp hΦat (R/2) (by positivity)
  let ρ := min ((r:ℝ)/2) (d/2)
  let ε := min (a/2) (d/2)
  have hρ : 0<ρ := lt_min (by positivity) (by positivity)
  have hε : 0<ε := lt_min (by positivity) (by positivity)
  have hρr : ρ<(r:ℝ) := (min_le_left _ _).trans_lt (by linarith)
  have hερ : ε<a := (min_le_left _ _).trans_lt (by linarith)
  have hρd : ρ<d := (min_le_right _ _).trans_lt (by linarith)
  have hεd : ε<d := (min_le_right _ _).trans_lt (by linarith)
  let flow := fun (x : E) (t : ℝ) => Φ (x,t)
  have hxR : ∀ x∈Metric.ball p ρ, x∈Metric.closedBall p (r:ℝ) :=
    fun x hx => Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hx).trans hρr).le
  have h0 : ∀ x∈Metric.ball p ρ, flow x 0=x := fun x hx => (hΦ x (hxR x hx)).1
  have hODE : ∀ x∈Metric.ball p ρ, ∀ t∈Icc (-ε) ε,
      HasDerivAt (flow x) (f (flow x t)) t := by
    intro x hx t ht
    have h1 : 0-a<t := by linarith [ht.1]
    have h2 : t<0+a := by linarith [ht.2]
    exact ((hΦ x (hxR x hx)).2 t ⟨h1.le,h2.le⟩).hasDerivAt (Icc_mem_nhds h1 h2)
  have hStay : ∀ x∈Metric.ball p ρ, ∀ t∈Icc (-ε) ε, flow x t∈S := by
    intro x hx t ht
    have hdist : dist (x,t) (p,(0:ℝ))<d := by
      rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero]
      exact ⟨(Metric.mem_ball.mp hx).trans hρd,(abs_le.mpr ht).trans_lt hεd⟩
    have h := hd' hdist
    rw [hΦ0] at h
    exact Metric.mem_closedBall.mpr h.le
  refine ⟨ρ,hρ,ε,hε,flow,h0,hODE,?_⟩
  intro T hT
  have hsub : Icc 0 T⊆Icc (-ε) ε := fun t ht =>
    ⟨by linarith [ht.1],ht.2.trans hT.2⟩
  exact actualODEFlowC1 f S hSc hSconv hSd hSf flow (Metric.ball p ρ)
    Metric.isOpen_ball T hT.1 h0
    (fun x hx t ht => hODE x hx t (hsub ht))
    (fun x hx t ht => hStay x hx t (hsub ht))

end
end HomogeneousRanders
