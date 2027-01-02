import HomogeneousRanders.AbstractActualRadialShortFlow

/-! The actual signed radial exponential is a local open
embedding at zero, by the true near-identity estimate on one
coordinate chart. The signed time is independent of the
positive homogeneous gauge, so this also applies to the
nonreversible reverse exponential without a reversed norm
identification. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))
  (i : I) (q : (A.chart i).target)
  (u₀ : AbstractGaugeUnit (abstractAtlasGauge A i q))

def abstractActualSignedExp (σ : ℝ) (w : Vec (Fin n)) : M :=
  abstractUnitStateBase A (G.flow (σ*(abstractAtlasGauge A i q).N w)
    (abstractActualRadialInitial A i q u₀ w))

theorem abstractActualSignedExpZero (σ : ℝ) :
    abstractActualSignedExp A G i q u₀ σ 0=(A.chart i).symm q.val := by
  unfold abstractActualSignedExp
  rw [(abstractAtlasGauge A i q).zeroN,mul_zero,G.initial,abstractActualRadialInitialBase]

theorem abstractActualZeroExponentialOpen (hn : 2≤n) (σ : ℝ) (hσ : |σ|=1) :
    ∃ r>0,IsOpenEmbedding ({w : Vec (Fin n) | (abstractAtlasGauge A i q).N w<r}.restrict
      (abstractActualSignedExp A G i q u₀ σ)) := by
  let E := Vec (Fin n)
  let N := abstractAtlasGauge A i q
  obtain ⟨a,ha,hLo⟩ := abstractGaugeCoercive (by omega : 1≤n) N
  obtain ⟨C,hC,hUp,hLip⟩ := abstractGaugeSmoothLipschitz (by omega : 1≤n) N
    (fun w hw=>(A.normSlitSmooth i q.val w q.property hw).comp w
      (by fun_prop : ContDiffAt ℝ ∞ (fun z : E=>(q.val,z)) w))
  obtain ⟨ε,hε,F,L,B,hF,hL,hB,Φ,h0,hODE,hEq⟩ := abstractActualRadialShortFlow A G (by omega : 1≤n) i q
  let Fs := fun z=>σ • F z
  let pos := fun (u : E) (t : ℝ)=>(Φ (q.val,u) (σ*t)).1
  let vel := fun (u : E) (t : ℝ)=>(Φ (q.val,u) (σ*t)).2
  let acc := fun (u : E) (t : ℝ)=>(Fs (Φ (q.val,u) (σ*t))).2
  let P := ContinuousLinearMap.id ℝ E
  let K := (L:ℝ)*Real.exp (L:ℝ)
  have hK : 0≤K := by dsimp [K];positivity
  have hFs : LipschitzWith L Fs := LipschitzWith.of_dist_le_mul (by
    intro x y
    change dist (σ • F x) (σ • F y)≤_
    rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,hσ,one_mul,←dist_eq_norm]
    exact hL.dist_le_mul _ _)
  have hD (u : E) (t : ℝ) :
      HasDerivAt (fun s=>Φ (q.val,u) (σ*s)) (Fs (Φ (q.val,u) (σ*t))) t := by
    simpa only [Fs,mul_one] using (hODE (q.val,u) (σ*t)).scomp t ((hasDerivAt_id t).const_mul σ)
  have hacc : ∀ u t,‖acc u t‖≤(B:ℝ) := by
    intro u t
    have h := norm_snd_le (Fs (Φ (q.val,u) (σ*t)))
    unfold acc
    apply h.trans
    unfold Fs
    rw [norm_smul,Real.norm_eq_abs,hσ,one_mul]
    exact hB _
  have haccd : ∀ u v,∀ t∈Icc (0:ℝ) 1,‖acc u t-acc v t‖≤K*‖u-v‖ := by
    intro u v t ht
    have hh := radialActualAccelerationDifference Fs L hFs
      (fun s=>Φ (q.val,u) (σ*s)) (fun s=>Φ (q.val,v) (σ*s)) 1
      (fun r _=>hD u r) (fun r _=>hD v r) t ht
    have he : ‖(q.val,u)-(q.val,v)‖=‖u-v‖ := by
      rw [Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    simp only [mul_one,mul_zero,h0,he] at hh
    exact (norm_snd_le (Fs (Φ (q.val,u) (σ*t))-Fs (Φ (q.val,v) (σ*t)))).trans hh
  let r := min (ε/2) (min 1 (1/(4*((B:ℝ)*C+K*(1+C/a)+1))))
  have hr : 0<r := lt_min (by positivity) (lt_min zero_lt_one (by positivity))
  have hrε : r<ε := (min_le_left _ _).trans_lt (by linarith)
  have hr1 : r≤1 := (min_le_right _ _).trans (min_le_left _ _)
  have hrC : ‖P‖*r*((B:ℝ)*C+K*(1+C/a))≤((1/2:NNReal):ℝ) := by
    have hh := (le_div_iff₀ (by positivity : 0<4*((B:ℝ)*C+K*(1+C/a)+1))).mp
      ((min_le_right _ _).trans (min_le_right _ _) : r≤_)
    have hp : ‖P‖≤1 := ContinuousLinearMap.norm_id_le
    have hx : 0≤r*((B:ℝ)*C+K*(1+C/a)) := by positivity
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_right hp hx).trans
    rw [one_mul];norm_num
    unfold r at *
    nlinarith
  have hpos : ∀ u,N.N u=1→∀ t∈Icc 0 r,HasDerivAt (pos u) (σ • vel u t) t := by
    intro u hu t ht
    let v : AbstractGaugeUnit N := ⟨u,hu⟩
    have htime : σ*t∈Ioo (-ε) ε := by
      have h : |σ*t|<ε := by rw [abs_mul,hσ,one_mul,abs_of_nonneg ht.1];exact ht.2.trans_lt hrε
      exact abs_lt.mp h
    have he := hEq v (σ*t) htime
    let U := abstractChartUnitState A i q v
    have hnear : ∀ᶠ s in nhds t,σ*s∈Ioo (-ε) ε :=
      (continuous_const.mul continuous_id).continuousAt.eventually (isOpen_Ioo.mem_nhds htime)
    have hposEq : pos u=ᶠ[nhds t](fun s=>abstractStatePosition A i (G.flow (σ*s) U)) := by
      filter_upwards [hnear] with s hs
      exact (congrArg Prod.fst (hEq v _ hs).2).symm
    have hvEq : vel u t=abstractStateVelocity A i (G.flow (σ*t) U) := (congrArg Prod.snd he.2).symm
    have h := ((abstractAtlasCompleteFlowGlobalGeodesic A G U (σ*t)).2 i he.1).1.scomp t ((hasDerivAt_id t).const_mul σ)
    simp only [mul_one] at h
    rw [←hvEq] at h
    exact h.congr_of_eventuallyEq hposEq
  let U : Set E := {w | N.N w<r}
  have hU : IsOpen U := isOpen_lt N.continuousN continuous_const
  let z := fun w : E=>σ • (pos ((N.N w)⁻¹ • w) (N.N w)-q.val)
  have happrox : ApproximatesLinearOn z P U (1/2:NNReal) :=
    radialTrajectoryApproximatesIdentity N.N a C ha hC.le N.zeroN hLo hLip N.homogeneousN
      P P (fun _=>rfl) q.val σ hσ pos vel acc r B K hr.le (by positivity) hK _ hrC
      (fun u=>by simp [pos,h0]) (fun u=>by simp [vel,h0,P];rfl) hpos
      (fun u _ t _=>(hD u t).snd) (fun u _ t _=>hacc u t)
      (fun u v _ _ t ht=>haccd u v t ⟨ht.1,ht.2.trans hr1⟩)
  have hid : Subsingleton E ∨ (1/2:NNReal)<‖((ContinuousLinearEquiv.refl ℝ E).symm : E→L[ℝ]E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with h|h
    · exact Or.inl h
    · letI := h
      have hidnorm : ‖((ContinuousLinearEquiv.refl ℝ E).symm : E→L[ℝ]E)‖₊=1 := ContinuousLinearMap.nnnorm_id
      exact Or.inr (by rw [hidnorm];norm_num)
  have hOpen := radialApproximationOpenEmbedding z U hU (1/2:NNReal) happrox hid
  let ex := abstractActualSignedExp A G i q u₀ σ
  have hChart : ∀ w∈U,ex w∈(A.chart i).source ∧
      A.chart i (ex w)=pos ((N.N w)⁻¹ • w) (N.N w) := by
    intro w hw
    by_cases h : w=0
    · subst w
      unfold ex
      rw [abstractActualSignedExpZero A G i q u₀ σ,N.zeroN]
      exact ⟨(A.chart i).map_target q.property,by simp [pos,h0,(A.chart i).right_inv q.property]⟩
    · let u := abstractGaugeNormalize N w (N.positiveN w h)
      have ht : σ*N.N w∈Ioo (-ε) ε := by
        apply abs_lt.mp
        rw [abs_mul,hσ,one_mul,abs_of_pos (N.positiveN w h)]
        exact hw.trans hrε
      exact ⟨by simpa [ex,abstractActualSignedExp,abstractActualRadialInitial,h,u] using (hEq u _ ht).1,
        by simpa [ex,abstractActualSignedExp,abstractActualRadialInitial,h,u,pos] using congrArg Prod.fst (hEq u _ ht).2⟩
  have hs2 : σ*σ=1 := by
    rcases le_total 0 σ with h|h
    · rw [abs_of_nonneg h] at hσ;rw [hσ];norm_num
    · rw [abs_of_nonpos h] at hσ;nlinarith
  let S : E ≃ₜ E :=
    ⟨⟨fun v=>σ • v+q.val,fun v=>σ • (v-q.val),
      fun v=>by simp [smul_smul,hs2],fun v=>by simp [smul_smul,hs2]⟩,
      by fun_prop,by fun_prop⟩
  have he : (fun w : U=>A.chart i (ex w.val))=S∘U.restrict z := by
    funext w
    rw [(hChart w.val w.property).2]
    change _=σ • (σ • (pos _ _-q.val))+q.val
    rw [smul_smul,hs2,one_smul,sub_add_cancel]
  have hE : IsOpenEmbedding (fun w : U=>A.chart i (ex w.val)) := he ▸ (S.isOpenEmbedding.comp hOpen)
  let f : U→(A.chart i).target := fun w=>⟨A.chart i (ex w.val),(A.chart i).map_source (hChart w.val w.property).1⟩
  have hf : IsOpenEmbedding f := by
    exact IsOpenEmbedding.of_comp f (A.chart i).open_target.isOpenEmbedding_subtypeVal hE
  have hback : U.restrict ex=(A.chart i).symm ∘ Subtype.val ∘ f := by
    funext w
    exact ((A.chart i).left_inv (hChart w.val w.property).1).symm
  refine ⟨r,hr,?_⟩
  change IsOpenEmbedding (U.restrict ex)
  rw [hback]
  exact (A.chart i).symm.isOpenEmbedding_restrict.comp hf

end
end HomogeneousRanders
