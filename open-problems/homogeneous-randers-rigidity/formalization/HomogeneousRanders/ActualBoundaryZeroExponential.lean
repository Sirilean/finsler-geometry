import HomogeneousRanders.ActualGaugeAndHemisphere

/-! Actual positive and negative time exponential are local
homeomorphisms at the zero tangent vector. Uniform bounds on
the smooth compactly supported extension are used only along
the already proved invariant *unit* tangent flow. No assertion
of smoothness of the original spray at zero is used. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff

set_option maxHeartbeats 600000 in
theorem actualBoundaryZeroExponentialOpen {n : ℕ} (hn : 1<n)
    (F : SphereMetric (Fin (n+1))) (hAtlas : HasAtlas (ι:=Fin (n+1)) n)
    (x : Vec (Fin (n+1))) (hx : OnSphere x) (σ : ℝ) (hσ : |σ|=1)
    (A : (Vec (Fin (n+1))×Vec (Fin (n+1)))→(Vec (Fin (n+1))×Vec (Fin (n+1))))
    (hA : ContDiff ℝ ∞ A) (hK : HasCompactSupport A)
    (hEq : EqOn (intrinsicAmbientField F hAtlas) A (finslerUnitTangentLocus F))
    (flow : (Vec (Fin (n+1))×Vec (Fin (n+1)))→ℝ→(Vec (Fin (n+1))×Vec (Fin (n+1))))
    (h0 : ∀ a,flow a 0=a) (hD : ∀ a t,HasDerivAt (flow a) (A (flow a t)) t)
    (hunit : ∀ a∈finslerUnitTangentLocus F,∀ t, flow a t∈finslerUnitTangentLocus F) :
    ∃ ε : ℝ, 0<ε ∧
      IsOpenEmbedding ({w : collapseTangentSubmodule x | F.F x w.val<ε}.restrict
        (actualBoundaryRadialFlowEndpoint F x hx σ flow hunit)) := by
  let E := collapseTangentSubmodule x
  let G := Vec (Fin (n+1))
  let N : E→ℝ := fun u => F.F x u.val
  let P := actualBoundaryInclusion x
  let Q := actualBoundaryProjection x hx
  let As := fun a => σ • A a
  let pos := fun (u:E) (t:ℝ) => (flow (x,P u) (σ*t)).1
  let vel := fun (u:E) (t:ℝ) => (flow (x,P u) (σ*t)).2
  let acc := fun (u:E) (t:ℝ) => (As (flow (x,P u) (σ*t))).2
  let snd := ContinuousLinearMap.snd ℝ G G
  let fst := ContinuousLinearMap.fst ℝ G G
  obtain ⟨a,M,ha,hM,hlo,hup,hLip⟩ := actualTangentGaugeNormBounds hn F hAtlas x hx
  obtain ⟨L,hL⟩ := hA.lipschitzWith_of_hasCompactSupport hK (by simp)
  obtain ⟨D,hD₀⟩ := compactSupportBounded A hA.continuous hK
  have hLs : LipschitzWith L As := LipschitzWith.of_dist_le_mul (by
    intro a b
    change dist (σ • A a) (σ • A b)≤_
    rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,hσ,one_mul,←dist_eq_norm]
    exact hL.dist_le_mul a b)
  have hAs (z : G×G) : ‖As z‖≤(D:ℝ) := by
    change ‖σ • A z‖≤_
    rw [norm_smul,Real.norm_eq_abs,hσ,one_mul]
    exact hD₀ z
  have hsigned (u : E) (t : ℝ) :
      HasDerivAt (fun r => flow (x,P u) (σ*r)) (As (flow (x,P u) (σ*t))) t := by
    have hclock : HasDerivAt (fun r : ℝ => σ*r) σ t := by
      simpa using (hasDerivAt_id t).const_mul σ
    simpa [As] using (hD (x,P u) (σ*t)).scomp t hclock
  have hpos₀ (u : E) : pos u 0=x := by simp [pos,h0]
  have hvel₀ (u : E) : vel u 0=P u := by simp [vel,h0]
  have hpos (u : E) (hu : N u=1) (t : ℝ) :
      HasDerivAt (pos u) (σ • vel u t) t := by
    have hm := hunit (x,P u) ⟨hx,u.property,hu⟩ (σ*t)
    have he : (A (flow (x,P u) (σ*t))).1=(flow (x,P u) (σ*t)).2 := by
      rw [←hEq hm,intrinsicAmbientFieldFirstComponent F hAtlas _ hm]
    have hh := (hsigned u t).fst
    change HasDerivAt (pos u) (σ • (A (flow (x,P u) (σ*t))).1) t at hh
    rwa [he] at hh
  have hvel (u : E) (t : ℝ) : HasDerivAt (vel u) (acc u t) t := (hsigned u t).snd
  let B := ‖snd‖*(D:ℝ)
  let K := ‖snd‖*(L:ℝ)*Real.exp (L:ℝ)
  let Bp := ‖fst‖*(D:ℝ)
  have hB : 0≤B := by dsimp [B]; positivity
  have hK' : 0≤K := by dsimp [K]; positivity
  have hBp : 0≤Bp := by dsimp [Bp]; positivity
  have hacc (u : E) (t : ℝ) : ‖acc u t‖≤B := by
    change ‖snd (As (flow (x,P u) (σ*t)))‖≤_
    exact (snd.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hAs _) (norm_nonneg _))
  have haccd (u v : E) (t : ℝ) (ht : t∈Icc 0 1) :
      ‖acc u t-acc v t‖≤K*‖u-v‖ := by
    have h := radialActualAccelerationDifference As L hLs
      (fun r => flow (x,P u) (σ*r)) (fun r => flow (x,P v) (σ*r)) 1
      (fun r _ => hsigned u r) (fun r _ => hsigned v r) t ht
    have hi : ‖(x,P u)-(x,P v)‖=‖u-v‖ := by
      change max ‖x-x‖ ‖u.val-v.val‖=‖u-v‖
      rw [sub_self,norm_zero,max_eq_right (norm_nonneg _)]
      rfl
    simp only [mul_one,mul_zero,h0,hi] at h
    change ‖snd (As (flow (x,P u) (σ*t)))-snd (As (flow (x,P v) (σ*t)))‖≤_
    rw [←map_sub]
    calc
      _≤‖snd‖*‖As (flow (x,P u) (σ*t))-As (flow (x,P v) (σ*t))‖:=snd.le_opNorm _
      _≤‖snd‖*((L:ℝ)*Real.exp (L:ℝ)*‖u-v‖):=mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _=K*‖u-v‖:=by dsimp [K];ring
  have hposBound (u : E) (t : ℝ) (ht : 0≤t) : ‖pos u t-x‖≤Bp*t := by
    have h := radialCurveIncrementBound (pos u)
      (fun r => fst (As (flow (x,P u) (σ*r)))) 0 t Bp ht
      (fun r _ => (hsigned u r).fst)
      (fun r _ => (fst.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hAs _) (norm_nonneg _)))
    simpa [hpos₀,sub_zero] using h
  have hneigh : {y : G | 0<dot x y}∈nhds x :=
    (isOpen_lt continuous_const (fixedDotContinuous x)).mem_nhds (by
      change 0<dot x x;rw [show dot x x=1 from hx];norm_num)
  obtain ⟨η,hη,hηball⟩ := Metric.mem_nhds_iff.mp hneigh
  let C := ‖Q‖*(B*M+K*(1+M/a))
  have hC : 0≤C := by dsimp [C];positivity
  let ε := min 1 (min (η/(2*(Bp+1))) (1/(4*(C+1))))
  have hε : 0<ε := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hε1 : ε≤1 := min_le_left _ _
  have hεη : ε≤η/(2*(Bp+1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hεC : ε≤1/(4*(C+1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hηsafe : Bp*ε<η := by
    have hh := (le_div_iff₀ (show 0<2*(Bp+1) by positivity)).mp hεη
    nlinarith
  have hCsafe : ‖Q‖*ε*(B*M+K*(1+M/a))≤(1/2:ℝ) := by
    have hh := (le_div_iff₀ (show 0<4*(C+1) by positivity)).mp hεC
    have he : ‖Q‖*ε*(B*M+K*(1+M/a))=C*ε := by dsimp [C];ring
    rw [he];nlinarith
  let U : Set E := {v | N v<ε}
  have hU : IsOpen U := isOpen_lt (actualBoundaryTangentNormContinuous (by omega) F hAtlas x hx) continuous_const
  let q := fun v : E => σ • Q (pos ((N v)⁻¹ • v) (N v)-x)
  have happrox : ApproximatesLinearOn q (ContinuousLinearMap.id ℝ E) U (1/2:NNReal) :=
    radialTrajectoryApproximatesIdentity N a M ha hM.le (F.zero x hx) hlo hLip
      (fun v r hr => actualTangentGaugeHomogeneous F x hx v r hr)
      P Q (actualBoundaryProjectionInclusion x hx) x σ hσ pos vel acc ε B K hε.le hB hK'
      (1/2:NNReal) (by exact_mod_cast hCsafe) hpos₀ hvel₀
      (fun u hu t _ => hpos u hu t) (fun u _ t _ => hvel u t)
      (fun u _ t _ => hacc u t)
      (fun u v _ _ t ht => haccd u v t ⟨ht.1,ht.2.trans hε1⟩)
  have hc : Subsingleton E ∨ (1/2:NNReal)<‖((ContinuousLinearEquiv.refl ℝ E).symm : E→L[ℝ]E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with h|h
    · exact Or.inl h
    · letI := h
      right
      simp; norm_num
  have hq : IsOpenEmbedding (U.restrict q) :=
    radialApproximationOpenEmbedding q U hU (1/2:NNReal) happrox hc
  let ex := actualBoundaryRadialFlowEndpoint F x hx σ flow hunit
  have hex (v : E) :
      (ex v).val=pos ((N v)⁻¹ • v) (N v) := by
    by_cases h : v.val=0
    · have hN0 : N v=0 := by dsimp [N];rw [h,F.zero x hx]
      unfold ex; rw [actualBoundaryRadialFlowEndpointZero F x hx σ flow hunit v h,hN0,hpos₀]
    · have hNpos : 0<N v := F.positive x v.val hx v.property h
      unfold ex; rw [actualBoundaryRadialFlowEndpointPositive F x hx σ flow hunit v hNpos]
      rfl
  have hH (v : U) : ex v.val∈actualBoundaryHemisphere x := by
    change 0<dot x (ex v.val).val
    apply hηball
    change dist (ex v.val).val x<η
    rw [dist_eq_norm,hex]
    have hN : 0≤N v.val := (mul_nonneg ha.le (norm_nonneg _)).trans (hlo _)
    exact (hposBound _ _ hN).trans_lt
      ((mul_le_mul_of_nonneg_left v.property.le hBp).trans_lt hηsafe)
  have hσ2 : σ*σ=1 := by
    rcases le_total 0 σ with h|h
    · rw [abs_of_nonneg h] at hσ;rw [hσ];norm_num
    · rw [abs_of_nonpos h] at hσ;nlinarith
  let S : E ≃ₜ E :=
    { toFun := fun v => σ • v
      invFun := fun v => σ • v
      left_inv := fun v => by simp [smul_smul,hσ2]
      right_inv := fun v => by simp [smul_smul,hσ2]
      continuous_toFun := continuous_const.smul continuous_id
      continuous_invFun := continuous_const.smul continuous_id }
  have hproj : IsOpenEmbedding (fun v : U => Q (ex v.val).val) := by
    have he : (fun v : U => Q (ex v.val).val)=S ∘ (U.restrict q) := by
      funext v
      change Q (ex v.val).val=σ • (σ • Q (pos ((N v.val)⁻¹ • v.val) (N v.val)-x))
      rw [smul_smul,hσ2,one_smul,map_sub,actualBoundaryProjectionBaseZero x hx,sub_zero,hex]
    rw [he]
    exact S.isOpenEmbedding.comp hq
  let V := actualBoundaryProjectedBall x
  let e := actualBoundaryHemisphereHomeo x hx
  let j : U→V := fun v => e ⟨ex v.val,hH v⟩
  have hj : IsOpenEmbedding j := by
    apply isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    refine ⟨?_,?_,?_⟩
    · exact Continuous.subtype_mk hproj.continuous _
    · intro v w h
      apply hproj.injective
      exact congrArg Subtype.val h
    · intro s hs
      have he : j '' s=(Subtype.val : V→E) ⁻¹' ((fun v : U => Q (ex v.val).val) '' s) := by
        ext y
        constructor
        · rintro ⟨v,hv,rfl⟩;exact ⟨v,hv,rfl⟩
        · rintro ⟨v,hv,h⟩
          exact ⟨v,hv,Subtype.ext h⟩
      rw [he]
      exact (hproj.isOpenMap _ hs).preimage continuous_subtype_val
  have hE : IsOpenEmbedding (U.restrict ex) := by
    have he : U.restrict ex=(Subtype.val : actualBoundaryHemisphere x→RoundSphereType n) ∘ e.symm ∘ j := by
      funext v
      change ex v.val=(e.symm (e ⟨ex v.val,hH v⟩)).val
      rw [e.symm_apply_apply]
    rw [he]
    exact (actualBoundaryHemisphereOpen x).isOpenEmbedding_subtypeVal.comp
      (e.symm.isOpenEmbedding.comp hj)
  exact ⟨ε,hε,hE⟩

end
end HomogeneousRanders
