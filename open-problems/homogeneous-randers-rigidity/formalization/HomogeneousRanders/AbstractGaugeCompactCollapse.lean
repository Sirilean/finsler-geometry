import HomogeneousRanders.SphereCollapseDomain

/-! A finite-dimensional actual tangent Minkowski gauge has a
compact closed disk. This is independent of the compactness of
the manifold carrying that tangent fibre. The quotient by its
boundary is the already constructed coordinate sphere. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Topology
variable {n : ℕ}

theorem abstractGaugeCoercive (hn : 1≤n) (G : CollapseGauge n) :
    ∃ a : ℝ,0<a ∧ ∀ v,a*‖v‖≤G.N v := by
  let S : Set (Vec (Fin n)) := Metric.sphere 0 1
  have hS : IsCompact S := isCompact_sphere _ _
  have hNE : S.Nonempty := by
    let u : Vec (Fin n) := fun _=>1
    have hu : u≠0 := by
      intro h
      have he := congrFun h (⟨0,by omega⟩ : Fin n)
      norm_num [u] at he
    refine ⟨‖u‖⁻¹ • u,?_⟩
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hu)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  obtain ⟨u,hu,hmin⟩ := hS.exists_isMinOn hNE G.continuousN.continuousOn
  have hune : u≠0 := by
    intro h
    simp [S,h] at hu
  have ha := G.positiveN u hune
  refine ⟨G.N u,ha,?_⟩
  intro v
  by_cases hv : v=0
  · simp [hv,G.zeroN]
  · have hr : 0<‖v‖ := norm_pos_iff.mpr hv
    let d := ‖v‖⁻¹ • v
    have hd : d∈S := by
      change dist d 0=1
      rw [dist_zero_right]
      dsimp [d]
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_cancel₀ hr.ne']
    have he : ‖v‖ • d=v := by
      dsimp [d];rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
    have hN : G.N v=‖v‖*G.N d := by
      calc
        G.N v=G.N (‖v‖ • d):=congrArg G.N he.symm
        _=‖v‖*G.N d:=G.homogeneousN d ‖v‖ hr
    rw [hN,mul_comm (G.N u)]
    exact mul_le_mul_of_nonneg_left (hmin hd) hr.le

theorem abstractGaugeDiskCompact (hn : 1≤n) (G : CollapseGauge n) (T : ℝ) :
    IsCompact {v : Vec (Fin n) | G.N v≤T} := by
  obtain ⟨a,ha,hCo⟩ := abstractGaugeCoercive hn G
  apply (isCompact_closedBall (0:Vec (Fin n)) (T/a)).of_isClosed_subset
    (isClosed_le G.continuousN continuous_const)
  intro v hv
  rw [Metric.mem_closedBall,dist_zero_right,le_div_iff₀ ha,mul_comm]
  exact (hCo v).trans hv

def abstractGaugeCollapseHomeomorph (hn : 1≤n) (G : CollapseGauge n)
    {T : ℝ} (hT : 0<T) : CollapseGaugeQuotient G T ≃ₜ RoundSphereType n :=
  collapseGaugeHomeo G hn hT (abstractGaugeDiskCompact hn G T)

def AbstractGaugeUnit (G : CollapseGauge n) := {v : Vec (Fin n) // G.N v=1}

theorem abstractGaugeUnitNonempty (hn : 1≤n) (G : CollapseGauge n) :
    Nonempty (AbstractGaugeUnit G) := by
  obtain ⟨v,hv⟩ := collapseGaugeBoundaryExists G hn (by norm_num : (0:ℝ)<1)
  exact ⟨⟨v.val,hv⟩⟩

theorem abstractGaugeScaleNonneg (G : CollapseGauge n) (u : Vec (Fin n)) (r : ℝ)
    (hr : 0≤r) : G.N (r • u)=r*G.N u := by
  rcases hr.eq_or_lt with h|h
  · rw [←h,zero_smul,G.zeroN,zero_mul]
  · exact G.homogeneousN u r h

def abstractGaugeNormalize (G : CollapseGauge n) (v : Vec (Fin n)) (hv : 0<G.N v) :
    AbstractGaugeUnit G :=
  ⟨(G.N v)⁻¹ • v,by
    rw [G.homogeneousN v _ (inv_pos.mpr hv),inv_mul_cancel₀ hv.ne']⟩

theorem abstractGaugeNormalizeReconstruct (G : CollapseGauge n) (v : Vec (Fin n))
    (hv : 0<G.N v) : G.N v • (abstractGaugeNormalize G v hv).val=v := by
  change G.N v • ((G.N v)⁻¹ • v)=v
  rw [smul_smul,mul_inv_cancel₀ hv.ne',one_smul]

theorem abstractGaugeNormalizeScale (G : CollapseGauge n) (u : AbstractGaugeUnit G)
    (r : ℝ) (hr : 0<r) (h : 0<G.N (r • u.val)) :
    abstractGaugeNormalize G (r • u.val) h=u := by
  apply Subtype.ext
  change (G.N (r • u.val))⁻¹ • (r • u.val)=u.val
  rw [G.homogeneousN _ _ hr,u.property,mul_one,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]

def abstractGaugeRadius (G : CollapseGauge n) (T : ℝ) : CollapseGaugeQuotient G T→ℝ :=
  Quotient.lift (fun v : CollapseGaugeDisk G T=>G.N v.val) (by
    intro a b h
    rcases h with h|⟨h,k⟩
    · rw [h]
    · exact h.trans k.symm)

theorem abstractGaugeRadiusContinuous (G : CollapseGauge n) (T : ℝ) :
    Continuous (abstractGaugeRadius G T) :=
  (G.continuousN.comp continuous_subtype_val).quotient_lift _

theorem abstractGaugeRadiusMk (G : CollapseGauge n) (T : ℝ)
    (v : CollapseGaugeDisk G T) :
    abstractGaugeRadius G T (Quotient.mk _ v)=G.N v.val := rfl

end
end HomogeneousRanders
