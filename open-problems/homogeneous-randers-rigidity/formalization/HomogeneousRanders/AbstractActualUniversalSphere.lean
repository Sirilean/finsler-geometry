import HomogeneousRanders.AbstractActualRadialExponentialInverse

/-! The actual general constant-unit-flag-curvature sphere
conclusion. The complete geodesic flow, not a stipulated
exponential geometry package, constructs the two radial maps;
actual Jacobi variation proves the interior inverse theorem
and both common endpoints, and time reversal is the actual
flow group law. The original homogeneous manifold supplies
completeness on its genuine simply connected covering. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v w
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [t2 : T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))
  (i : I) (q : (A.chart i).target)
  (u₀ : AbstractGaugeUnit (abstractAtlasGauge A i q))

theorem abstractActualSignedExpContinuous
    (hn : 2≤n) (σ : ℝ) (hσ : |σ|=1) :
    Continuous (abstractActualSignedExp A G i q u₀ σ) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  by_cases h : w=0
  · subst w
    obtain ⟨r,hr,hE⟩ := abstractActualZeroExponentialOpen A G i q u₀ hn σ hσ
    let U := {v : Vec (Fin n) | (abstractAtlasGauge A i q).N v<r}
    have hU : IsOpen U := isOpen_lt (abstractAtlasGauge A i q).continuousN continuous_const
    have h0 : (0:Vec (Fin n))∈U := by
      change (abstractAtlasGauge A i q).N 0<r
      rw [(abstractAtlasGauge A i q).zeroN];exact hr
    apply ContinuousWithinAt.continuousAt _ (hU.mem_nhds h0)
    rw [continuousWithinAt_iff_continuousAt_restrict _ h0]
    exact hE.continuous.continuousAt
  · obtain ⟨j,hj⟩ := A.cover (abstractActualSignedExp A G i q u₀ σ w)
    exact (abstractActualRadialExponentialC1 A G i q u₀ σ w h j hj).1

theorem abstractActualSignedExpUnitScale
    (σ r : ℝ) (hr : 0<r)
    (u : AbstractGaugeUnit (abstractAtlasGauge A i q)) :
    abstractActualSignedExp A G i q u₀ σ (r • u.val)=
      abstractUnitStateBase A (G.flow (σ*r) (abstractChartUnitState A i q u)) := by
  apply nhds_injective
  apply congrArg (𝓝 ·)
  let N := abstractAtlasGauge A i q
  have hu : u.val≠0 := by intro h;have he:=u.property;rw [h,N.zeroN] at he;norm_num at he
  have hru : r • u.val≠0 := smul_ne_zero hr.ne' hu
  have hN : N.N (r • u.val)=r := by rw [N.homogeneousN _ _ hr,u.property,mul_one]
  unfold abstractActualSignedExp abstractActualRadialInitial
  rw [dif_neg hru,hN]
  congr 3
  exact abstractGaugeNormalizeScale N u r hr _

include G i q u₀ in
theorem abstractActualCompleteConstantFlagSphere [SimplyConnectedSpace M]
    (hn : 2≤n) (hK : AbstractAtlasConstantFlag A 1) :
    Nonempty (RoundSphereType n ≃ₜ M) := by
  let N := abstractAtlasGauge A i q
  let exp := abstractActualSignedExp A G i q u₀ 1
  obtain ⟨j,p,H,hH,hInv⟩ := abstractActualTerminalIndicatrixHomeomorph A G hn hK i q
  let V := abstractAtlasGauge A j p
  let v₀ := H u₀
  let reverseExp := abstractActualSignedExp A G j p v₀ (-1)
  have hEnd : ∀ w : CollapseGaugeDisk N Real.pi,N.N w.val=Real.pi→
      exp w.val=(A.chart j).symm p.val := by
    intro w hw
    have hPos : 0<N.N w.val := by rw [hw];exact Real.pi_pos
    let u := abstractGaugeNormalize N w.val hPos
    have he : w.val=Real.pi • u.val := by
      exact (abstractGaugeNormalizeReconstruct N w.val hPos).symm.trans (congrArg (fun r : ℝ => r • u.val) hw)
    unfold exp
    rw [he,abstractActualSignedExpUnitScale A G i q u₀ 1 Real.pi Real.pi_pos u,one_mul,
      ←hH u,abstractChartUnitStateBase]
  have _hBoundary : ∀ a b : CollapseGaugeDisk N Real.pi,N.N a.val=Real.pi→N.N b.val=Real.pi→exp a.val=exp b.val :=
    fun a b ha hb=>(hEnd a ha).trans (hEnd b hb).symm
  have hReverse : ∀ w : CollapseGaugeDisk N Real.pi,∀ hw : 0<N.N w.val,
      exp w.val=reverseExp (abstractGaugeComplement N V Real.pi H w hw) := by
    intro w hw
    let u := abstractGaugeNormalize N w.val hw
    let r := N.N w.val
    have he : w.val=r • u.val := (abstractGaugeNormalizeReconstruct N w.val hw).symm
    have hW : r≤Real.pi := w.property
    by_cases hb : r=Real.pi
    · have hc : abstractGaugeComplement N V Real.pi H w hw=0 := by
        unfold abstractGaugeComplement
        change (Real.pi-r) • (H u).val=0
        rw [hb,sub_self,zero_smul]
      unfold reverseExp
      rw [hc,abstractActualSignedExpZero A G j p v₀ (-1)]
      exact hEnd w hb
    · have hr : 0<Real.pi-r := sub_pos.mpr (lt_of_le_of_ne hW hb)
      have hc : abstractGaugeComplement N V Real.pi H w hw=(Real.pi-r) • (H u).val := rfl
      rw [hc,he]
      change abstractActualSignedExp A G i q u₀ 1 (r • u.val)=
        abstractActualSignedExp A G j p v₀ (-1) ((Real.pi-r) • (H u).val)
      rw [abstractActualSignedExpUnitScale A G i q u₀ 1 r hw u,one_mul,
        abstractActualSignedExpUnitScale A G j p v₀ (-1) (Real.pi-r) hr (H u),hH u,←G.groupLaw]
      have h : (-1:ℝ)*(Real.pi-r)+Real.pi=r := by ring
      rw [h]
  obtain ⟨ε,hε,hRO⟩ := abstractActualZeroExponentialOpen A G j p v₀ hn (-1) (by norm_num)
  exact abstractSimplyConnectedCoverSphere N Real.pi exp hn Real.pi_pos
    (abstractActualSignedExpContinuous A G i q u₀ hn 1 (by norm_num)).continuousOn
    (abstractActualRadialInteriorLocalHomeomorph A G i q u₀ hn hK)
    V ε hε reverseExp hRO H H.bijective hReverse

theorem abstractActualHomogeneousConstantFlagUniversalSphere
    {E : Type w} [TopologicalSpace E] [T2Space E] [SimplyConnectedSpace E]
    (p : E→M) (hp : IsCoveringMap p)
    (hn : 2≤n) (hH : AbstractAtlasHomogeneous A)
    (hK : AbstractAtlasConstantFlag A 1) (x₀ : M) (e₀ : E) :
    Nonempty (RoundSphereType n ≃ₜ E) := by
  let B := abstractPullbackFinslerAtlas A p (abstractCoveringLocalHomeomorph hp)
  obtain ⟨F⟩ := abstractHomogeneousCoverActualComplete A p (by omega : 1≤n) hH x₀ hp
  have hKB : AbstractAtlasConstantFlag B 1 :=
    abstractPullbackAtlasConstantFlag A p (abstractCoveringLocalHomeomorph hp) 1 hK
  obtain ⟨j,hj⟩ := B.cover e₀
  let q : (B.chart j).target := ⟨B.chart j e₀,(B.chart j).map_source hj⟩
  let u := Classical.choice (abstractGaugeUnitNonempty (by omega : 1≤n) (abstractAtlasGauge B j q))
  exact abstractActualCompleteConstantFlagSphere B F j q u hn hKB

end
end HomogeneousRanders
