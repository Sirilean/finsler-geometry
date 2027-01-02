import HomogeneousRanders.AbstractActualUniversalSphere

/-! The actual collapsed exponential is itself injective on the open gauge ball, by its genuine simply connected covering proof. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v w
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))
  (i : I) (q : (A.chart i).target)
  (u₀ : AbstractGaugeUnit (abstractAtlasGauge A i q))

theorem abstractActualCompleteConstantFlagExpInteriorInjective [SimplyConnectedSpace M]
    (hn : 2≤n) (hK : AbstractAtlasConstantFlag A 1) :
    InjOn (abstractActualSignedExp A G i q u₀ 1) {v | (abstractAtlasGauge A i q).N v<Real.pi} := by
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
  have hBoundary : ∀ a b : CollapseGaugeDisk N Real.pi,N.N a.val=Real.pi→N.N b.val=Real.pi→exp a.val=exp b.val :=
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
  let f := abstractGeneralCollapsedExponential N Real.pi exp hBoundary
  have hf := abstractGeneralCollapsedExponentialLocalHomeomorph N Real.pi exp hBoundary
    (by omega : 1≤n) Real.pi_pos
    (abstractActualSignedExpContinuous A G i q u₀ hn 1 (by norm_num)).continuousOn
    (abstractActualRadialInteriorLocalHomeomorph A G i q u₀ hn hK)
    V ε hε reverseExp hRO H H.bijective hReverse
  letI : CompactSpace (CollapseGaugeDisk N Real.pi) :=
    isCompact_iff_compactSpace.mp (abstractGaugeDiskCompact (by omega : 1≤n) N Real.pi)
  letI : CompactSpace (CollapseGaugeQuotient N Real.pi) := inferInstance
  let e := abstractGaugeCollapseHomeomorph (by omega : 1≤n) N Real.pi_pos
  letI : T2Space (CollapseGaugeQuotient N Real.pi) := T2Space.of_injective_continuous e.injective e.continuous
  letI : PathConnectedSpace (RoundSphereType n) := sphereCoordinatePathConnected n hn
  letI : PathConnectedSpace (CollapseGaugeQuotient N Real.pi) := e.symm.surjective.pathConnectedSpace e.symm.continuous
  have hi := coveringSimplyConnectedInjective (compactLocalHomeomorphCovering hf)
  intro v hv w hw hh
  let vp : CollapseGaugeDisk N Real.pi := ⟨v,hv.le⟩
  let wp : CollapseGaugeDisk N Real.pi := ⟨w,hw.le⟩
  have hQ : Quotient.mk (collapseGaugeSetoid N Real.pi) vp=Quotient.mk _ wp :=
    hi (show f (Quotient.mk _ vp)=f (Quotient.mk _ wp) from hh)
  have he := Quotient.exact hQ
  change vp=wp ∨ (N.N v=Real.pi ∧ N.N w=Real.pi) at he
  rcases he with he|he
  · exact congrArg Subtype.val he
  · exact False.elim ((ne_of_lt hv) he.1)

end
end HomogeneousRanders
