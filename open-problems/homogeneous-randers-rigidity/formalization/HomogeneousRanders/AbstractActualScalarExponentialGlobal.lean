import HomogeneousRanders.AbstractActualScalarUniversalSphere

/-! The actual collapsed scalar-flag radius-T covering gives genuine
injectivity on the open gauge ball and surjectivity of the original
forward exponential. No constant-curvature specialization is used. -/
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

theorem abstractActualCompleteScalarExpInjectiveSurjective [SimplyConnectedSpace M]
    (hn : 3≤n) (hK : AbstractAtlasScalarFlag A) (T : ℝ)
    (hT : AbstractAtlasFirstConjugateAt A (fun r=>G.flow r (abstractChartUnitState A i q u₀)) T) :
    InjOn (abstractActualSignedExp A G i q u₀ 1) {v | (abstractAtlasGauge A i q).N v<T} ∧
      Surjective (abstractActualSignedExp A G i q u₀ 1) := by
  have hTpos : 0<T := hT.1
  obtain ⟨y,hCommon⟩ := abstractActualScalarRadialFirstTimeAndEndpoint A G i q u₀ T hn hK hT
  obtain ⟨j,hj⟩ := A.cover y
  let p : (A.chart j).target := ⟨A.chart j y,(A.chart j).map_source hj⟩
  have hp : (A.chart j).symm p.val=y := (A.chart j).left_inv hj
  have hEndpoint : ∀ w : Vec (Fin n),w≠0→
      abstractUnitStateBase A (G.flow T (abstractActualRadialInitial A i q u₀ w))=(A.chart j).symm p.val := by
    intro w hw
    rw [hp]
    exact (hCommon w hw).2
  have hFirst : ∀ w : Vec (Fin n),w≠0→AbstractAtlasFirstConjugateAt A
      (fun r=>G.flow r (abstractActualRadialInitial A i q u₀ w)) T := fun w hw=>(hCommon w hw).1
  let N := abstractAtlasGauge A i q
  let exp := abstractActualSignedExp A G i q u₀ 1
  obtain ⟨H,hH,hInv⟩ := abstractActualScalarTerminalIndicatrixHomeomorph A G i q u₀ j p T hEndpoint
    (by omega) hK (fun w hw=>(hFirst w hw).2.1)
  let V := abstractAtlasGauge A j p
  let v₀ := H u₀
  let reverseExp := abstractActualSignedExp A G j p v₀ (-1)
  have hEnd : ∀ w : CollapseGaugeDisk N T,N.N w.val=T→
      exp w.val=(A.chart j).symm p.val := by
    intro w hw
    have hPos : 0<N.N w.val := by rw [hw];exact hTpos
    let u := abstractGaugeNormalize N w.val hPos
    have he : w.val=T • u.val :=
      (abstractGaugeNormalizeReconstruct N w.val hPos).symm.trans
        (congrArg (fun t : ℝ=>t • u.val) hw)
    change abstractActualSignedExp A G i q u₀ 1 w.val=(A.chart j).symm p.val
    rw [he,abstractActualSignedExpUnitScale A G i q u₀ 1 T hTpos u,one_mul,
      ←hH u,abstractChartUnitStateBase]
  have hBoundary : ∀ a b : CollapseGaugeDisk N T,N.N a.val=T→N.N b.val=T→exp a.val=exp b.val :=
    fun a b ha hb=>(hEnd a ha).trans (hEnd b hb).symm
  have hReverse : ∀ w : CollapseGaugeDisk N T,∀ hw : 0<N.N w.val,
      exp w.val=reverseExp (abstractGaugeComplement N V T H w hw) := by
    intro w hw
    let u := abstractGaugeNormalize N w.val hw
    let r := N.N w.val
    have he : w.val=r • u.val := (abstractGaugeNormalizeReconstruct N w.val hw).symm
    have hW : r≤T := w.property
    by_cases hb : r=T
    · have hc : abstractGaugeComplement N V T H w hw=0 := by
        unfold abstractGaugeComplement
        change (T-r) • (H u).val=0
        rw [hb,sub_self,zero_smul]
      rw [hc]
      change exp w.val=abstractActualSignedExp A G j p v₀ (-1) 0
      rw [abstractActualSignedExpZero A G j p v₀ (-1)]
      exact hEnd w hb
    · have hr : 0<T-r := sub_pos.mpr (lt_of_le_of_ne hW hb)
      have hc : abstractGaugeComplement N V T H w hw=(T-r) • (H u).val := rfl
      rw [hc,he]
      change abstractActualSignedExp A G i q u₀ 1 (r • u.val)=
        abstractActualSignedExp A G j p v₀ (-1) ((T-r) • (H u).val)
      rw [abstractActualSignedExpUnitScale A G i q u₀ 1 r hw u,one_mul,
        abstractActualSignedExpUnitScale A G j p v₀ (-1) (T-r) hr (H u),hH u,←G.groupLaw]
      have h : (-1:ℝ)*(T-r)+T=r := by ring
      rw [h]
  obtain ⟨ε,hε,hRO⟩ := abstractActualZeroExponentialOpen A G j p v₀ (by omega) (-1) (by norm_num)
  let f := abstractGeneralCollapsedExponential N T exp hBoundary
  have hf := abstractGeneralCollapsedExponentialLocalHomeomorph N T exp hBoundary
    (by omega : 1≤n) hTpos
    (abstractActualSignedExpContinuous A G i q u₀ (by omega) 1 (by norm_num)).continuousOn
    (abstractActualNonconjugateRadialInteriorLocalHomeomorph A G i q u₀ (by omega) T hFirst)
    V ε hε reverseExp hRO H H.bijective hReverse
  letI : CompactSpace (CollapseGaugeDisk N T) :=
    isCompact_iff_compactSpace.mp (abstractGaugeDiskCompact (by omega : 1≤n) N T)
  letI : CompactSpace (CollapseGaugeQuotient N T) := inferInstance
  let e := abstractGaugeCollapseHomeomorph (by omega : 1≤n) N hTpos
  letI : T2Space (CollapseGaugeQuotient N T) := T2Space.of_injective_continuous e.injective e.continuous
  letI : PathConnectedSpace (RoundSphereType n) := sphereCoordinatePathConnected n (by omega)
  letI : PathConnectedSpace (CollapseGaugeQuotient N T) := e.symm.surjective.pathConnectedSpace e.symm.continuous
  have hcover := compactLocalHomeomorphCovering hf
  have hI := coveringSimplyConnectedInjective hcover
  constructor
  · intro v hv w hw hh
    let vp : CollapseGaugeDisk N T := ⟨v,hv.le⟩
    let wp : CollapseGaugeDisk N T := ⟨w,hw.le⟩
    have hQ : Quotient.mk (collapseGaugeSetoid N T) vp=Quotient.mk _ wp :=
      hI (show f (Quotient.mk _ vp)=f (Quotient.mk _ wp) from hh)
    have he := Quotient.exact hQ
    change vp=wp ∨ (N.N v=T ∧ N.N w=T) at he
    rcases he with he|he
    · exact congrArg Subtype.val he
    · exact False.elim ((ne_of_lt hv) he.1)
  · let a : CollapseGaugeQuotient N T := Quotient.mk _ ⟨0,by rw [N.zeroN];exact hTpos.le⟩
    intro y
    let p : Path (f a) y := PathConnectedSpace.somePath (f a) y
    obtain ⟨L⟩ := coveringPathLiftExists hcover p a rfl
    obtain ⟨w,hw⟩ := Quotient.exists_rep L.endpoint
    refine ⟨w.val,?_⟩
    change f (Quotient.mk _ w)=y
    rw [hw]
    exact coverPathLiftEndpoint L

end
end HomogeneousRanders
