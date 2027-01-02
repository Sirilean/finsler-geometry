import HomogeneousRanders.ActualSphereActionSphereContractionExtension
import HomogeneousRanders.ActualSphereActionSmoothApproximation

/-! Constructive noncontractibility of the actual coordinate S³.
Starting with a continuous contraction, smoothly approximate
on one compact ball and patch to the exact identity by a
smooth bump. Uniform nonvanishing is retained because the
original extension already equals the identity in the transition
annulus. Normalize the resulting smooth map and apply the exact
four-dimensional cube flux contradiction. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff ContinuousMap

theorem actualFourRoundLength_ge_norm (x:ActualV4):‖x‖≤roundLength x:=by
  rw [pi_norm_le_iff_of_nonempty]
  intro i
  rw [Real.norm_eq_abs]
  have hs:(x i)^2≤dot x x:=by
    unfold dot
    rw [pow_two]
    exact Finset.single_le_sum (fun j _=>mul_self_nonneg (x j)) (Finset.mem_univ i)
  have hR:(roundLength x)^2=dot x x:=Real.sq_sqrt (roundDotSelfNonneg x)
  have hn:0≤roundLength x:=Real.sqrt_nonneg _
  have ha:0≤|x i|:=abs_nonneg _
  nlinarith [sq_abs (x i)]

theorem actualFourGlobalNonzero_smoothPatch
    (G:ActualV4→ActualV4) (hG:Continuous G) (hNZ:∀ x,G x≠0)
    (hOuter:∀ x,1≤roundLength x→G x=x):
    ∃ B:ActualV4→ActualV4,ContDiff ℝ ∞ B∧(∀ x,B x≠0)∧∀ x,3<‖x‖→B x=x:=by
  let K:=Metric.closedBall (0:ActualV4) 3
  have hK:IsCompact K:=isCompact_closedBall _ _
  letI:CompactSpace K:=isCompact_iff_compactSpace.mp hK
  letI:Nonempty K:=⟨⟨0,Metric.mem_closedBall_self (by norm_num)⟩⟩
  let g:=fun x:K=>G x.val
  have hg:Continuous g:=hG.comp continuous_subtype_val
  have hComp:IsCompact (Set.range (fun x:K=>‖g x‖)):=isCompact_range (continuous_norm.comp hg)
  obtain ⟨m,hm,hmin⟩:=hComp.exists_isMinOn (Set.range_nonempty _) continuous_id.continuousOn
  have hmPos:0<m:=by
    obtain ⟨x,hx⟩:=hm
    rw [←hx]
    exact norm_pos_iff.mpr (hNZ x.val)
  have hmBound:∀ x:K,m≤‖g x‖:=fun x=>hmin ⟨x,rfl⟩
  obtain ⟨A,hA,hApprox⟩:=actualCompactContinuousSmoothApproximation K hK g hg
    (m/2) (by positivity)
  let b:ContDiffBump (0:ActualV4):=⟨2,3,by norm_num,by norm_num⟩
  let B:=fun x:ActualV4=>b x • A x+(1-b x) • x
  have hB:ContDiff ℝ ∞ B:=(b.contDiff.smul hA).add
    ((contDiff_const.sub b.contDiff).smul contDiff_id)
  have hb0:∀ x,3<‖x‖→b x=0:=by
    intro x hx
    exact b.zero_of_le_dist (by rw [dist_zero_right]; exact hx.le)
  have hBOuter:∀ x,3<‖x‖→B x=x:=by intro x hx;simp [B,hb0 x hx]
  refine ⟨B,hB,?_,hBOuter⟩
  intro x
  by_cases hx:x∈K
  · have hZero:(1-b x) • (x-G x)=0:=by
      by_cases hb:b x=1
      · simp [hb]
      · have hn:x∉Metric.closedBall (0:ActualV4) 2:=fun hh=>hb (b.one_of_mem_closedBall hh)
        have hNorm:2<‖x‖:=by
          by_contra! hle
          apply hn
          simpa [Metric.mem_closedBall,dist_zero_right] using hle
        have hLen:1≤roundLength x:=(by linarith :1≤‖x‖).trans (actualFourRoundLength_ge_norm x)
        rw [hOuter x hLen,sub_self,smul_zero]
    have he:B x-G x=b x • (A x-G x):=by
      unfold B
      have hsum:b x • (A x-G x)+(1-b x) • (x-G x)=
          b x • A x+(1-b x) • x-G x:=by
        simp only [smul_sub]
        have hGsum:b x • G x+(1-b x) • G x=G x:=by rw [←add_smul,show b x+(1-b x)=1 by ring,one_smul]
        calc
          b x • A x-b x • G x+((1-b x) • x-(1-b x) • G x)=
              b x • A x+(1-b x) • x-(b x • G x+(1-b x) • G x):=by abel
          _=_:=by rw [hGsum]
      rw [←hsum,hZero,add_zero]
    have hbnd:‖B x-G x‖<m/2:=by
      rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg b.nonneg]
      apply lt_of_le_of_lt _ (hApprox ⟨x,hx⟩)
      have hh:b x≤1:=b.le_one
      simpa using mul_le_mul_of_nonneg_right hh (norm_nonneg (A x-G x))
    intro h
    rw [h,zero_sub,norm_neg] at hbnd
    linarith [hmBound ⟨x,hx⟩]
  · have hNorm:3<‖x‖:=by
      by_contra! hle
      apply hx
      simpa [K,Metric.mem_closedBall,dist_zero_right] using hle
    rw [hBOuter x hNorm]
    exact norm_pos_iff.mp (lt_trans (by norm_num) hNorm)

theorem actualSphere3_identity_not_nullHomotopic (a:RoundSphereType 3):
    ¬(ContinuousMap.id (RoundSphereType 3)).Homotopic
      (ContinuousMap.const (RoundSphereType 3) a):=by
  rintro ⟨H⟩
  obtain ⟨G,hG,hNZ,hOut⟩:=actualSphereContraction_globalNonzero a H
  obtain ⟨B,hB,hBNZ,hBOut⟩:=actualFourGlobalNonzero_smoothPatch G hG hNZ hOut
  let F:=fun x:ActualV4=>(roundLength (B x))⁻¹ • B x
  have hLen:ContDiff ℝ ∞ (fun x=>roundLength (B x)):=by
    unfold roundLength
    exact ((show ContDiff ℝ ∞ (fun z:ActualV4=>dot z z) by unfold dot;fun_prop).comp hB).sqrt
      (fun x=>(roundDotSelfPositive _ (hBNZ x)).ne')
  have hF:ContDiff ℝ ∞ F:=
    (hLen.inv (fun x=>(roundLengthPositive _ (hBNZ x)).ne')).smul hB
  have hFU:∀ x,dot (F x) (F x)=1:=fun x=>normalizedRoundDirection (B x) (hBNZ x)
  have hBoundary:∀ (x:ActualV4) (i:Fin 4),(x i=4∨x i= -4)→F=ᶠ[nhds x] actualRadialFour:=by
    intro x i hi
    have hx:3<‖x‖:=by
      have h:=norm_le_pi_norm x i
      rw [Real.norm_eq_abs] at h
      rcases hi with hh|hh <;> rw [hh] at h <;> norm_num at h <;> linarith
    have hNear:∀ᶠ y:ActualV4 in nhds x,3<‖y‖:=
      continuous_norm.continuousAt.eventually (isOpen_Ioi.mem_nhds hx)
    exact hNear.mono (fun y hy=>by simp [F,actualRadialFour,hBOut y hy])
  exact actualSphereFlux_noRadialCube 4 (by norm_num) F (hF.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))) hFU hBoundary

theorem actualTwoQuat_not_highSphere {n:ℕ} (hn:3<n):
    ¬Nonempty (ActualTwoQuat≃ₜRoundSphereType n):=
  actualTwoQuat_highSphere_exclusion hn actualSphere3_identity_not_nullHomotopic

end
end HomogeneousRanders
