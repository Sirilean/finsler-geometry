import HomogeneousRanders.ActualSphereActionUniformNeighbourhood

/-! Direct no-small-subgroups argument for the genuine
isometry group. A subgroup in a common small C¹ neighborhood
has a finite supremum m of displacements. An almost-maximal
displacement d is nearly doubled by the same element again:
the displacement function is 1/4-Lipschitz on the joining
ball. The resulting displacement exceeds m unless m=0.
This is a concrete replacement for the difficult local
transformation-group part of the classical Lieification route. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff

lemma sphereDisplacementBall {E : Type*} [NormedAddCommGroup E] (y : E) (a b δ : ℝ)
    (ha:0<a) (hB:a≤‖y‖ ∧ ‖y‖≤b) (hδa:δ≤a/4) (hδb:δ≤1/4) (p : E)
    (hp:p∈Metric.closedBall y δ) : a/2≤‖p‖ ∧ ‖p‖≤b+1 := by
    have hdist:‖p-y‖≤δ:=by simpa [Metric.mem_closedBall,dist_eq_norm] using hp
    have ht:‖p‖≤‖p-y‖+‖y‖:=by
      simpa [sub_add_cancel] using norm_add_le (p-y) y
    have hl:‖y‖≤‖y-p‖+‖p‖:=by
      simpa [sub_add_cancel] using norm_add_le (y-p) p
    rw [norm_sub_rev] at hl
    exact ⟨by linarith only [ha,hl,hdist,hδa,hB.1],by linarith only [ht,hdist,hδb,hB.2]⟩

lemma sphereDisplacementDouble {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y z w : E) (m : ℝ) (hm:0<m) (hlarge:3*m/4<‖z-y‖)
    (hLip:‖w-z-(z-y)‖ ≤ 1/4*‖z-y‖) (hM:‖w-y‖ ≤ m) : False := by
  have he : w-y + -(w-z-(z-y)) = (2:ℝ) • (z-y) := by rw [two_smul]; abel
  have ht:=norm_add_le (w-y) (-(w-z-(z-y)))
  rw [he,norm_smul,norm_neg,Real.norm_eq_abs,abs_of_nonneg (by norm_num:0≤(2:ℝ))] at ht
  linarith only [ht,hM,hlarge,hLip,hm]

theorem actualSphereAmbientNormBounds (n:ℕ):
    ∃ a b:ℝ,0<a ∧ 0<b ∧ ∀ x:RoundSphereType n,a≤‖x.val‖ ∧ ‖x.val‖≤b:=by
  letI:=actualCoordinateSphereCompactSpace n
  let R:=Set.range (fun x:RoundSphereType n=>‖x.val‖)
  have hR:IsCompact R:=isCompact_range (continuous_norm.comp continuous_subtype_val)
  have hN:R.Nonempty:=⟨_,⟨⟨actualStereoX 1 0,actualStereoXUnit 1 (by norm_num) 0⟩,rfl⟩⟩
  obtain ⟨a,ha,hmin⟩:=hR.exists_isMinOn hN continuous_id.continuousOn
  obtain ⟨b,hb,hmax⟩:=hR.exists_isMaxOn hN continuous_id.continuousOn
  have haP:0<a:=by
    obtain ⟨x,hx⟩:=ha
    rw [←hx]
    apply norm_pos_iff.mpr
    intro h
    have H:=x.property
    rw [h] at H
    norm_num [OnSphere,dot] at H
  have hbP:0<b:=lt_of_lt_of_le haP (hmin hb)
  exact ⟨a,b,haP,hbP,fun x=>⟨hmin ⟨x,rfl⟩,hmax ⟨x,rfl⟩⟩⟩

theorem actualIsometryNoSmallSubgroups {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F):
    letI:=actualIsometryGroupTopology F
    ∃ U:Set (ActualFinslerIsometryGroup F),IsOpen U ∧ (1:ActualFinslerIsometryGroup F)∈U ∧
      ∀ H:Subgroup (ActualFinslerIsometryGroup F),(H:Set (ActualFinslerIsometryGroup F))⊆U→H=⊥:=by
  letI:=actualIsometryGroupTopology F
  obtain ⟨a,b,ha,hb,hB⟩:=actualSphereAmbientNormBounds n
  let δ:=min (a/4) (1/4)
  have hδ:0<δ:=lt_min (by linarith) (by norm_num)
  let K:Set (Vec (Fin (n+1))):={p|a/2≤‖p‖ ∧ ‖p‖≤b+1}
  have hK:IsCompact K:=by
    have hball:IsCompact (Metric.closedBall (0:Vec (Fin (n+1))) (b+1)):=isCompact_closedBall _ _
    apply hball.of_isClosed_subset
    · exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    · intro p hp
      simpa [Metric.mem_closedBall,dist_zero_right] using hp.2
  have hK0:∀ p∈K,p≠0:=by
    intro p hp h
    change a/2 ≤ ‖p‖ ∧ ‖p‖ ≤ b+1 at hp
    rw [h,norm_zero] at hp
    exact (not_le_of_gt (by linarith:0<a/2)) hp.1
  obtain ⟨V,hVo,hV1,hV⟩:=actualIsometryUniformDerivative_nearIdentity hn P hShort K hK hK0 (1/4) (by norm_num)
  obtain ⟨W,hWo,hW1,hW⟩:=actualIsometryUniformDisplacement_nearIdentity hn P hShort δ hδ
  refine ⟨V∩W,hVo.inter hWo,⟨hV1,hW1⟩,?_⟩
  intro H hH
  apply le_antisymm _ bot_le
  intro A hA
  by_contra hA0
  have hA1:A≠1:=fun h=>hA0 (by simp [h])
  obtain ⟨x,hx⟩:∃ x:RoundSphereType n,A.val x≠x:=by
    by_contra H
    push_neg at H
    exact hA1 (actualFinslerIsometryGroup_effective F A 1 H)
  let D:Set ℝ:={d|∃ B∈H,∃ y:RoundSphereType n,d=‖(B.val y).val-y.val‖}
  have hDne:D.Nonempty:=⟨_,⟨A,hA,x,rfl⟩⟩
  have hDbd:BddAbove D:=⟨δ,by rintro d ⟨B,hB',y,rfl⟩;exact (hW B (hH hB').2 y).le⟩
  let m:=sSup D
  have hxP:0<‖(A.val x).val-x.val‖:=norm_pos_iff.mpr
    (fun h=>hx (Subtype.ext (sub_eq_zero.mp h)))
  have hm:0<m:=lt_of_lt_of_le hxP (le_csSup hDbd ⟨A,hA,x,rfl⟩)
  obtain ⟨d,hd,hlarge⟩:=exists_lt_of_lt_csSup hDne (by linarith only [hm]:3*m/4<m)
  obtain ⟨B,hBH,y,rfl⟩:=hd
  let z:=B.val y
  let Δ:=z.val-y.val
  have hΔ:‖Δ‖<δ:=hW B (hH hBH).2 y
  have hBall:∀ p∈Metric.closedBall y.val δ,p∈K:=by
    exact sphereDisplacementBall y.val a b δ ha (hB y) (min_le_left _ _) (min_le_right _ _)
  let f:=fun p:Vec (Fin (n+1))=>actualIsometryRadialExtension B p-p
  have hDer:∀ p∈Metric.closedBall y.val δ,
      HasFDerivAt f (fderiv ℝ (actualIsometryRadialExtension B) p-ContinuousLinearMap.id ℝ _) p:=by
    intro p hp
    exact ((actualIsometryRadialExtension_smoothAt hn P hShort B p (hK0 p (hBall p hp))).differentiableAt (by simp)).hasFDerivAt.sub (hasFDerivAt_id p)
  have hBound:∀ p∈Metric.closedBall y.val δ,
      ‖fderiv ℝ (actualIsometryRadialExtension B) p-ContinuousLinearMap.id ℝ _‖≤1/4:=
    fun p hp=>(hV B (hH hBH).1 p (hBall p hp)).le
  have hyBall:y.val∈Metric.closedBall y.val δ:=Metric.mem_closedBall_self hδ.le
  have hzBall:z.val∈Metric.closedBall y.val δ:=by
    simpa [Metric.mem_closedBall,dist_eq_norm,Δ] using hΔ.le
  have hLip:‖f z.val-f y.val‖≤(1/4)*‖z.val-y.val‖:=
    (convex_closedBall y.val δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun p hp => (hDer p hp).hasFDerivWithinAt) hBound hyBall hzBall
  have hyf:f y.val=Δ:=by unfold f Δ z;rw [actualIsometryRadialExtension_onSphere]
  have hzf:f z.val=((B*B).val y).val-z.val:=by unfold f z;rw [actualIsometryRadialExtension_onSphere];rfl
  have hM:‖((B*B).val y).val-y.val‖≤m:=le_csSup hDbd ⟨B*B,H.mul_mem hBH hBH,y,rfl⟩
  rw [hzf,hyf] at hLip
  exact sphereDisplacementDouble y.val z.val ((B*B).val y).val m hm hlarge hLip hM

end
end HomogeneousRanders
