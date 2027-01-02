import HomogeneousRanders.ActualSphereActionRelativeGroupProductChart

/-! Two sufficiently small horizontal exponentials in the
relative product chart represent the same right coset only
if their horizontal coordinates are equal. This proves
genuine local uniqueness, using the closed subgroup's near
exponential criterion and injectivity of the actual chart. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
section
variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

end

theorem actualMatrixGroupChart_one_value {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (D:ActualFiniteMatrixEmbedding G)
    (C:ActualMatrixGroupChartDatum D):
    actualMatrixGroupChart D C 1=0:=by
  change (C.e.symm (D.φ 1).val).1=0
  have h0:C.e 0=1:=by rw [C.forward];simp [actualMatrixComplementExponential,NormedSpace.exp_zero]
  rw [map_one,Units.val_one,←h0,C.e.left_inv (C.sourceU C.h0)]
  rfl

theorem actualRelativeHorizontal_eventual_unique {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (D:ActualFiniteMatrixEmbedding G)
    (H:Subgroup G) [CompactSpace H] (C:ActualRelativeGroupChart D H):
    ∀ᶠ p in 𝓝 (0:C.M×C.M),
      (actualMatrixGroupExp D p.1.val)⁻¹*actualMatrixGroupExp D p.2.val∈H→
        p.1=p.2:=by
  let L:=actualMatrixGroupDirections D
  let N:=actualMatrixRestrictedDirections D H
  obtain ⟨r,hr,hBall⟩:=Metric.mem_nhds_iff.mp (C.openU.mem_nhds C.zeroMem)
  obtain ⟨K⟩:=actualMatrixGroupChartDatum_exists D
  let c:=actualMatrixGroupChart.{_,_,0} D K
  let d:=fun p:C.M×C.M=>(actualMatrixGroupExp D p.1.val)⁻¹*actualMatrixGroupExp D p.2.val
  have hd:Continuous d:=((actualMatrixGroupExp_continuous D).comp
    (continuous_subtype_val.comp continuous_fst)).inv.mul
    ((actualMatrixGroupExp_continuous D).comp (continuous_subtype_val.comp continuous_snd))
  have hd0:d 0=1:=by simp [d]
  have hdt:Tendsto d (𝓝 0) (𝓝 (1:G)):=by simpa [hd0] using (hd.continuousAt (x:=(0:C.M×C.M))).tendsto
  have hc1:(1:G)∈c.source:=actualMatrixGroupChart_one.{_,_,0} D K
  have hc0:c 1=0:=actualMatrixGroupChart_one_value D K
  have hc:ContinuousAt c (1:G):=c.continuousOn.continuousAt (c.open_source.mem_nhds hc1)
  let q:=fun p:C.M×C.M=>c (d p)
  have hqt:Tendsto q (𝓝 0) (𝓝 (0:L)):=by
    simpa [q,hc0] using hc.tendsto.comp hdt
  have hm1:∀ᶠ p in 𝓝 (0:C.M×C.M),‖p.1‖<r:=by
    exact (continuous_fst.continuousAt (x:=(0:C.M×C.M))).norm.tendsto.eventually
      (gt_mem_nhds (by simpa using hr))
  have hm2:∀ᶠ p in 𝓝 (0:C.M×C.M),‖p.2‖<r:=by
    exact (continuous_snd.continuousAt (x:=(0:C.M×C.M))).norm.tendsto.eventually
      (gt_mem_nhds (by simpa using hr))
  have hqN:∀ᶠ p in 𝓝 (0:C.M×C.M),‖q p‖<r:=
    hqt.norm.eventually (gt_mem_nhds (by simpa using hr))
  have hqH:=hqt.eventually (actualMatrixRestrictedDirections_nearExp_iff D H)
  have hSrc:=hdt.eventually (c.open_source.mem_nhds hc1)
  filter_upwards [hm1,hm2,hqN,hqH,hSrc] with p hp1 hp2 hpq hpH hpd hp
  have hExp:actualMatrixGroupExp D (q p)=d p:=c.left_inv hpd
  have hN:q p∈N:=hpH.mp (by rw [hExp];exact hp)
  let k:N:=⟨q p,hN⟩
  have h1:(p.1,k)∈C.U:=hBall (by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff]
    exact ⟨hp1,hpq⟩)
  have h2:(p.2,0)∈C.U:=hBall (by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff,norm_zero]
    exact ⟨hp2,hr⟩)
  have he:C.e (p.1,k)=C.e (p.2,0):=by
    rw [C.forward _ h1,C.forward _ h2]
    change actualMatrixGroupExp D p.1.val*actualMatrixGroupExp D (q p)=
      actualMatrixGroupExp D p.2.val*actualMatrixGroupExp D 0
    have hz : actualMatrixGroupExp D 0 = 1 := by
      apply D.injectiveφ
      apply Units.ext
      rw [actualMatrixGroupExp_value,map_one]
      change NormedSpace.exp ℝ (0:D.A) = 1
      exact NormedSpace.exp_zero
    rw [hExp,hz]
    simp [d]
  exact congrArg Prod.fst (C.e.injOn (C.sourceU h1) (C.sourceU h2) he)

theorem actualRelativeHorizontal_unique_onBall {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (D:ActualFiniteMatrixEmbedding G)
    (H:Subgroup G) [CompactSpace H] (C:ActualRelativeGroupChart D H):
    ∃ r:ℝ,0<r ∧ ∀ m m':C.M,‖m‖<r→‖m'‖<r→
      (actualMatrixGroupExp D m.val)⁻¹*actualMatrixGroupExp D m'.val∈H→m=m':=by
  obtain ⟨r,hr,h⟩:=Metric.mem_nhds_iff.mp (actualRelativeHorizontal_eventual_unique D H C)
  refine ⟨r,hr,?_⟩
  intro m m' hm hm' hH
  exact h (show (m,m')∈Metric.ball (0:C.M×C.M) r by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff]
    exact ⟨hm,hm'⟩) hH

end
end HomogeneousRanders
