import HomogeneousRanders.ActualSphereActionPointwiseCompactGroup

/-! Equip the actual effective F-isometry subgroup itself with
its pointwise-value topology. This proves compact Hausdorff
topological-group structure and continuous sphere action, but
does not posit the remaining classical Lie-group theorem. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology

def actualIsometryGroupTopology {n:ℕ} (F:SphereMetric (Fin (n+1))):
    TopologicalSpace (ActualFinslerIsometryGroup F):=
  TopologicalSpace.induced (actualIsometryValueEquiv F) inferInstance

def actualIsometryGroupValueHomeomorph {n:ℕ} (F:SphereMetric (Fin (n+1))):
    @Homeomorph (ActualFinslerIsometryGroup F) (ActualSphereValueSpace F)
      (actualIsometryGroupTopology F) inferInstance:=by
  letI:=actualIsometryGroupTopology F
  let e:=actualIsometryValueEquiv F
  have h: IsInducing e:=⟨rfl⟩
  have hc:Continuous e:=h.continuous
  have hi:Continuous e.symm:=h.continuous_iff.mpr (by
    have he:e ∘ e.symm=id:=funext e.apply_symm_apply
    rw [he]
    exact continuous_id)
  exact ⟨e,hc,hi⟩

theorem actualIsometryGroup_T2 {n:ℕ} (F:SphereMetric (Fin (n+1))):
    @T2Space (ActualFinslerIsometryGroup F) (actualIsometryGroupTopology F):=by
  letI:=actualIsometryGroupTopology F
  exact (actualIsometryGroupValueHomeomorph F).isEmbedding.t2Space

theorem actualIsometryGroup_compact {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F):
    @CompactSpace (ActualFinslerIsometryGroup F) (actualIsometryGroupTopology F):=by
  letI:=actualIsometryGroupTopology F
  letI:=actualSphereValueSpace_compact hn P hShort
  let H:=actualIsometryGroupValueHomeomorph F
  exact ⟨by rw [←H.symm.surjective.range_eq]; exact isCompact_range H.symm.continuous⟩

theorem actualIsometryGroup_topological {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F):
    letI:=actualIsometryGroupTopology F
    IsTopologicalGroup (ActualFinslerIsometryGroup F):=by
  letI:=actualIsometryGroupTopology F
  let H:=actualIsometryGroupValueHomeomorph F
  have hm:Continuous (fun p:ActualFinslerIsometryGroup F×ActualFinslerIsometryGroup F=>p.1*p.2):=by
    have he:(fun p:ActualFinslerIsometryGroup F×ActualFinslerIsometryGroup F=>p.1*p.2)=
      H.symm ∘ (fun p=>actualSphereValueMultiply (H p.1) (H p.2)):=by
      funext p
      change p.1*p.2=H.symm (H (H.symm (H p.1)*H.symm (H p.2)))
      rw [H.symm_apply_apply,H.symm_apply_apply,H.symm_apply_apply]
    rw [he]
    exact H.symm.continuous.comp ((actualSphereValueMultiply_continuous hn P hShort).comp
      ((H.continuous.comp continuous_fst).prodMk (H.continuous.comp continuous_snd)))
  have hi:Continuous (fun a:ActualFinslerIsometryGroup F=>a⁻¹):=by
    have he:(fun a:ActualFinslerIsometryGroup F=>a⁻¹)=
      H.symm ∘ actualSphereValueInverse ∘ H:=by
      funext a
      change a⁻¹=H.symm (H ((H.symm (H a))⁻¹))
      rw [H.symm_apply_apply,H.symm_apply_apply]
    rw [he]
    exact H.symm.continuous.comp ((actualSphereValueInverse_continuous hn P hShort).comp H.continuous)
  letI:ContinuousMul (ActualFinslerIsometryGroup F):=⟨hm⟩
  letI:ContinuousInv (ActualFinslerIsometryGroup F):=⟨hi⟩
  exact {}

theorem actualIsometryGroup_action_continuous {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F):
    letI:=actualIsometryGroupTopology F
    Continuous (fun p:ActualFinslerIsometryGroup F×RoundSphereType n=>p.1.val p.2):=by
  letI:=actualIsometryGroupTopology F
  let H:=actualIsometryGroupValueHomeomorph F
  exact (actualSphereValueEvaluation_continuous hn P hShort).comp
    ((H.continuous.comp continuous_fst).prodMk continuous_snd)

end
end HomogeneousRanders
