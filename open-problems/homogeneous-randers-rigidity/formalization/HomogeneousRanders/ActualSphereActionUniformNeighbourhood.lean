import HomogeneousRanders.ActualSphereActionRadialDerivativeContinuity

/-! Uniform derivative control on compact subsets of the
punctured ambient space and uniform sphere displacement near
the identity, derived by projection of the closed bad set
from a compact parameter factor. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff

theorem actualCompactUniformStrict {G K:Type*}
    [TopologicalSpace G] [TopologicalSpace K] [CompactSpace K]
    (a:G) (f:G×K→ℝ) (hf:Continuous f) (ε:ℝ) (h:∀ x:K,f (a,x)<ε):
    ∃ U:Set G,IsOpen U ∧ a∈U ∧ ∀ g∈U,∀ x:K,f (g,x)<ε:=by
  let B:Set (G×K):={p|ε≤f p}
  have hB:IsClosed B:=isClosed_le continuous_const hf
  let U:=(Prod.fst '' B)ᶜ
  have hU:IsOpen U:=(isClosedMap_fst_of_compactSpace B hB).isOpen_compl
  have ha:a∈U:=by
    rintro ⟨⟨g,x⟩,hg,hga⟩
    change g=a at hga
    subst g
    exact (not_le_of_gt (h x)) hg
  refine ⟨U,hU,ha,?_⟩
  intro g hg x
  by_contra H
  exact hg ⟨(g,x),not_lt.mp H,rfl⟩

theorem actualIsometryUniformDisplacement_nearIdentity {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F)
    (ε:ℝ) (hε:0<ε):
    letI:=actualIsometryGroupTopology F
    ∃ U:Set (ActualFinslerIsometryGroup F),IsOpen U ∧ (1:ActualFinslerIsometryGroup F)∈U ∧
      ∀ A∈U,∀ x:RoundSphereType n,‖(A.val x).val-x.val‖<ε:=by
  letI:=actualIsometryGroupTopology F
  letI:=actualCoordinateSphereCompactSpace n
  let f:=fun z:ActualFinslerIsometryGroup F×RoundSphereType n=>‖(z.1.val z.2).val-z.2.val‖
  have hf:Continuous f:=continuous_norm.comp
    ((continuous_subtype_val.comp (actualIsometryGroup_action_continuous hn P hShort)).sub
      (continuous_subtype_val.comp continuous_snd))
  exact actualCompactUniformStrict 1 f hf ε (fun x=>by change ‖x.val-x.val‖<ε;simpa using hε)

theorem actualIsometryUniformDerivative_nearIdentity {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F)
    (K:Set (Vec (Fin (n+1)))) (hK:IsCompact K) (hK0:∀ p∈K,p≠0)
    (ε:ℝ) (hε:0<ε):
    letI:=actualIsometryGroupTopology F
    ∃ U:Set (ActualFinslerIsometryGroup F),IsOpen U ∧ (1:ActualFinslerIsometryGroup F)∈U ∧
      ∀ A∈U,∀ p∈K,
        ‖fderiv ℝ (actualIsometryRadialExtension A) p-
          ContinuousLinearMap.id ℝ (Vec (Fin (n+1)))‖<ε:=by
  letI:=actualIsometryGroupTopology F
  letI:CompactSpace K:=isCompact_iff_compactSpace.mp hK
  let f:=fun z:ActualFinslerIsometryGroup F×K=>
    ‖fderiv ℝ (actualIsometryRadialExtension z.1) z.2.val-
      ContinuousLinearMap.id ℝ (Vec (Fin (n+1)))‖
  have hf:Continuous f:=by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact continuous_norm.continuousAt.comp
      (((actualIsometryRadialExtension_jointDerivative hn P hShort z.1 z.2.val (hK0 _ z.2.property)).comp (f:=fun w:ActualFinslerIsometryGroup F×K => (w.1,w.2.val))
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousAt).sub continuousAt_const)
  obtain ⟨U,hU,h1,hb⟩:=actualCompactUniformStrict 1 f hf ε (fun p=>by
    unfold f
    rw [actualIsometryRadialExtension_identity,fderiv_id,sub_self,norm_zero]
    exact hε)
  exact ⟨U,hU,h1,fun A hA p hp=>hb A hA ⟨p,hp⟩⟩

end
end HomogeneousRanders
