import HomogeneousRanders.AbstractCoveringLocalSheets

/-! The genuine tangent chart has an actual inverse homeomorphism
on its range. The upstairs unit-state fibre-product equivalence
is continuous in both directions, by the same local chart
coordinates. This identifies the actual smooth pulled-back
geodesic state with the topological covering lift. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
universe u v w
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
  {E : Type w} [TopologicalSpace E] [T2Space E] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)

def abstractTangentChartHomeomorph (i : I) :
    AbstractTangentChartDomain A i≃ₜ range (abstractTangentChartMap A i) := by
  exact (abstractTangentChartOpenEmbedding A i).isEmbedding.toHomeomorph

theorem abstractTangentCoordinateVelocityContinuousOn (i : I) :
    ContinuousOn (abstractTangentCoordinateVelocity A i) (abstractTangentBase A ⁻¹' (A.chart i).source) := by
  rw [←abstractTangentChartRange]
  let H := abstractTangentChartHomeomorph A i
  have he : (range (abstractTangentChartMap A i)).restrict (abstractTangentCoordinateVelocity A i)=
      (Prod.snd : AbstractTangentChartDomain A i→Vec (Fin n)) ∘ H.symm := by
    funext z
    have h := congrArg Subtype.val (H.apply_symm_apply z)
    change abstractTangentChartMap A i (H.symm z)=z.val at h
    change abstractTangentCoordinateVelocity A i z.val = (H.symm z).2
    rw [←h,abstractTangentCoordinateVelocitySame]
  apply continuousOn_iff_continuous_restrict.mpr
  rw [he]
  exact continuous_snd.comp H.symm.continuous

variable (p : E→M) (hLocal : IsLocalHomeomorph p)
local notation "B" => abstractPullbackFinslerAtlas A p hLocal

theorem abstractCoverTangentDownContinuous :
    Continuous (abstractCoverTangentDown A p hLocal) := by
  apply (isQuotientMap_quotient_mk' (s:=abstractTangentSetoid B)).continuous_iff.mpr
  apply continuous_sigma_iff.mpr
  intro j
  let f : AbstractTangentChartDomain B j → AbstractTangentChartDomain A j.i := fun z =>
    (⟨z.1.val,abstractCoverAtlasChartTarget A p j _ z.1.property⟩,z.2)
  have hf : Continuous f := by
    have h : Continuous (fun z : AbstractTangentChartDomain B j => z.1.val) := continuous_subtype_val.comp continuous_fst
    exact (h.subtype_mk (fun z => abstractCoverAtlasChartTarget A p j _ z.1.property)).prodMk continuous_snd
  exact (abstractTangentChartMapContinuous A j.i).comp hf

theorem abstractCoverUnitDownContinuous :
    Continuous (abstractCoverUnitDown A p hLocal) :=
  ((abstractCoverTangentDownContinuous A p hLocal).comp continuous_subtype_val).subtype_mk _

theorem abstractCoverUnitFibreProductContinuous :
    Continuous (abstractCoverUnitFibreProduct A p hLocal) :=
  ((abstractUnitStateBaseContinuous B).prodMk (abstractCoverUnitDownContinuous A p hLocal)).subtype_mk _

theorem abstractCoverUnitFibreProductInverseContinuous :
    Continuous (abstractCoverUnitFibreProductEquiv A p hLocal).symm := by
  let L := abstractCoverUnitFibreProductEquiv A p hLocal
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨j,hj⟩ := (B).cover z.val.1
  let W : Set (AbstractCoverPullbackState p (abstractUnitStateBase A)) :=
    {w | w.val.1∈((B).chart j).source}
  have hW : IsOpen W := ((B).chart j).open_source.preimage (abstractPullbackStateBaseContinuous p _)
  have hzW : z∈W := hj
  let q : W→((B).chart j).target := fun w=>⟨(B).chart j w.val.val.1,((B).chart j).map_source w.property⟩
  let V : W→Vec (Fin n) := fun w=>abstractStateVelocity A j.i w.val.val.2
  have hq : Continuous q := (((B).chart j).continuousOn_toFun.comp_continuous
    ((abstractPullbackStateBaseContinuous p _).comp continuous_subtype_val)
    (fun w=>w.property)).subtype_mk _
  have hDown : Continuous (fun w : W=>w.val.val.2.val) :=
    continuous_subtype_val.comp ((abstractPullbackStateProjectionContinuous p _).comp continuous_subtype_val)
  have hV : Continuous V := (abstractTangentCoordinateVelocityContinuousOn A j.i).comp_continuous hDown
    (fun w=>by
      change abstractUnitStateBase A w.val.val.2∈(A.chart j.i).source
      rw [←w.val.property,congrFun j.over w.val.val.1]
      exact w.property.2)
  let T := fun w : W=>abstractTangentChartMap B j (q w,V w)
  have hT : Continuous T := (abstractTangentChartMapContinuous B j).comp (hq.prodMk hV)
  have hEq : ∀ w : W,T w=(L.symm w.val).val := by
    intro w
    let y := L.symm w.val
    have he : abstractCoverUnitFibreProduct A p hLocal y=w.val := L.apply_symm_apply w.val
    have hb : abstractUnitStateBase B y=w.val.val.1 :=
      congrArg Prod.fst (congrArg Subtype.val he)
    have hd : abstractCoverTangentDown A p hLocal y.val=w.val.val.2.val :=
      congrArg Subtype.val (congrArg Prod.snd (congrArg Subtype.val he))
    have hjy : abstractUnitStateBase B y∈((B).chart j).source := hb.symm ▸ w.property
    have hR : y.val∈range (abstractTangentChartMap B j) := by rw [abstractTangentChartRange];exact hjy
    obtain ⟨u,hu⟩ := hR
    have hbq : u.1=q w := by
      apply Subtype.ext
      change u.1.val=(B).chart j w.val.val.1
      rw [←hb]
      change u.1.val=(B).chart j (abstractTangentBase B y.val)
      rw [←hu]
      exact (((B).chart j).right_inv u.1.property).symm
    have hbv : u.2=V w := by
      rw [←hu] at hd
      change abstractTangentChartMap A j.i
        (⟨u.1.val,abstractCoverAtlasChartTarget A p j u.1.val u.1.property⟩,u.2)=w.val.val.2.val at hd
      unfold V abstractStateVelocity
      rw [←hd,abstractTangentCoordinateVelocitySame]
    unfold T
    rw [←hbq,←hbv,hu]
  have he : W.restrict L.symm=(fun w : W=>⟨T w,by rw [hEq w];exact (L.symm w.val).property⟩) := by
    funext w
    exact Subtype.ext (hEq w).symm
  have hC : ContinuousOn L.symm W := continuousOn_iff_continuous_restrict.mpr
    (he.symm ▸ hT.subtype_mk _)
  exact (hC z hzW).continuousAt (hW.mem_nhds hzW)

def abstractCoverUnitFibreProductHomeomorph :
    AbstractManifoldUnitState B≃ₜ AbstractCoverPullbackState p (abstractUnitStateBase A) :=
  { toEquiv:=abstractCoverUnitFibreProductEquiv A p hLocal,
    continuous_toFun:=abstractCoverUnitFibreProductContinuous A p hLocal,
    continuous_invFun:=abstractCoverUnitFibreProductInverseContinuous A p hLocal }

end
end HomogeneousRanders
