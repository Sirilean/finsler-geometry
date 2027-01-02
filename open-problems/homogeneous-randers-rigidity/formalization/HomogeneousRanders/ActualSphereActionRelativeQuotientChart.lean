import HomogeneousRanders.ActualSphereActionRelativeHorizontalUnique
import Mathlib.Topology.Algebra.Group.Quotient

/-! A genuine chart on G/H obtained from small horizontal
exponentials. The quotient image is open because an open
horizontal set times a fixed open vertical ball has open
image in G; vertical exponentials belong to H. The chart is
one-to-one by the actual relative product uniqueness. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
section
variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

def actualRelativeHorizontalQuotient (D:ActualFiniteMatrixEmbedding G)
    (H:Subgroup G) [CompactSpace H] (C:ActualRelativeGroupChart D H) (m:C.M):G⧸H:=
  QuotientGroup.mk (actualMatrixGroupExp D m.val : G)

end

theorem actualRelativeHorizontalQuotient_continuous {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (D:ActualFiniteMatrixEmbedding G)
    (H:Subgroup G) [CompactSpace H] (C:ActualRelativeGroupChart D H):
    Continuous (actualRelativeHorizontalQuotient D H C):=
  QuotientGroup.continuous_mk.comp ((actualMatrixGroupExp_continuous D).comp continuous_subtype_val)

theorem actualRelativeHorizontalQuotient_openImage {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (D:ActualFiniteMatrixEmbedding G)
    (H:Subgroup G) [CompactSpace H] (C:ActualRelativeGroupChart D H)
    (W:Set C.M) (V:Set (actualMatrixRestrictedDirections D H))
    (hW:IsOpen W) (hV:IsOpen V) (h0:(0:actualMatrixRestrictedDirections D H)∈V)
    (hWV:W×ˢV⊆C.U):
    IsOpen (actualRelativeHorizontalQuotient D H C '' W):=by
  let F:=actualRelativeHorizontalQuotient D H C
  have he:F '' W=((↑):G→G⧸H) '' (C.e '' (W×ˢV)):=by
    ext q
    constructor
    · rintro ⟨m,hm,rfl⟩
      refine ⟨C.e (m,0),⟨(m,0),⟨hm,h0⟩,rfl⟩,?_⟩
      rw [C.forward (m,0) (hWV ⟨hm,h0⟩)]
      exact QuotientGroup.mk_mul_of_mem (actualMatrixGroupExp D m.val) (actualMatrixRestrictedDirections_exp_mem D H (0:actualMatrixRestrictedDirections D H).property)
    · rintro ⟨g,⟨p,hp,rfl⟩,rfl⟩
      refine ⟨p.1,hp.1,?_⟩
      rw [C.forward _ (hWV hp)]
      exact (QuotientGroup.mk_mul_of_mem (actualMatrixGroupExp D p.1.val) (actualMatrixRestrictedDirections_exp_mem D H p.2.property)).symm
  rw [he]
  exact QuotientGroup.isOpenMap_coe _ (C.e.isOpen_image_of_subset_source (hW.prod hV) (hWV.trans C.sourceU))

theorem actualRelativeHorizontalQuotient_chart {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (D:ActualFiniteMatrixEmbedding G)
    (H:Subgroup G) [CompactSpace H] (C:ActualRelativeGroupChart D H):
    ∃ (r:ℝ) (_hr:0<r) (O:Set (G⧸H)),
      IsOpen O ∧ ((1:G):G⧸H)∈O ∧
      ∃ e:(Metric.ball (0:C.M) r)≃ₜO,
        ∀ m:Metric.ball (0:C.M) r,(e m).val=actualRelativeHorizontalQuotient D H C m.val:=by
  obtain ⟨r1,hr1,hu⟩:=actualRelativeHorizontal_unique_onBall D H C
  obtain ⟨r2,hr2,hU⟩:=Metric.mem_nhds_iff.mp (C.openU.mem_nhds C.zeroMem)
  let r:=min r1 r2
  have hr:0<r:=lt_min hr1 hr2
  let W:=Metric.ball (0:C.M) r
  let V:=Metric.ball (0:actualMatrixRestrictedDirections D H) r
  have hWV:W×ˢV⊆C.U:=by
    intro p hp
    apply hU
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff]
    exact ⟨(by simpa [W,Metric.mem_ball,dist_zero_right] using hp.1 : ‖p.1‖<r).trans_le (min_le_right _ _),
      (by simpa [V,Metric.mem_ball,dist_zero_right] using hp.2 : ‖p.2‖<r).trans_le (min_le_right _ _)⟩
  let F:=actualRelativeHorizontalQuotient D H C
  let O:=F '' W
  have hO:IsOpen O:=actualRelativeHorizontalQuotient_openImage D H C W V
    Metric.isOpen_ball Metric.isOpen_ball (Metric.mem_ball_self hr) hWV
  have h1:((1:G):G⧸H)∈O:=by
    refine ⟨0,Metric.mem_ball_self hr,?_⟩
    have hz : actualMatrixGroupExp D 0 = 1 := by
      apply D.injectiveφ
      apply Units.ext
      rw [actualMatrixGroupExp_value,map_one]
      change NormedSpace.exp ℝ (0:D.A) = 1
      exact NormedSpace.exp_zero
    simp [F,actualRelativeHorizontalQuotient,hz]
  let f:W→O:=fun x=>⟨F x.val,⟨x.val,x.property,rfl⟩⟩
  have hfi:Function.Injective f:=by
    intro a b he
    apply Subtype.ext
    have h1a:‖a.val‖<r1:=(by simpa only [W,Metric.mem_ball,dist_zero_right] using a.property : ‖a.val‖<r).trans_le (min_le_left _ _)
    have h1b:‖b.val‖<r1:=(by simpa only [W,Metric.mem_ball,dist_zero_right] using b.property : ‖b.val‖<r).trans_le (min_le_left _ _)
    exact hu a.val b.val h1a h1b (QuotientGroup.eq.mp (congrArg Subtype.val he))
  have hfs:Function.Surjective f:=by
    rintro ⟨y,⟨x,hx,rfl⟩⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  let E:=Equiv.ofBijective f ⟨hfi,hfs⟩
  have hfc:Continuous E:=((actualRelativeHorizontalQuotient_continuous D H C).comp continuous_subtype_val).subtype_mk _
  have hfo:IsOpenMap E:=by
    intro A hA
    let W0:Set C.M:=Subtype.val '' A
    have hW0:IsOpen W0:=(IsOpen.isOpenMap_subtype_val Metric.isOpen_ball) A hA
    have hW0sub:W0⊆W:=by rintro _ ⟨a,ha,rfl⟩;exact a.property
    have hW0V:W0×ˢV⊆C.U:=fun _ p=>hWV ⟨hW0sub p.1,p.2⟩
    have hImg:IsOpen (F '' W0):=actualRelativeHorizontalQuotient_openImage D H C W0 V
      hW0 Metric.isOpen_ball (Metric.mem_ball_self hr) hW0V
    have he:E '' A=((↑):O→G⧸H) ⁻¹' (F '' W0):=by
      ext y
      constructor
      · rintro ⟨a,ha,rfl⟩
        exact ⟨a.val,⟨a,ha,rfl⟩,rfl⟩
      · rintro ⟨a,⟨a',ha',rfl⟩,he⟩
        exact ⟨a',ha',Subtype.ext he⟩
    rw [he]
    exact hImg.preimage continuous_subtype_val
  let e:W≃ₜO:=E.toHomeomorphOfContinuousOpen hfc hfo
  exact ⟨r,hr,O,hO,h1,e,fun _=>rfl⟩

end
end HomogeneousRanders
