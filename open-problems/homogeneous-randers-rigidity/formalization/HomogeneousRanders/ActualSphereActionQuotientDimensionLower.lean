import HomogeneousRanders.ActualSphereActionRelativeQuotientChart
import HomogeneousRanders.ActualSphereActionLowerSphereImage

/-! An actual smooth orbit parametrization through the identity
horizontal quotient chart cannot have fewer parameters than the
sphere dimension. This is a local Hausdorff-dimension argument
on a genuine open sphere neighbourhood, not an invocation of
topological invariance of domain. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal

def actualNorthSphereGraph {n:ℕ} (z:Vec (Fin n)):Vec (Fin (n+1)):=
  Fin.cons (Real.sqrt (1-dot z z)) z

theorem actualNorthSphereGraph_unit {n:ℕ} (z:Vec (Fin n)) (hz:dot z z<1):
    OnSphere (actualNorthSphereGraph z):=by
  unfold OnSphere
  rw [stereoSplit]
  change Real.sqrt (1-dot z z)*Real.sqrt (1-dot z z)+dot z z=1
  rw [←pow_two,Real.sq_sqrt (sub_nonneg.mpr hz.le)]
  ring

theorem actualNorthSphereGraph_continuous {n:ℕ}:
    Continuous (actualNorthSphereGraph (n:=n)):=by
  unfold actualNorthSphereGraph
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun k=>?_) i
  · simp only [Fin.cons_zero]
    exact Real.continuous_sqrt.comp (continuous_const.sub (by unfold dot;fun_prop))
  · simp only [Fin.cons_succ]
    exact continuous_apply k

theorem actualNorthSphereGraph_tail {n:ℕ} (z:Vec (Fin n)):
    stereoTail (actualNorthSphereGraph z)=z:=by
  funext i
  simp only [stereoTail,actualNorthSphereGraph,Fin.cons_succ]

def actualNorthSpherePole (n:ℕ):RoundSphereType n:=
  ⟨actualNorthSphereGraph 0,actualNorthSphereGraph_unit 0 (by simp [dot])⟩

theorem actualSphereOpenAtNorth_tail_hasOpen {n:ℕ}
    (O:Set (RoundSphereType n)) (hO:IsOpen O) (hz:actualNorthSpherePole n∈O):
    ∃ W:Set (Vec (Fin n)),IsOpen W∧(0:Vec (Fin n))∈W∧
      W⊆(fun x:RoundSphereType n=>stereoTail x.val) '' O:=by
  let U:Set (Vec (Fin n)):={z|dot z z<1}
  have hU:IsOpen U:=isOpen_lt (by unfold dot;fun_prop) continuous_const
  have hU0:(0:Vec (Fin n))∈U:=by simp [U,dot]
  let e:U→RoundSphereType n:=fun z=>⟨actualNorthSphereGraph z.val,
    actualNorthSphereGraph_unit z.val z.property⟩
  have he:Continuous e:=(actualNorthSphereGraph_continuous.comp continuous_subtype_val).subtype_mk _
  let W:=Subtype.val '' (e⁻¹' O)
  have hW:IsOpen W:=(hU.isOpenMap_subtype_val) _ (hO.preimage he)
  refine ⟨W,hW,⟨⟨0,hU0⟩,hz,rfl⟩,?_⟩
  rintro z ⟨p,hp,rfl⟩
  exact ⟨e p,hp,actualNorthSphereGraph_tail p.val⟩

variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem actualSphereHorizontalQuotient_dimensionLower {n:ℕ}
    (D:ActualFiniteMatrixEmbedding G) (H:Subgroup G) [CompactSpace H]
    (C:ActualRelativeGroupChart D H)
    (E:(G⧸H)≃ₜRoundSphereType n)
    (hNorth:E ((1:G):G⧸H)=actualNorthSpherePole n)
    (hSmooth:ContDiff ℝ 1 (fun m:C.M=>
      stereoTail (E (actualRelativeHorizontalQuotient D H C m)).val)):
    n≤Module.finrank ℝ C.M:=by
  by_contra! hdim
  let f:=fun m:C.M=>stereoTail (E (actualRelativeHorizontalQuotient D H C m)).val
  have hDense:Dense (Set.range f)ᶜ:=dense_compl_of_dimH_lt_finrank
    (hSmooth.dimH_range_le.trans_lt (by
      simp [Vec,Module.finrank_fintype_fun_eq_card]
      exact_mod_cast hdim))
  obtain ⟨r,hr,O,hO,hO1,e,hE⟩:=actualRelativeHorizontalQuotient_chart D H C
  let A:=E '' O
  have hA:IsOpen A:=E.isOpenMap _ hO
  have hAN:actualNorthSpherePole n∈A:=⟨(1:G),hO1,hNorth⟩
  obtain ⟨W,hW,hW0,hCover⟩:=actualSphereOpenAtNorth_tail_hasOpen A hA hAN
  obtain ⟨w,hNot,hw⟩:=hDense.exists_mem_open hW ⟨0,hW0⟩
  obtain ⟨x,hx,hTail⟩:=hCover hw
  obtain ⟨q,hq,rfl⟩:=hx
  let m:=e.symm ⟨q,hq⟩
  have hm:actualRelativeHorizontalQuotient D H C m.val=q:=by
    rw [←hE m,show e m=⟨q,hq⟩ from e.apply_symm_apply _]
  apply hNot
  exact ⟨m.val,by rw [show f m.val=stereoTail (E (actualRelativeHorizontalQuotient D H C m.val)).val from rfl,hm];exact hTail⟩

end
end HomogeneousRanders
