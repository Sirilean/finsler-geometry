import HomogeneousRanders.AbstractGaugeTerminalCollar
import HomogeneousRanders.ActualUniversalDeckGroup
import HomogeneousRanders.ActualCollapsedPolarDomain

/-! Constant positive flag curvature, general universal-cover
topological bridge. In the original general manifold geometry the
solution sin(t) supplies the common radius pi, the first-conjugacy
derivative supplies the interior exponential charts, and terminal
velocity reversal supplies the collar. The present theorems prove
the actual topological conclusion from those concrete geometric
inputs, without assuming compactness of the target manifold. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Topology Filter
variable {n : ℕ}

def abstractGaugeInteriorProjection (G : CollapseGauge n) (T : ℝ)
    (U : Set (Vec (Fin n))) (hU : ∀ v∈U,G.N v<T) (v : U) :
    CollapseGaugeQuotient G T :=
  Quotient.mk _ ⟨v.val,(hU v.val v.property).le⟩

theorem abstractGaugeInteriorProjectionOpen (hn : 1≤n)
    (G : CollapseGauge n) {T : ℝ} (hT : 0<T)
    (U : Set (Vec (Fin n))) (hUo : IsOpen U) (hU : ∀ v∈U,G.N v<T) :
    IsOpenEmbedding (abstractGaugeInteriorProjection G T U hU) := by
  letI : CompactSpace (CollapseGaugeDisk G T) :=
    isCompact_iff_compactSpace.mp (abstractGaugeDiskCompact hn G T)
  let e0 := abstractGaugeCollapseHomeomorph hn G hT
  letI : T2Space (CollapseGaugeQuotient G T) :=
    T2Space.of_injective_continuous e0.injective e0.continuous
  let Q := abstractGaugeInteriorProjection G T U hU
  let p := fun v : CollapseGaugeDisk G T=>Quotient.mk (collapseGaugeSetoid G T) v
  let i := fun v : U=>(⟨v.val,(hU v.val v.property).le⟩ : CollapseGaugeDisk G T)
  have hp : Continuous p := continuous_quot_mk
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  have hQ : Continuous Q := hp.comp hi
  have hInj : Injective Q := by
    intro a b hab
    have he := Quotient.exact hab
    change i a=i b ∨ (G.N (i a).val=T ∧ G.N (i b).val=T) at he
    rcases he with he|he
    · exact Subtype.ext (congrArg (fun x : CollapseGaugeDisk G T => x.val) he)
    · exact ((ne_of_lt (hU a.val a.property)) he.1).elim
  have hOpen : IsOpenMap Q := by
    intro O hO
    obtain ⟨W,hWo,hWE⟩ := isOpen_induced_iff.mp hO
    let B := (Subtype.val : CollapseGaugeDisk G T→Vec (Fin n)) ⁻¹' (U∩W)
    have hBo : IsOpen B := (hUo.inter hWo).preimage continuous_subtype_val
    have hQB : Q '' O=p '' B := by
      ext a
      constructor
      · rintro ⟨v,hv,rfl⟩
        exact ⟨i v,⟨v.property,by rw [←hWE] at hv;exact hv⟩,rfl⟩
      · rintro ⟨v,hv,rfl⟩
        exact ⟨⟨v.val,hv.1⟩,by rw [←hWE];exact hv.2,by congr 1⟩
    have hcomp : (p '' B)ᶜ=p '' Bᶜ := by
      ext a
      constructor
      · intro ha
        obtain ⟨v,rfl⟩ := Quotient.exists_rep a
        exact ⟨v,fun hv=>ha ⟨v,hv,rfl⟩,rfl⟩
      · rintro ⟨v,hv,rfl⟩ ⟨w,hw,he⟩
        have hh := Quotient.exact he
        change w=v ∨ (G.N w.val=T ∧ G.N v.val=T) at hh
        rcases hh with hh|hh
        · exact hv (hh ▸ hw)
        · exact (ne_of_lt (hU w.val hw.1)) hh.1
    rw [hQB,←isClosed_compl_iff,hcomp]
    exact (hBo.isClosed_compl.isCompact.image hp).isClosed
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap hQ hInj hOpen

section GeneralTarget
variable {X : Type*} [TopologicalSpace X] [T2Space X]
  (G : CollapseGauge n) (T : ℝ) (exp : Vec (Fin n)→X)
  (hB : ∀ v w : CollapseGaugeDisk G T,G.N v.val=T→G.N w.val=T→exp v.val=exp w.val)

def abstractGeneralCollapsedExponential : CollapseGaugeQuotient G T→X :=
  abstractGaugeEndpointDescend G T (fun v=>exp v.val) hB

theorem abstractGaugeInteriorLocalHomeomorph
    (hn : 1≤n) (hT : 0<T)
    (hLocal : IsLocalHomeomorphOn exp {v | G.N v<T}) :
    IsLocalHomeomorphOn (abstractGeneralCollapsedExponential G T exp hB)
      {q | abstractGaugeRadius G T q<T} := by
  let f := abstractGeneralCollapsedExponential G T exp hB
  rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
  intro q hq
  obtain ⟨v,rfl⟩ := Quotient.exists_rep q
  have hv : G.N v.val<T := hq
  obtain ⟨U,hU,hE⟩ := (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).mp hLocal v.val hv
  obtain ⟨W,hWU,hWo,hWv⟩ := mem_nhds_iff.mp hU
  let S := W∩{z : Vec (Fin n) | G.N z<T}
  have hSo : IsOpen S := hWo.inter (isOpen_lt G.continuousN continuous_const)
  have hSv : v.val∈S := ⟨hWv,hv⟩
  have hSU : S⊆U := fun _ h=>hWU h.1
  have hES : IsOpenEmbedding (S.restrict exp) :=
    hE.comp ⟨IsEmbedding.inclusion hSU,by rw [Set.range_inclusion];exact isOpen_induced hSo⟩
  let Q := abstractGaugeInteriorProjection G T S (fun _ h=>h.2)
  have hQ := abstractGaugeInteriorProjectionOpen hn G hT S hSo (fun _ h=>h.2)
  let V := range Q
  have hVo : IsOpen V := hQ.isOpen_range
  have hvV : Quotient.mk (collapseGaugeSetoid G T) v∈V := by
    refine ⟨⟨v.val,hSv⟩,?_⟩
    congr 1
  let e : S≃V := Equiv.ofBijective (fun w=>⟨Q w,⟨w,rfl⟩⟩)
    ⟨fun a b h=>hQ.injective (congrArg Subtype.val h),
      fun p=>by obtain ⟨a,ha⟩:=p.property;exact ⟨a,Subtype.ext ha⟩⟩
  have hec : Continuous e := hQ.continuous.subtype_mk _
  have heo : IsOpenMap e := ((hQ.isEmbedding.codRestrict V (fun p=>⟨p,rfl⟩)).isOpenEmbedding_of_surjective e.surjective).isOpenMap
  let H := e.toHomeomorphOfContinuousOpen hec heo
  have heq : V.restrict f=(S.restrict exp) ∘ H.symm := by
    funext p
    have h := congrArg Subtype.val (H.apply_symm_apply p)
    change Q (H.symm p)=p.val at h
    change f p.val=exp (H.symm p).val
    apply nhds_injective
    rw [←h]
    rfl
  refine ⟨V,hVo.mem_nhds hvV,?_⟩
  rw [heq]
  exact hES.comp H.symm.isOpenEmbedding

theorem abstractGeneralCollapsedExponentialLocalHomeomorph
    (hn : 1≤n) (hT : 0<T) (hc : ContinuousOn exp {v | G.N v≤T})
    (hInt : IsLocalHomeomorphOn exp {v | G.N v<T})
    (H : CollapseGauge n) (ε : ℝ) (hε : 0<ε)
    (reverseExp : Vec (Fin n)→X)
    (hRO : IsOpenEmbedding ({w : Vec (Fin n) | H.N w<ε}.restrict reverseExp))
    (terminal : AbstractGaugeUnit G→AbstractGaugeUnit H) (hterminal : Bijective terminal)
    (hReverse : ∀ (v : CollapseGaugeDisk G T) (hv : 0<G.N v.val),
      exp v.val=reverseExp (abstractGaugeComplement G H T terminal v hv)) :
    IsLocalHomeomorph (abstractGeneralCollapsedExponential G T exp hB) := by
  have hBc := abstractGaugeBoundaryLocalHomeomorph G T (fun v=>exp v.val) hB hn hT
    (hc.comp_continuous continuous_subtype_val (fun v=>v.property)) H ε hε reverseExp hRO terminal hterminal hReverse
  have hIc := abstractGaugeInteriorLocalHomeomorph G T exp hB hn hT hInt
  intro q
  have hq : abstractGaugeRadius G T q≤T := by
    obtain ⟨v,rfl⟩ := Quotient.exists_rep q
    exact v.property
  rcases hq.lt_or_eq with h|h
  · exact hIc q h
  · exact hBc q h

/-- The target need not be compact beforehand. Its simply connected
topology plus the actual local charts prove a homeomorphism from
the compact collapsed disk. Surjectivity is obtained by genuine
covering path lifting, not imposed as a premise. -/
theorem abstractSimplyConnectedCoverSphere [SimplyConnectedSpace X]
    (hn : 2≤n) (hT : 0<T)
    (hc : ContinuousOn exp {v | G.N v≤T})
    (hInt : IsLocalHomeomorphOn exp {v | G.N v<T})
    (H : CollapseGauge n) (ε : ℝ) (hε : 0<ε)
    (reverseExp : Vec (Fin n)→X)
    (hRO : IsOpenEmbedding ({w : Vec (Fin n) | H.N w<ε}.restrict reverseExp))
    (terminal : AbstractGaugeUnit G→AbstractGaugeUnit H) (hterminal : Bijective terminal)
    (hReverse : ∀ (v : CollapseGaugeDisk G T) (hv : 0<G.N v.val),
      exp v.val=reverseExp (abstractGaugeComplement G H T terminal v hv)) :
    Nonempty (RoundSphereType n ≃ₜ X) := by
  letI : CompactSpace (CollapseGaugeDisk G T) :=
    isCompact_iff_compactSpace.mp (abstractGaugeDiskCompact (by omega) G T)
  letI : CompactSpace (CollapseGaugeQuotient G T) := inferInstance
  let e := abstractGaugeCollapseHomeomorph (by omega : 1≤n) G hT
  letI : T2Space (CollapseGaugeQuotient G T) := T2Space.of_injective_continuous e.injective e.continuous
  letI : PathConnectedSpace (RoundSphereType n) := sphereCoordinatePathConnected n hn
  letI : PathConnectedSpace (CollapseGaugeQuotient G T) :=
    e.symm.surjective.pathConnectedSpace e.symm.continuous
  have hB : ∀ v w : CollapseGaugeDisk G T,G.N v.val=T→G.N w.val=T→exp v.val=exp w.val := by
    intro v w hv hw
    rw [hReverse v (hv.symm ▸ hT : 0<G.N v.val),hReverse w (hw.symm ▸ hT : 0<G.N w.val)]
    simp [abstractGaugeComplement,hv,hw]
  let f := abstractGeneralCollapsedExponential G T exp hB
  have hf := abstractGeneralCollapsedExponentialLocalHomeomorph G T exp hB (by omega) hT hc hInt H ε hε reverseExp hRO terminal hterminal hReverse
  have hp := compactLocalHomeomorphCovering hf
  have hi := coveringSimplyConnectedInjective hp
  let a : CollapseGaugeQuotient G T := Quotient.mk _ ⟨0,by rw [G.zeroN];exact hT.le⟩
  have hs : Surjective f := by
    intro y
    let p : Path (f a) y := PathConnectedSpace.somePath (f a) y
    obtain ⟨L⟩ := coveringPathLiftExists hp p a rfl
    exact ⟨L.endpoint,coverPathLiftEndpoint L⟩
  let F : CollapseGaugeQuotient G T≃ₜ X :=
    (Equiv.ofBijective f ⟨hi,hs⟩).toHomeomorphOfContinuousOpen hf.continuous hf.isOpenMap
  exact ⟨e.symm.trans F⟩

end GeneralTarget
end
end HomogeneousRanders
