import HomogeneousRanders.ActualTerminalVelocityBijection

/-! Ordinary interior points of the actual collapsed disk retain
their original tangent topology. For an open tangent subset
strictly inside the F-ball the quotient map is an open embedding:
all its points have singleton equivalence classes; the complement
of each saturated open subset is compact and its quotient image
is closed in the actual Hausdorff collapse space. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set Function

def actualInteriorQuotientMap {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (x : Vec (Fin (n+1))) (T : ℝ)
    (U : Set (collapseTangentSubmodule x)) (hU : ∀ v∈U,F.F x v.val<T)
    (v : U) : ActualFinslerCollapse F x T :=
  Quotient.mk (actualFinslerCollapseSetoid F x T)
    ⟨v.val.val,v.val.property,(hU v.val v.property).le⟩

theorem actualInteriorQuotientOpenEmbedding {n : ℕ} (hn : 2≤n)
    (F : SphereMetric (Fin (n+1))) (hAtlas : HasAtlas (ι:=Fin (n+1)) n)
    (x : Vec (Fin (n+1))) (hx : OnSphere x) (T : ℝ) (hT : 0<T)
    (U : Set (collapseTangentSubmodule x)) (hUo : IsOpen U)
    (hU : ∀ v∈U,F.F x v.val<T) :
    IsOpenEmbedding (actualInteriorQuotientMap F x T U hU) := by
  letI := actualFinslerCollapseT2 (by omega) F hAtlas x hx hT
  let y : BoundaryUnitIndicatrix F x := Classical.choice (boundaryIndicatrixNonempty (by omega : 1≤n) F hAtlas x hx)
  have hyN : y.val≠0 := by intro h;have he:=y.property.2;rw [h,F.zero x hx] at he;norm_num at he
  letI : CompactSpace (ActualFinslerRadiusBall F x T) :=
    isCompact_iff_compactSpace.mp (actualFinslerRadiusBallCompact F x y.val hx y.property.1 hyN hT)
  let q := fun v : ActualFinslerRadiusBall F x T=>Quotient.mk (actualFinslerCollapseSetoid F x T) v
  let j := fun v : ActualFinslerRadiusBall F x T=>(⟨v.val,v.property.1⟩ : collapseTangentSubmodule x)
  let i := fun v : U=>(⟨v.val.val,v.val.property,(hU v.val v.property).le⟩ : ActualFinslerRadiusBall F x T)
  let Q := actualInteriorQuotientMap F x T U hU
  have hq : Continuous q := continuous_quot_mk
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have hi : Continuous i := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hQi : Q=q ∘ i := rfl
  have hQ : Continuous Q := hq.comp hi
  have hInj : Function.Injective Q := by
    intro a b he
    have hh := Quotient.exact he
    change i a=i b ∨ (F.F x (i a).val=T ∧ F.F x (i b).val=T) at hh
    rcases hh with hh|hh
    · apply Subtype.ext
      apply Subtype.ext
      have hh1 := congrArg Subtype.val hh;exact hh1
    · exact False.elim ((ne_of_lt (hU a.val a.property)) hh.1)
  have hOpen : IsOpenMap Q := by
    intro O hO
    obtain ⟨W,hWo,hWE⟩ := isOpen_induced_iff.mp hO
    let B := j ⁻¹' (U∩W)
    have hBo : IsOpen B := (hUo.inter hWo).preimage hj
    have hQO : Q '' O=q '' B := by
      ext a
      constructor
      · rintro ⟨v,hv,rfl⟩
        refine ⟨i v,?_,rfl⟩
        change v.val∈U∩W
        exact ⟨v.property,by rw [←hWE] at hv;exact hv⟩
      · rintro ⟨v,hv,rfl⟩
        have hvi : j v∈U := hv.1
        let w : U := ⟨j v,hvi⟩
        have hw : w∈O := by rw [←hWE];exact hv.2
        exact ⟨w,hw,by congr 1⟩
    have hcompl : (q '' B)ᶜ=q '' Bᶜ := by
      ext a
      constructor
      · intro ha
        obtain ⟨v,rfl⟩ := Quotient.exists_rep a
        exact ⟨v,fun hv=>ha ⟨v,hv,rfl⟩,rfl⟩
      · rintro ⟨v,hv,rfl⟩
        intro h
        obtain ⟨w,hw,he⟩ := h
        have hh := Quotient.exact he
        change w=v ∨ (F.F x w.val=T ∧ F.F x v.val=T) at hh
        rcases hh with h|h
        · exact hv (h ▸ hw)
        · exact (ne_of_lt (hU (j w) hw.1)) h.1
    rw [hQO,←isClosed_compl_iff,hcompl]
    exact (hBo.isClosed_compl.isCompact.image hq).isClosed
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap hQ hInj hOpen

theorem actualRadialExpLocalBeforeFirst {n : ℕ} (hn : 2≤n)
    (F : SphereMetric (Fin (n+1))) (hflag : ScalarFlag n F)
    (P : ActualUnitFlowFamily F hflag.1) (x : Vec (Fin (n+1))) (hx : OnSphere x)
    (T : ℝ) (hT : 0<T)
    (hCommon : ∀ u : BoundaryUnitIndicatrix F x,
      FirstConjugateAt n F (fun r=>(P.flow (x,u.val) r).1) T) :
    IsLocalHomeomorphOn (actualRadialExp P x hx) {v | F.F x v.val<T} := by
  apply (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).mpr
  intro v hvT
  by_cases hv : v.val=0
  · obtain ⟨ε,hε,hE⟩ := actualBoundaryZeroExponentialOpen (by omega : 1<n)
      F hflag.1 x hx 1 (by norm_num) P.A P.smoothA P.compactA P.registerA P.flow
      P.initial P.solution P.unitInvariant
    let U : Set (collapseTangentSubmodule x) := {w | F.F x w.val<ε}
    have hU : IsOpen U := isOpen_lt (actualBoundaryTangentNormContinuous (by omega) F hflag.1 x hx) continuous_const
    have hvU : v∈U := by change F.F x v.val<ε;rw [hv,F.zero x hx];exact hε
    let S := U ∩ {w : collapseTangentSubmodule x | F.F x w.val<T}
    have hSo : IsOpen S := hU.inter (isOpen_lt (actualBoundaryTangentNormContinuous (by omega) F hflag.1 x hx) continuous_const)
    have hvS : v ∈ S := ⟨hvU,by change F.F x v.val<T;rw [hv,F.zero x hx];exact hT⟩
    have hSU : S ⊆ U := inter_subset_left
    refine ⟨S,hSo.mem_nhds hvS,?_⟩
    exact hE.comp ⟨IsEmbedding.inclusion hSU,by rw [Set.range_inclusion];exact isOpen_induced hSo⟩
  · have hp := F.positive x v.val hx v.property hv
    let u := boundaryNormalize F x v.val hx v.property hp
    have hNC : ¬ConjugateAt n F (fun t=>(P.flow (x,(F.F x v.val)⁻¹ • v.val) t).1) (F.F x v.val) :=
      (hCommon u).2.2 _ hp hvT
    obtain ⟨U,hvU,hUo,hE⟩ := actualRadialExpLocalNonconjugate P x hx v hv hNC
    exact ⟨U,hUo.mem_nhds hvU,hE⟩

theorem actualCollapsedInteriorLocalHomeomorph {n : ℕ} (hn : 2≤n)
    (F : SphereMetric (Fin (n+1))) (hflag : ScalarFlag n F)
    (P : ActualUnitFlowFamily F hflag.1) (x : Vec (Fin (n+1))) (hx : OnSphere x)
    (T : ℝ) (hT : 0<T)
    (hCommon : ∀ u : BoundaryUnitIndicatrix F x,
      FirstConjugateAt n F (fun r=>(P.flow (x,u.val) r).1) T)
    (hB : ∀ v w : ActualFinslerRadiusBall F x T,F.F x v.val=T → F.F x w.val=T →
      actualRadialExp P x hx ⟨v.val,v.property.1⟩=actualRadialExp P x hx ⟨w.val,w.property.1⟩) :
    IsLocalHomeomorphOn (actualFinslerCollapseDescend F x T
      (fun v=>actualRadialExp P x hx ⟨v.val,v.property.1⟩) hB)
      {q | collapsedBoundaryRadius F x T q<T} := by
  let f := actualFinslerCollapseDescend F x T (fun v=>actualRadialExp P x hx ⟨v.val,v.property.1⟩) hB
  have he := actualRadialExpLocalBeforeFirst hn F hflag P x hx T hT hCommon
  apply (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).mpr
  intro q hq
  obtain ⟨v,rfl⟩ := Quotient.exists_rep q
  let w : collapseTangentSubmodule x:=⟨v.val,v.property.1⟩
  have hv : F.F x w.val<T := hq
  obtain ⟨U,hU,hE⟩ := (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).mp he w hv
  obtain ⟨W,hWU,hWo,hWw⟩ := mem_nhds_iff.mp hU
  let S := W∩{v : collapseTangentSubmodule x | F.F x v.val<T}
  have hSo : IsOpen S := hWo.inter (isOpen_lt (actualBoundaryTangentNormContinuous (by omega) F hflag.1 x hx) continuous_const)
  have hSw : w∈S := ⟨hWw,hv⟩
  have hSU : S⊆U := fun _ hs=>hWU hs.1
  have hES : IsOpenEmbedding (S.restrict (actualRadialExp P x hx)) :=
    hE.comp ⟨IsEmbedding.inclusion hSU,by rw [Set.range_inclusion];exact isOpen_induced hSo⟩
  let Q := actualInteriorQuotientMap F x T S (fun _ hs=>hs.2)
  have hQ := actualInteriorQuotientOpenEmbedding (by omega : 2≤n) F hflag.1 x hx T hT S hSo (fun _ hs=>hs.2)
  let V := Set.range Q
  have hVo : IsOpen V := hQ.isOpen_range
  have hVq : Quotient.mk (actualFinslerCollapseSetoid F x T) v∈V := by
    refine ⟨⟨w,hSw⟩,?_⟩
    congr 1
  let e : S≃V := Equiv.ofBijective (fun p=>⟨Q p,⟨p,rfl⟩⟩)
    ⟨fun a b h=>hQ.injective (congrArg Subtype.val h),fun p=>by obtain ⟨a,ha⟩:=p.property;exact ⟨a,Subtype.ext ha⟩⟩
  have hec : Continuous e := hQ.continuous.subtype_mk _
  have heo : IsOpenMap e := ((hQ.isEmbedding.codRestrict V (fun p=>⟨p,rfl⟩)).isOpenEmbedding_of_surjective e.surjective).isOpenMap
  let H := e.toHomeomorphOfContinuousOpen hec heo
  have hcomp : V.restrict f=(S.restrict (actualRadialExp P x hx)) ∘ H.symm := by
    funext p
    have h := congrArg Subtype.val (H.apply_symm_apply p)
    change Q (H.symm p)=p.val at h
    change f p.val=actualRadialExp P x hx (H.symm p).val
    rw [←h]
    rfl
  refine ⟨V,hVo.mem_nhds hVq,?_⟩
  rw [hcomp]
  exact hES.comp H.symm.isOpenEmbedding

end
end HomogeneousRanders
