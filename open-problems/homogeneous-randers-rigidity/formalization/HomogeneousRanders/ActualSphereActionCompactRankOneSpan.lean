import HomogeneousRanders.ActualSphereActionCompactRankOneTriple

/-! The orthogonal complement of the minimum-frequency compact
su(2) triple is invariant under its three real adjoint maps.
The real ladder-gap theorem forces this complement to vanish:
its nonzero rotation plane would have either a zero or a
smaller weight. Thus the actual Lie algebra is spanned by the
three orthonormal directions. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory MeasureTheory.Measure
variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G]

theorem actualCompactRankOneTriple_span (D:ActualFiniteMatrixEmbedding G)
    (μ:Measure G) [IsProbabilityMeasure μ] [IsOpenPosMeasure μ] [IsMulLeftInvariant μ]
    (hRank:ActualMatrixRankOneCentralizers D)
    (x:actualMatrixGroupDirections D) (hX:actualMatrixGroupAveragedBilinear D μ x x=1)
    (T:ActualCompactRankOneTriple D μ x):
    ∀ w:actualMatrixGroupDirections D,∃ a b c:ℝ,w=a • x+b • T.y+c • T.z:=by
  let L:=actualMatrixGroupDirections D
  let B:=actualMatrixGroupAveragedBilinear D μ
  let y:=T.y
  let z:=T.z
  let «λ»:=T.«λ»
  have hPos:∀ w:L,w≠0→0<B w w:=actualMatrixGroupAveragedForm_pos D μ
  have hSym:∀ u v:L,B u v=B v u:=actualMatrixGroupAveragedForm_symm D μ
  have hSk:∀ u v w:L,B (actualMatrixGroupBracket D u v) w+B v (actualMatrixGroupBracket D u w)=0:=
    actualMatrixGroupAveragedForm_infinitesimalInvariant D μ
  have hx0:x≠0:=by intro he;rw [he,map_zero] at hX;norm_num at hX
  have hXY:actualMatrixGroupBracket D x y=«λ» • z:=T.bracketXY
  have hXZ:actualMatrixGroupBracket D x z=(-«λ») • y:=T.bracketXZ
  have hYZ:actualMatrixGroupBracket D y z=«λ» • x:=T.bracketYZ
  have hYX:actualMatrixGroupBracket D y x=(-«λ») • z:=by
    rw [actualMatrixGroupBracket_antisymm D y x,hXY,neg_smul]
  have hZX:actualMatrixGroupBracket D z x=«λ» • y:=by
    rw [actualMatrixGroupBracket_antisymm D z x,hXZ,neg_smul,neg_neg]
  have hZY:actualMatrixGroupBracket D z y=(-«λ») • x:=by
    rw [actualMatrixGroupBracket_antisymm D z y,hYZ,neg_smul]
  let W:Submodule ℝ L:=LinearMap.ker (B x)⊓LinearMap.ker (B y)⊓LinearMap.ker (B z)
  have hPresX:∀ w∈W,actualMatrixGroupBracket D x w∈W:=by
    intro w hw
    rcases hw with ⟨⟨hx,hy⟩,hz⟩
    have e1:=hSk x x w
    have e2:=hSk x y w
    have e3:=hSk x z w
    rw [actualMatrixGroupBracket_self,map_zero,LinearMap.zero_apply,zero_add] at e1
    rw [hXY,map_smul,LinearMap.smul_apply,smul_eq_mul,show B z w=0 from hz,mul_zero,zero_add] at e2
    rw [hXZ,map_smul,LinearMap.smul_apply,smul_eq_mul,show B y w=0 from hy,mul_zero,zero_add] at e3
    exact ⟨⟨e1,e2⟩,e3⟩
  have hPresY:∀ w∈W,actualMatrixGroupBracket D y w∈W:=by
    intro w hw
    rcases hw with ⟨⟨hx,hy⟩,hz⟩
    have e1:=hSk y x w
    have e2:=hSk y y w
    have e3:=hSk y z w
    rw [hYX,map_smul,LinearMap.smul_apply,smul_eq_mul,show B z w=0 from hz,mul_zero,zero_add] at e1
    rw [actualMatrixGroupBracket_self,map_zero,LinearMap.zero_apply,zero_add] at e2
    rw [hYZ,map_smul,LinearMap.smul_apply,smul_eq_mul,show B x w=0 from hx,mul_zero,zero_add] at e3
    exact ⟨⟨e1,e2⟩,e3⟩
  have hPresZ:∀ w∈W,actualMatrixGroupBracket D z w∈W:=by
    intro w hw
    rcases hw with ⟨⟨hx,hy⟩,hz⟩
    have e1:=hSk z x w
    have e2:=hSk z y w
    have e3:=hSk z z w
    rw [hZX,map_smul,LinearMap.smul_apply,smul_eq_mul,show B y w=0 from hy,mul_zero,zero_add] at e1
    rw [hZY,map_smul,LinearMap.smul_apply,smul_eq_mul,show B x w=0 from hx,mul_zero,zero_add] at e2
    rw [actualMatrixGroupBracket_self,map_zero,LinearMap.zero_apply,zero_add] at e3
    exact ⟨⟨e1,e2⟩,e3⟩
  let A:W→ₗ[ℝ]W:=LinearMap.codRestrict W ((actualMatrixBracketMap D x).comp W.subtype)
    (fun v=>hPresX v.val v.property)
  let P:W→ₗ[ℝ]W:=LinearMap.codRestrict W ((actualMatrixBracketMap D y).comp W.subtype)
    (fun v=>hPresY v.val v.property)
  let Q:W→ₗ[ℝ]W:=LinearMap.codRestrict W ((actualMatrixBracketMap D z).comp W.subtype)
    (fun v=>hPresZ v.val v.property)
  have hTriple:ActualRealSU2Triple A P Q «λ»:=by
    constructor
    · intro w
      apply Subtype.ext
      change actualMatrixGroupBracket D x (actualMatrixGroupBracket D y w.val)=
        actualMatrixGroupBracket D y (actualMatrixGroupBracket D x w.val)+«λ» • actualMatrixGroupBracket D z w.val
      rw [actualMatrixGroupBracket_derivationActual,hXY,actualMatrixGroupBracket_smul_left,add_comm]
    · intro w
      apply Subtype.ext
      change actualMatrixGroupBracket D x (actualMatrixGroupBracket D z w.val)=
        actualMatrixGroupBracket D z (actualMatrixGroupBracket D x w.val)-«λ» • actualMatrixGroupBracket D y w.val
      rw [actualMatrixGroupBracket_derivationActual,hXZ,actualMatrixGroupBracket_smul_left,neg_smul,sub_eq_add_neg,add_comm]
    · intro w
      apply Subtype.ext
      change actualMatrixGroupBracket D y (actualMatrixGroupBracket D z w.val)=
        actualMatrixGroupBracket D z (actualMatrixGroupBracket D y w.val)+«λ» • actualMatrixGroupBracket D x w.val
      rw [actualMatrixGroupBracket_derivationActual,hYZ,actualMatrixGroupBracket_smul_left,add_comm]
  have hA:Function.Injective A:=by
    apply LinearMap.ker_eq_bot.mp
    apply le_bot_iff.mp
    intro w hw
    have he:actualMatrixGroupBracket D x w.val=0:=congrArg Subtype.val hw
    obtain ⟨r,hr⟩:=hRank x hx0 w.val he
    have horth:B x w.val=0:=w.property.1.1
    rw [←hr,map_smul,smul_eq_mul,hX,mul_one] at horth
    have hw0:w.val=0:=by rw [←hr,horth,zero_smul]
    exact (Submodule.mem_bot (R:=ℝ)).mpr (Subtype.ext hw0)
  let C:=actualBilinearRestrict B W
  have hCpos:∀ w:W,w≠0→0<C w w:=fun w hw=>hPos w.val (fun h=>hw (Subtype.ext h))
  have hCsym:∀ u v:W,C u v=C v u:=fun u v=>hSym u.val v.val
  have hCsk:∀ u v:W,C (A u) v+C u (A v)=0:=fun u v=>hSk x u.val v.val
  have hGap:∀ (a:ℝ) (p:W×W),p≠0→actualRealWeight A a p→«λ»≤|a|:=by
    intro a p hp hWeight
    have hPair:(p.1.val,p.2.val)≠(0:L×L):=by
      intro h
      apply hp
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    exact T.gap a p.1.val p.2.val p.1.property.1.1 p.2.property.1.1 hPair
      (congrArg Subtype.val hWeight.1) (congrArg Subtype.val hWeight.2)
  have hW:W=⊥:=by
    by_contra h
    obtain ⟨w,hw,hw0⟩:=(Submodule.ne_bot_iff W).mp h
    obtain ⟨ρ,hρ,u,v,hu,hv,huv,hWeight,hOther⟩:=actualSkewMinimalPlane C hCpos hCsym A hA hCsk
      ⟨⟨w,hw⟩,fun he=>hw0 (congrArg Subtype.val he)⟩
    have he:=actualRealSU2Triple_weightGap_empty hTriple T.positive hGap ρ (u,v) hWeight
    have hu0:u=0:=congrArg Prod.fst he
    rw [hu0,map_zero] at hu
    norm_num at hu
  intro w
  let r:=w-(B x w) • x-(B y w) • y-(B z w) • z
  have hXY0:B x y=0:=T.orthXY
  have hXZ0:B x z=0:=T.orthXZ
  have hYZ0:B y z=0:=T.orthYZ
  have hYX0:B y x=0:=(hSym y x).trans hXY0
  have hZX0:B z x=0:=(hSym z x).trans hXZ0
  have hZY0:B z y=0:=(hSym z y).trans hYZ0
  have hY:B y y=1:=T.unitY
  have hZ:B z z=1:=T.unitZ
  have hr:r∈W:=by
    refine ⟨⟨?_,?_⟩,?_⟩
    · change B x r=0
      simp [r,map_sub,map_smul,smul_eq_mul,show B x x=1 from hX,hXY0,hXZ0]
    · change B y r=0
      simp [r,map_sub,map_smul,smul_eq_mul,hYX0,hY,hYZ0]
    · change B z r=0
      simp [r,map_sub,map_smul,smul_eq_mul,hZX0,hZY0,hZ]
  rw [hW] at hr
  have hr0:r=0:=(Submodule.mem_bot (R:=ℝ)).mp hr
  refine ⟨B x w,B y w,B z w,?_⟩
  have he:w-((B x w) • x+(B y w) • y+(B z w) • z)=r:=by unfold r;abel
  exact sub_eq_zero.mp (he.trans hr0)

end
end HomogeneousRanders
