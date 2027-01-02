import HomogeneousRanders.ActualSphereActionCompactRankOneSpan

/-! A nonzero genuine compact matrix Lie algebra whose every
nonzero element has only a one-dimensional centralizer is
either the real line or is isomorphic to imaginary
quaternions with its actual cross-product bracket, up to a
positive scalar. This proves the rank-one compact Lie algebra
step via the real ladder argument, not a classification axiom. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory MeasureTheory.Measure
variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G]

def actualRankOneTripleCoordinates (D:ActualFiniteMatrixEmbedding G)
    (μ:Measure G) [IsFiniteMeasure μ] (x:actualMatrixGroupDirections D)
    (T:ActualCompactRankOneTriple D μ x):Vec (Fin 3)→ₗ[ℝ]actualMatrixGroupDirections D where
  toFun u:=u 0 • x+u 1 • T.y+u 2 • T.z
  map_add' u v:=by simp [Pi.add_apply,add_smul];abel
  map_smul' r u:=by simp [Pi.smul_apply,smul_eq_mul,smul_add,smul_smul]

theorem actualRankOneTripleCoordinates_bijective (D:ActualFiniteMatrixEmbedding G)
    (μ:Measure G) [IsProbabilityMeasure μ] [IsOpenPosMeasure μ] [IsMulLeftInvariant μ]
    (hRank:ActualMatrixRankOneCentralizers D) (x:actualMatrixGroupDirections D)
    (hX:actualMatrixGroupAveragedBilinear D μ x x=1) (T:ActualCompactRankOneTriple D μ x):
    Function.Bijective (actualRankOneTripleCoordinates D μ x T):=by
  let B:=actualMatrixGroupAveragedBilinear D μ
  let y:=T.y
  let z:=T.z
  have hXY:B x y=0:=T.orthXY
  have hXZ:B x z=0:=T.orthXZ
  have hYZ:B y z=0:=T.orthYZ
  have hYX:B y x=0:=(actualMatrixGroupAveragedForm_symm D μ y x).trans hXY
  have hZX:B z x=0:=(actualMatrixGroupAveragedForm_symm D μ z x).trans hXZ
  have hZY:B z y=0:=(actualMatrixGroupAveragedForm_symm D μ z y).trans hYZ
  have hY:B y y=1:=T.unitY
  have hZ:B z z=1:=T.unitZ
  constructor
  · intro a b h
    have he:a 0 • x+a 1 • y+a 2 • z=b 0 • x+b 1 • y+b 2 • z:=h
    have h0:=congrArg (B x) he
    have h1:=congrArg (B y) he
    have h2:=congrArg (B z) he
    simp [map_add,map_smul,smul_eq_mul,show B x x=1 from hX,hXY,hXZ] at h0
    simp [map_add,map_smul,smul_eq_mul,hYX,hY,hYZ] at h1
    simp [map_add,map_smul,smul_eq_mul,hZX,hZY,hZ] at h2
    funext i
    fin_cases i <;> assumption
  · intro w
    obtain ⟨a,b,c,hw⟩:=actualCompactRankOneTriple_span D μ hRank x hX T w
    refine ⟨![a,b,c],?_⟩
    exact hw.symm

theorem actualRankOneTripleCoordinates_cross (D:ActualFiniteMatrixEmbedding G)
    (μ:Measure G) [IsFiniteMeasure μ] (x:actualMatrixGroupDirections D)
    (T:ActualCompactRankOneTriple D μ x) (a b:Vec (Fin 3)):
    actualMatrixGroupBracket D (actualRankOneTripleCoordinates D μ x T a)
      (actualRankOneTripleCoordinates D μ x T b)=
        actualRankOneTripleCoordinates D μ x T (T.«λ» • su2BodyCross a b):=by
  let y:=T.y
  let z:=T.z
  let «λ»:=T.«λ»
  have hXY:actualMatrixGroupBracket D x y=«λ» • z:=T.bracketXY
  have hXZ:actualMatrixGroupBracket D x z=(-«λ») • y:=T.bracketXZ
  have hYZ:actualMatrixGroupBracket D y z=«λ» • x:=T.bracketYZ
  have hYX:actualMatrixGroupBracket D y x=(-«λ») • z:=by
    rw [actualMatrixGroupBracket_antisymm D y x,hXY,neg_smul]
  have hZX:actualMatrixGroupBracket D z x=«λ» • y:=by
    rw [actualMatrixGroupBracket_antisymm D z x,hXZ,neg_smul,neg_neg]
  have hZY:actualMatrixGroupBracket D z y=(-«λ») • x:=by
    rw [actualMatrixGroupBracket_antisymm D z y,hYZ,neg_smul]
  change actualMatrixGroupBracket D (a 0 • x+a 1 • y+a 2 • z)
    (b 0 • x+b 1 • y+b 2 • z)=
    («λ» • su2BodyCross a b) 0 • x+(«λ» • su2BodyCross a b) 1 • y+(«λ» • su2BodyCross a b) 2 • z
  simp only [actualMatrixGroupBracket_add_left,actualMatrixGroupBracket_add_right,
    actualMatrixGroupBracket_smul_left,actualMatrixGroupBracket_smul_right,
    actualMatrixGroupBracket_self,hXY,hXZ,hYZ,hYX,hZX,hZY,smul_zero,smul_smul,
    su2BodyCross,imagCoordinates,imag3,Q4.cross,Pi.smul_apply,smul_eq_mul]
  norm_num
  module

theorem actualCompactRankOneLie_classify (D:ActualFiniteMatrixEmbedding G)
    (μ:Measure G) [IsProbabilityMeasure μ] [IsOpenPosMeasure μ] [IsMulLeftInvariant μ]
    (hRank:ActualMatrixRankOneCentralizers D)
    (hNonzero:∃ x:actualMatrixGroupDirections D,x≠0):
    Module.finrank ℝ (actualMatrixGroupDirections D)=1 ∨
      ∃ «λ»:ℝ,0<«λ»∧∃ e:Vec (Fin 3)≃ₗ[ℝ]actualMatrixGroupDirections D,
        ∀ u v,actualMatrixGroupBracket D (e u) (e v)=e («λ» • su2BodyCross u v):=by
  let L:=actualMatrixGroupDirections D
  let B:=actualMatrixGroupAveragedBilinear D μ
  obtain ⟨v,hv⟩:=hNonzero
  have hPos:0<B v v:=actualMatrixGroupAveragedForm_pos D μ v hv
  let r:=Real.sqrt (B v v)
  have hr:0<r:=Real.sqrt_pos.mpr hPos
  let x:=r⁻¹ • v
  have hx:x≠0:=smul_ne_zero (inv_ne_zero hr.ne') hv
  have hX:B x x=1:=by
    unfold x
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
    field_simp [hr.ne']
    nlinarith [Real.sq_sqrt hPos.le]
  by_cases hCenter:∀ y:L,actualMatrixGroupBracket D x y=0
  · left
    let f:ℝ→ₗ[ℝ]L:=
      {toFun:=fun r=>r • x
       map_add':=fun r s=>add_smul r s x
       map_smul':=fun r s=>by simp [smul_eq_mul,mul_smul]}
    have hi:Function.Injective f:=by
      intro a b h
      have he:(a-b) • x=0:=by rw [sub_smul];exact sub_eq_zero.mpr h
      exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_right hx)
    have hs:Function.Surjective f:=fun y=>hRank x hx y (hCenter y)
    let e:=LinearEquiv.ofBijective f ⟨hi,hs⟩
    simpa using e.finrank_eq.symm
  · right
    push_neg at hCenter
    obtain ⟨T⟩:=actualCompactRankOneTriple_exists D μ hRank x hX hCenter
    let e:=LinearEquiv.ofBijective (actualRankOneTripleCoordinates D μ x T)
      (actualRankOneTripleCoordinates_bijective D μ hRank x hX T)
    exact ⟨T.«λ»,T.positive,e,actualRankOneTripleCoordinates_cross D μ x T⟩

end
end HomogeneousRanders
