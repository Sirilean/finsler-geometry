import HomogeneousRanders.ActualSphereActionSkewMinimalPlane
import HomogeneousRanders.ActualSphereActionFiniteNormalFactors

/-! A genuine compact matrix Lie algebra with one-dimensional
centralizers of every nonzero element either has a central
line or contains an actual orthonormal su(2) triple.
The chosen rotation frequency is minimal on the entire
orthogonal complement of its first direction. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory MeasureTheory.Measure

def actualBilinearRestrict {V:Type*} [AddCommGroup V] [Module ℝ V]
    (B:V→ₗ[ℝ]V→ₗ[ℝ]ℝ) (W:Submodule ℝ V):W→ₗ[ℝ]W→ₗ[ℝ]ℝ where
  toFun x:=(B x.val).comp W.subtype
  map_add' a b:=by ext z;simp
  map_smul' r a:=by ext z;simp

theorem actualMatrixGroupBracket_self {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (D:ActualFiniteMatrixEmbedding G)
    (x:actualMatrixGroupDirections D):actualMatrixGroupBracket D x x=0:=by
  apply Subtype.ext
  exact sub_self _

theorem actualMatrixGroupBracket_derivationActual {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (D:ActualFiniteMatrixEmbedding G)
    (x y z:actualMatrixGroupDirections D):
    actualMatrixGroupBracket D x (actualMatrixGroupBracket D y z)=
      actualMatrixGroupBracket D (actualMatrixGroupBracket D x y) z+
      actualMatrixGroupBracket D y (actualMatrixGroupBracket D x z):=by
  apply Subtype.ext
  change x.val*(y.val*z.val-z.val*y.val)-(y.val*z.val-z.val*y.val)*x.val=
    ((x.val*y.val-y.val*x.val)*z.val-z.val*(x.val*y.val-y.val*x.val))+
    (y.val*(x.val*z.val-z.val*x.val)-(x.val*z.val-z.val*x.val)*y.val)
  noncomm_ring

variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G]

def ActualMatrixRankOneCentralizers (D:ActualFiniteMatrixEmbedding G):Prop:=
  ∀ x:actualMatrixGroupDirections D,x≠0→∀ y:actualMatrixGroupDirections D,
    actualMatrixGroupBracket D x y=0→∃ r:ℝ,r • x=y

structure ActualCompactRankOneTriple (D:ActualFiniteMatrixEmbedding G)
    (μ:Measure G) [IsFiniteMeasure μ] (x:actualMatrixGroupDirections D) where
  «λ»:ℝ
  positive:0<«λ»
  y:actualMatrixGroupDirections D
  z:actualMatrixGroupDirections D
  unitY:actualMatrixGroupAveragedBilinear D μ y y=1
  unitZ:actualMatrixGroupAveragedBilinear D μ z z=1
  orthXY:actualMatrixGroupAveragedBilinear D μ x y=0
  orthXZ:actualMatrixGroupAveragedBilinear D μ x z=0
  orthYZ:actualMatrixGroupAveragedBilinear D μ y z=0
  bracketXY:actualMatrixGroupBracket D x y=«λ» • z
  bracketXZ:actualMatrixGroupBracket D x z=(-«λ») • y
  bracketYZ:actualMatrixGroupBracket D y z=«λ» • x
  gap:∀ (a:ℝ) (u v:actualMatrixGroupDirections D),
    actualMatrixGroupAveragedBilinear D μ x u=0→
    actualMatrixGroupAveragedBilinear D μ x v=0→
    (u,v)≠0→actualMatrixGroupBracket D x u=a • v→
    actualMatrixGroupBracket D x v=(-a) • u→«λ»≤|a|

theorem actualCompactRankOneTriple_exists (D:ActualFiniteMatrixEmbedding G)
    (μ:Measure G) [IsProbabilityMeasure μ] [IsOpenPosMeasure μ] [IsMulLeftInvariant μ]
    (hRank:ActualMatrixRankOneCentralizers D)
    (x:actualMatrixGroupDirections D)
    (hX:actualMatrixGroupAveragedBilinear D μ x x=1)
    (hNoncentral:∃ y,actualMatrixGroupBracket D x y≠0):
    Nonempty (ActualCompactRankOneTriple D μ x):=by
  let L:=actualMatrixGroupDirections D
  let B:=actualMatrixGroupAveragedBilinear D μ
  have hPos:∀ v:L,v≠0→0<B v v:=actualMatrixGroupAveragedForm_pos D μ
  have hSym:∀ u v:L,B u v=B v u:=actualMatrixGroupAveragedForm_symm D μ
  have hSk:∀ u v w:L,B (actualMatrixGroupBracket D u v) w+B v (actualMatrixGroupBracket D u w)=0:=
    actualMatrixGroupAveragedForm_infinitesimalInvariant D μ
  have hx0:x≠0:=by intro he;rw [he,map_zero] at hX;norm_num at hX
  let W:Submodule ℝ L:=LinearMap.ker (B x)
  have hPres:∀ v:L,actualMatrixGroupBracket D x v∈W:=by
    intro v
    have he:=hSk x x v
    rw [actualMatrixGroupBracket_self,map_zero,LinearMap.zero_apply,zero_add] at he
    exact he
  let A:W→ₗ[ℝ]W:=LinearMap.codRestrict W
    ((actualMatrixBracketMap D x).comp W.subtype) (fun v=>hPres v.val)
  let C:=actualBilinearRestrict B W
  have hA:Function.Injective A:=by
    apply LinearMap.ker_eq_bot.mp
    apply le_bot_iff.mp
    intro v hv
    have he:actualMatrixGroupBracket D x v.val=0:=congrArg Subtype.val hv
    obtain ⟨r,hr⟩:=hRank x hx0 v.val he
    have horth:B x v.val=0:=v.property
    rw [←hr,map_smul,smul_eq_mul,hX,mul_one] at horth
    have hz:v.val=0:=by rw [←hr,horth,zero_smul]
    exact (Submodule.mem_bot (R:=ℝ)).mpr (Subtype.ext hz)
  have hP:∀ v:W,v≠0→0<C v v:=fun v hv=>hPos v.val (fun hz=>hv (Subtype.ext hz))
  have hS:∀ u v:W,C u v=C v u:=fun u v=>hSym u.val v.val
  have hK:∀ u v:W,C (A u) v+C u (A v)=0:=fun u v=>hSk x u.val v.val
  obtain ⟨w,hw⟩:=hNoncentral
  have hW:∃ v:W,v≠0:=⟨⟨actualMatrixGroupBracket D x w,hPres w⟩,
    fun he=>hw (congrArg Subtype.val he)⟩
  obtain ⟨«λ»,«hλ»,u,v,hu,hv,huv,hWeight,hGap⟩:=actualSkewMinimalPlane C hP hS A hA hK hW
  let y:=u.val
  let z:=v.val
  have hXY:actualMatrixGroupBracket D x y=«λ» • z:=congrArg Subtype.val hWeight.1
  have hXZ:actualMatrixGroupBracket D x z=(-«λ») • y:=congrArg Subtype.val hWeight.2
  have hYZcomm:actualMatrixGroupBracket D x (actualMatrixGroupBracket D y z)=0:=by
    rw [actualMatrixGroupBracket_derivationActual,hXY,hXZ,
      actualMatrixGroupBracket_smul_left,actualMatrixGroupBracket_smul_right,
      actualMatrixGroupBracket_self,actualMatrixGroupBracket_self,smul_zero,smul_zero,add_zero]
  obtain ⟨r,hr⟩:=hRank x hx0 _ hYZcomm
  have hYX:actualMatrixGroupBracket D y x=(-«λ») • z:=by
    rw [actualMatrixGroupBracket_antisymm D y x,hXY,neg_smul]
  have hForm:=hSk y z x
  rw [←hr,hYX,map_smul,LinearMap.smul_apply,smul_eq_mul,map_smul,smul_eq_mul,hX,show B z z=1 from hv] at hForm
  have «hrλ»:r=«λ»:=by linarith
  have hYZ:actualMatrixGroupBracket D y z=«λ» • x:=by rw [←hr,«hrλ»]
  refine ⟨{«λ»:=«λ»,positive:=«hλ»,y:=y,z:=z,unitY:=hu,unitZ:=hv,
           orthXY:=u.property,orthXZ:=v.property,orthYZ:=huv,
           bracketXY:=hXY,bracketXZ:=hXZ,bracketYZ:=hYZ,gap:=?_}⟩
  intro a s t hs ht hst hxs hxt
  let p:W×W:=(⟨s,hs⟩,⟨t,ht⟩)
  have hp:p≠0:=by
    intro he
    apply hst
    exact Prod.ext (congrArg (fun q:W×W=>q.1.val) he)
      (congrArg (fun q:W×W=>q.2.val) he)
  exact hGap a p hp ⟨Subtype.ext hxs,Subtype.ext hxt⟩

end
end HomogeneousRanders
