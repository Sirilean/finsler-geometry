import HomogeneousRanders.ActualSphereActionUnitQuaternionEmbedding
import HomogeneousRanders.ActualSphereActionAdjointRepresentation

/-! Differentiate the actual matrix group of a closed unit-quaternion
subgroup. Every Lie direction is left multiplication by its value at
the quaternion identity, and that value is imaginary. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology

abbrev actualQuaternionIdentityVec:Vec (Fin 4):=actualQuaternionVec Q4.one

def actualUnitQuaternionRestrictedEmbedding (S:Subgroup ActualUnitQuaternion):
    ActualFiniteMatrixEmbedding S:=actualFiniteMatrixEmbedding_restrict actualUnitQuaternionEmbedding S


variable (S:Subgroup ActualUnitQuaternion) [CompactSpace S]

theorem actualUnitQuaternionDirection_left (v:actualMatrixGroupDirections
    (actualUnitQuaternionRestrictedEmbedding S)):
    v.val=actualQuaternionLeft ((id (α := ActualQuatEnd) v.val) actualQuaternionIdentityVec):=by
  let D:=actualUnitQuaternionRestrictedEmbedding S
  let M : ℝ → ActualQuatEnd :=fun t:ℝ=>NormedSpace.exp ℝ (t • v.val)
  let q:=fun t:ℝ=>M t actualQuaternionIdentityVec
  have hM:HasDerivAt M (id (α := ActualQuatEnd) v.val) 0:=actualMatrixExpCurve_derivative (id (α := ActualQuatEnd) v.val)
  have hq:HasDerivAt q ((id (α := ActualQuatEnd) v.val) actualQuaternionIdentityVec) 0:=by
    simpa [q] using hM.clm_apply (hasDerivAt_const 0 actualQuaternionIdentityVec)
  have he:∀ t,M t=actualQuaternionLeft (q t):=by
    intro t
    let g:=actualMatrixGroupExp D (t • v)
    have hG:actualQuaternionLeft (actualUnitQuaternionVec g.val)=M t:=actualMatrixGroupExp_value D (t • v)
    have hQ:actualUnitQuaternionVec g.val=q t:=by
      have hh:=congrArg (fun L:ActualQuatEnd=>L actualQuaternionIdentityVec) hG
      simpa only [actualQuaternionLeft_eval_one] using hh
    rw [←hQ]
    exact hG.symm
  have hL:HasDerivAt (fun t=>actualQuaternionLeft (q t))
      (actualQuaternionLeft ((id (α := ActualQuatEnd) v.val) actualQuaternionIdentityVec)) 0:=
    actualQuaternionLeftCoordinate.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hq
  rw [show (fun t=>actualQuaternionLeft (q t))=M from funext (fun t=>(he t).symm)] at hL
  exact hM.unique hL

theorem actualUnitQuaternionDirection_imag (v:actualMatrixGroupDirections
    (actualUnitQuaternionRestrictedEmbedding S)):
    ((id (α := ActualQuatEnd) v.val) actualQuaternionIdentityVec) 0=0:=by
  let D:=actualUnitQuaternionRestrictedEmbedding S
  let M : ℝ → ActualQuatEnd :=fun t:ℝ=>NormedSpace.exp ℝ (t • v.val)
  let q:=fun t:ℝ=>M t actualQuaternionIdentityVec
  have hM:HasDerivAt M (id (α := ActualQuatEnd) v.val) 0:=actualMatrixExpCurve_derivative (id (α := ActualQuatEnd) v.val)
  have hq:HasDerivAt q ((id (α := ActualQuatEnd) v.val) actualQuaternionIdentityVec) 0:=by
    simpa [q] using hM.clm_apply (hasDerivAt_const 0 actualQuaternionIdentityVec)
  have hq0:q 0=actualQuaternionIdentityVec:=by
    simp [q,M,NormedSpace.exp_zero]
  have hUnit:∀ t,dot (q t) (q t)=1:=by
    intro t
    let g:=actualMatrixGroupExp D (t • v)
    have hG:actualQuaternionLeft (actualUnitQuaternionVec g.val)=M t:=actualMatrixGroupExp_value D (t • v)
    have hQ:actualUnitQuaternionVec g.val=q t:=by
      have hh:=congrArg (fun L:ActualQuatEnd=>L actualQuaternionIdentityVec) hG
      simpa only [actualQuaternionLeft_eval_one] using hh
    rw [←hQ]
    exact (actualQuaternionVec_norm g.val.value).trans g.val.unit
  have hd:=dotCurveDerivativeActual q q 0 _ _ hq hq
  rw [show (fun t=>dot (q t) (q t))=fun _=>(1:ℝ) from funext hUnit] at hd
  have he:=hd.unique (hasDerivAt_const (0:ℝ) (1:ℝ))
  rw [hq0,dotComm ((id (α := ActualQuatEnd) v.val) actualQuaternionIdentityVec) actualQuaternionIdentityVec] at he
  simp [actualQuaternionIdentityVec,actualQuaternionVec,Q4.one,dot,Fin.sum_univ_succ] at he
  exact he

def actualUnitQuaternionDirectionIm (S:Subgroup ActualUnitQuaternion) [CompactSpace S]:
    actualMatrixGroupDirections (actualUnitQuaternionRestrictedEmbedding S)→ₗ[ℝ]Vec (Fin 3) where
  toFun v:=stereoTail ((id (α := ActualQuatEnd) v.val) actualQuaternionIdentityVec)
  map_add' a b:=by funext i;rfl
  map_smul' r a:=by funext i;rfl

theorem actualUnitQuaternionDirectionIm_injective:
    Function.Injective (actualUnitQuaternionDirectionIm S):=by
  intro u v h
  apply Subtype.ext
  rw [actualUnitQuaternionDirection_left S u,actualUnitQuaternionDirection_left S v]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · rw [actualUnitQuaternionDirection_imag S u,actualUnitQuaternionDirection_imag S v]
  · exact congrFun h j

end
end HomogeneousRanders
