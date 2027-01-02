import HomogeneousRanders.ActualSphereActionJointSmoothFlow

/-! Compact pointwise closure of the actual coordinate one-jet
fields. Each limit preserves the genuine tangent F-gauge because
the scaled unit tangent locus is compact. The genuine exponential
equivariance passes to the limit by continuous evaluation and the
actual ODE flow, not by an assumed smoothness of the limit. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped BigOperators ContDiff

abbrev SphereJetCoordinate (n:ℕ):=Vec (Fin (n+1))×(Fin (n+1)→Vec (Fin (n+1)))
abbrev SphereJetField (n:ℕ):=RoundSphereType n→SphereJetCoordinate n

def actualIsometryJetField {n:ℕ} {F:SphereMetric (Fin (n+1))}
    (A:ActualFinslerIsometryGroup F):SphereJetField n:=
  fun x=>actualJetCoordinateMap x A

def actualIsometryJetClosure {n:ℕ} (F:SphereMetric (Fin (n+1))):Set (SphereJetField n):=
  closure (Set.range (actualIsometryJetField (F:=F)))

def sphereJetValue {n:ℕ} (J:SphereJetField n) (x:RoundSphereType n):Vec (Fin (n+1)):=
  (J x).1

def sphereJetLinear {n:ℕ} (J:SphereJetField n) (x:RoundSphereType n) :
    Vec (Fin (n+1))→L[ℝ]Vec (Fin (n+1)):=
  ( {toFun:=fun v=>∑ i,v i • (J x).2 i
     map_add':=by intro a b;simp [Pi.add_apply,add_smul,Finset.sum_add_distrib]
     map_smul':=by intro r v;simp [Pi.smul_apply,smul_smul,Finset.smul_sum] }:
       Vec (Fin (n+1))→ₗ[ℝ]Vec (Fin (n+1))).toContinuousLinearMap

theorem sphereJetLinear_apply {n:ℕ} (J:SphereJetField n) (x:RoundSphereType n) (v:Vec (Fin (n+1))):
    sphereJetLinear J x v=∑ i,v i • (J x).2 i:=rfl

theorem actualIsometryJetField_value {n:ℕ} {F:SphereMetric (Fin (n+1))}
    (A:ActualFinslerIsometryGroup F) (x:RoundSphereType n):
    sphereJetValue (actualIsometryJetField A) x=(A.val x).val:=rfl

theorem actualIsometryJetField_linear {n:ℕ} {F:SphereMetric (Fin (n+1))}
    (A:ActualFinslerIsometryGroup F) (x:RoundSphereType n) (v:Vec (Fin (n+1))):
    sphereJetLinear (actualIsometryJetField A) x v=(actualIsometryGlobalJet x A).2 v:=by
  rw [sphereJetLinear_apply]
  let L:=(actualIsometryGlobalJet x A).2
  have hv:v=∑ i,v i • localBasis i:=by
    funext j;simp [localBasis,Finset.sum_apply,Pi.smul_apply]
  calc
    _=∑ i,v i • L (localBasis i):=rfl
    _=L (∑ i,v i • localBasis i):=by simp [map_sum,map_smul]
    _=L v:=by rw [←hv]

theorem sphereJetValue_continuous {n:ℕ} (x:RoundSphereType n):
    Continuous (fun J:SphereJetField n=>sphereJetValue J x):=
  continuous_fst.comp (continuous_apply x)

theorem sphereJetLinear_eval_continuous {n:ℕ} (x:RoundSphereType n) (v:Vec (Fin (n+1))):
    Continuous (fun J:SphereJetField n=>sphereJetLinear J x v):=by
  simp only [sphereJetLinear_apply]
  exact continuous_finset_sum _ fun i hi=>continuous_const.smul
    ((continuous_apply i).comp (continuous_snd.comp (continuous_apply x)))

theorem actualIsometryJetClosureCompact {n:ℕ} (hn:1<n) (F:SphereMetric (Fin (n+1))):
    IsCompact (actualIsometryJetClosure F):=by
  choose M hM hB using fun x:RoundSphereType n=>actualJetCoordinateMap_boundedBox hn F x
  let K : RoundSphereType n → Set (Vec (Fin (n+1)) × (Fin (n+1) → Vec (Fin (n+1)))) :=fun x:RoundSphereType n=>
    (Set.pi univ (fun _=>Icc (-1:ℝ) 1)) ×ˢ
      (Set.pi univ (fun _=>Set.pi univ (fun _=>Icc (-(M x):ℝ) (M x))))
  have hK:∀ x,IsCompact (K x):=fun x=>(isCompact_univ_pi fun _=>isCompact_Icc).prod
    (isCompact_univ_pi fun _=>isCompact_univ_pi fun _=>isCompact_Icc)
  have hP:IsCompact (Set.pi univ K):=isCompact_univ_pi hK
  have hsub:Set.range (actualIsometryJetField (F:=F))⊆Set.pi univ K:=by
    rintro J ⟨A,rfl⟩ x hx
    exact hB x A
  exact hP.of_isClosed_subset isClosed_closure (closure_minimal hsub hP.isClosed)

theorem actualIsometryJetClosure_onSphere {n:ℕ} {F:SphereMetric (Fin (n+1))}
    (J:SphereJetField n) (hJ:J∈actualIsometryJetClosure F) (x:RoundSphereType n):
    OnSphere (sphereJetValue J x):=by
  let S:Set (SphereJetField n):={K|OnSphere (sphereJetValue K x)}
  have hSc:IsClosed S:=isClosed_eq (selfDotContinuous.comp (sphereJetValue_continuous x)) continuous_const
  have hsub:Set.range (actualIsometryJetField (F:=F))⊆S:=by
    rintro K ⟨A,rfl⟩
    exact (A.val x).property
  exact closure_minimal hsub hSc hJ

theorem actualIsometryJetClosure_preservesUnit {n:ℕ} {F:SphereMetric (Fin (n+1))}
    (J:SphereJetField n) (hJ:J∈actualIsometryJetClosure F)
    (x:RoundSphereType n) (v:Vec (Fin (n+1))) (hv:Tangent x.val v) (hu:F.F x.val v=1):
    (sphereJetValue J x,sphereJetLinear J x v)∈finslerUnitTangentLocus F:=by
  let f:=fun K:SphereJetField n=>(sphereJetValue K x,sphereJetLinear K x v)
  let S:=f ⁻¹' finslerUnitTangentLocus F
  have hf:Continuous f:=(sphereJetValue_continuous x).prodMk (sphereJetLinear_eval_continuous x v)
  have hSc:IsClosed S:=(actualFinslerUnitTangentCompact F).isClosed.preimage hf
  have hsub:Set.range (actualIsometryJetField (F:=F))⊆S:=by
    rintro K ⟨A,rfl⟩
    let D:=actualIsometryRepresentative A
    obtain ⟨hD,hDA⟩:=actualIsometryRepresentative_spec A
    change ((A.val x).val,sphereJetLinear (actualIsometryJetField A) x v)∈finslerUnitTangentLocus F
    rw [actualIsometryJetField_linear,←hDA]
    change (D.f x.val,fderiv ℝ D.f x.val (tangentProjection x.val v))∈finslerUnitTangentLocus F
    rw [projectionTangentIdentity x.val v x.property hv]
    exact ⟨D.intoSphere x.val x.property,actualSphereDiffeomorphismDerivativeTangent D x.val v x.property hv,
      (hD _ _ x.property hv).trans hu⟩
  exact closure_minimal hsub hSc hJ

theorem actualIsometryJetClosure_preservesGauge {n:ℕ} {F:SphereMetric (Fin (n+1))}
    (J:SphereJetField n) (hJ:J∈actualIsometryJetClosure F)
    (x:RoundSphereType n) (v:Vec (Fin (n+1))) (hv:Tangent x.val v):
    Tangent (sphereJetValue J x) (sphereJetLinear J x v) ∧
      F.F (sphereJetValue J x) (sphereJetLinear J x v)=F.F x.val v:=by
  have hxJ:=actualIsometryJetClosure_onSphere J hJ x
  by_cases h0:v=0
  · subst v
    rw [map_zero,F.zero _ hxJ,F.zero _ x.property]
    simp [Tangent,dot]
  let r:=F.F x.val v
  have hr:0<r:=F.positive x.val v x.property hv h0
  let u:=r⁻¹ • v
  have hu:Tangent x.val u:=tangentScaled x.val v _ hv
  have hu1:F.F x.val u=1:=by unfold u;rw [F.posHomogeneous x.val v _ x.property hv (inv_pos.mpr hr),inv_mul_cancel₀ hr.ne']
  have H:=actualIsometryJetClosure_preservesUnit J hJ x u hu hu1
  have he:r • u=v:=by unfold u;rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  rw [←he,map_smul]
  exact ⟨tangentScaled _ _ r H.2.1,by
    rw [F.posHomogeneous _ _ r hxJ H.2.1 hr,H.2.2,mul_one,he]⟩

theorem actualIsometryJetClosure_flowEquivariance {n:ℕ} {F:SphereMetric (Fin (n+1))}
    {hAtlas:HasAtlas (ι:=Fin (n+1)) n} (P:ActualUnitFlowFamily F hAtlas)
    (J:SphereJetField n) (hJ:J∈actualIsometryJetClosure F)
    (x:RoundSphereType n) (v:Vec (Fin (n+1))) (hv:Tangent x.val v) (hu:F.F x.val v=1)
    (t:ℝ):
    let z:RoundSphereType n:=⟨(P.flow (x.val,v) t).1,(P.unitInvariant _ ⟨x.property,hv,hu⟩ t).1⟩
    sphereJetValue J z=(P.flow (sphereJetValue J x,sphereJetLinear J x v) t).1:=by
  let z:RoundSphereType n:=⟨(P.flow (x.val,v) t).1,(P.unitInvariant _ ⟨x.property,hv,hu⟩ t).1⟩
  let S:Set (SphereJetField n):={K|sphereJetValue K z=(P.flow (sphereJetValue K x,sphereJetLinear K x v) t).1}
  have hR:Continuous fun K:SphereJetField n=>(P.flow (sphereJetValue K x,sphereJetLinear K x v) t).1:=
    continuous_fst.comp ((P.initialSmooth t).continuous.comp
      ((sphereJetValue_continuous x).prodMk (sphereJetLinear_eval_continuous x v)))
  have hSc:IsClosed S:=isClosed_eq (sphereJetValue_continuous z) hR
  have hsub:Set.range (actualIsometryJetField (F:=F))⊆S:=by
    rintro K ⟨A,rfl⟩
    let D:=actualIsometryRepresentative A
    obtain ⟨hD,hDA⟩:=actualIsometryRepresentative_spec A
    change sphereJetValue (actualIsometryJetField A) z=(P.flow (sphereJetValue (actualIsometryJetField A) x,sphereJetLinear (actualIsometryJetField A) x v) t).1
    rw [actualIsometryJetField_value,actualIsometryJetField_value,actualIsometryJetField_linear,←hDA]
    change D.f (P.flow (x.val,v) t).1=(P.flow (D.f x.val,fderiv ℝ D.f x.val (tangentProjection x.val v)) t).1
    rw [projectionTangentIdentity x.val v x.property hv]
    exact actualSphereIsometryUnitFlow P D hD x.val v x.property hv hu t
  exact closure_minimal hsub hSc hJ

end
end HomogeneousRanders
