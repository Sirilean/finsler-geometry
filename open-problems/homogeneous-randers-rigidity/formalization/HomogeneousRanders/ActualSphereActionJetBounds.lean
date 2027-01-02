import HomogeneousRanders.ActualSphereActionJetEmbedding

/-! Uniform Finsler/round norm equivalence on the sphere from
the compact round unit tangent bundle. The actual isometry
one-jets have uniformly bounded ambient coordinate columns.
The closure of their finite-dimensional coordinate image is
compact; a separate closure-realization step is still needed. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators ContDiff
open Set Topology Filter

theorem actualSphereGaugeUniformBounds {n:ℕ} (hn:1<n)
    (F:SphereMetric (Fin (n+1))):
    ∃ a b:ℝ,0<a ∧ 0<b ∧
      ∀ x v,OnSphere x→Tangent x v→a*roundLength v≤F.F x v ∧ F.F x v≤b*roundLength v:=by
  let S:=roundUnitTangentLocus (ι:=Fin (n+1))
  let f:=fun z:Vec (Fin (n+1))×Vec (Fin (n+1))=>F.F z.1 z.2
  have hS:S.Nonempty:=by
    let x:=localBasis (0:Fin (n+1))
    let v:=localBasis (1:Fin (n+1))
    have hx:OnSphere x:=actualCoordinateBasisSphere _
    have hv:OnSphere v:=actualCoordinateBasisSphere _
    have ht:Tangent x v:=by
      unfold Tangent x v
      rw [actualCoordinateBasisPair,if_neg (by intro he;have H:=congrArg Fin.val he;simp at H;omega)]
    exact ⟨(x,v),hx,ht,hv⟩
  have hC:ContinuousOn f S:=F.smoothSlit.continuousOn.mono roundUnitTangentInSlit
  obtain ⟨u,hu,hmin⟩:=roundUnitTangentLocusCompact.exists_isMinOn hS hC
  obtain ⟨w,hw,hmax⟩:=roundUnitTangentLocusCompact.exists_isMaxOn hS hC
  let a:=f u
  let b:=f w
  have hun:u.2≠0:=by intro h;have H:=hu.2.2;rw [h] at H;norm_num [dot] at H
  have hwn:w.2≠0:=by intro h;have H:=hw.2.2;rw [h] at H;norm_num [dot] at H
  have ha:0<a:=F.positive _ _ hu.1 hu.2.1 hun
  have hb:0<b:=F.positive _ _ hw.1 hw.2.1 hwn
  refine ⟨a,b,ha,hb,?_⟩
  intro x v hx hv
  by_cases hvn:v=0
  · subst v;rw [F.zero x hx];simp [roundLength,dot]
  let r:=roundLength v
  have hr:0<r:=roundLengthPositive v hvn
  let z:=(x,r⁻¹ • v)
  have hz:z∈S:=⟨hx,tangentScaled x v _ hv,normalizedRoundDirection v hvn⟩
  have hlo:a≤F.F x (r⁻¹ • v):=hmin hz
  have hup:F.F x (r⁻¹ • v)≤b:=hmax hz
  rw [F.posHomogeneous x v _ hx hv (inv_pos.mpr hr)] at hlo hup
  have h1:=mul_le_mul_of_nonneg_left hlo hr.le
  have h2:=mul_le_mul_of_nonneg_left hup hr.le
  rw [←mul_assoc,mul_inv_cancel₀ hr.ne',one_mul] at h1 h2
  exact ⟨by simpa [mul_comm] using h1,by simpa [mul_comm] using h2⟩

theorem actualSphereIsometryUniformTangentBound {n:ℕ} (hn:1<n)
    (F:SphereMetric (Fin (n+1))):
    ∃ M>0,∀ D:SphereDiffeomorphism (Fin (n+1)),MetricIsometry F D→
      ∀ x v,OnSphere x→Tangent x v→ roundLength (fderiv ℝ D.f x v)≤M*roundLength v:=by
  obtain ⟨a,b,ha,hb,hB⟩:=actualSphereGaugeUniformBounds hn F
  refine ⟨b/a,div_pos hb ha,?_⟩
  intro D hD x v hx hv
  have hV:=actualSphereDiffeomorphismDerivativeTangent D x v hx hv
  have H: a*roundLength (fderiv ℝ D.f x v)≤F.F (D.f x) (fderiv ℝ D.f x v):=
    (hB _ _ (D.intoSphere x hx) hV).1
  rw [hD x v hx hv] at H
  apply (le_of_mul_le_mul_left _ ha)
  calc
    a*roundLength (fderiv ℝ D.f x v)≤b*roundLength v:=H.trans (hB x v hx hv).2
    _=a*(b/a*roundLength v):=by field_simp [ha.ne']

def actualJetCoordinateMap {n:ℕ} {F:SphereMetric (Fin (n+1))}
    (x:RoundSphereType n) (A:ActualFinslerIsometryGroup F):
    Vec (Fin (n+1))×(Fin (n+1)→Vec (Fin (n+1))):=
  ((A.val x).val,fun i=>(actualIsometryGlobalJet x A).2 (localBasis i))

theorem actualJetCoordinateMap_injective {n:ℕ} (hn:1<n) (F:SphereMetric (Fin (n+1)))
    (hAtlas:HasAtlas (ι:=Fin (n+1)) n) (x:RoundSphereType n):
    Function.Injective (actualJetCoordinateMap (F:=F) x):=by
  intro A B h
  apply actualIsometryGlobalJet_injective hn F hAtlas x
  apply Prod.ext
  · have hh:=congrArg Prod.fst h;exact hh
  · apply ContinuousLinearMap.ext;intro v
    have hCol:=congrArg Prod.snd h
    have hv:v=∑ i,v i • localBasis i:=by
      funext j;simp [localBasis,Finset.sum_apply,Pi.smul_apply]
    rw [hv,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_smul,map_smul]
    exact congrArg (fun u=>v i • u) (congrFun hCol i)

theorem actualJetCoordinateMap_boundedBox {n:ℕ} (hn:1<n) (F:SphereMetric (Fin (n+1)))
    (x:RoundSphereType n):
    ∃ M>0,∀ A:ActualFinslerIsometryGroup F,
      (actualJetCoordinateMap x A).1∈Set.pi univ (fun _=>Icc (-1:ℝ) 1) ∧
      (actualJetCoordinateMap x A).2∈Set.pi univ (fun _=>Set.pi univ (fun _=>Icc (-M:ℝ) M)):=by
  obtain ⟨C,hC,hD⟩:=actualSphereIsometryUniformTangentBound hn F
  let R:=∑ i:Fin (n+1),roundLength (tangentProjection x.val (localBasis i))
  have hR:0≤R:=Finset.sum_nonneg (fun i hi=>Real.sqrt_nonneg _)
  let M:=1+C*R
  have hM:0<M:=by dsimp [M];positivity
  refine ⟨M,hM,?_⟩
  intro A
  constructor
  · intro i hi
    have hh:=componentAbsLeRoundLength (A.val x).val i
    have hr:roundLength (A.val x).val=1:=by unfold roundLength;rw [show dot (A.val x).val (A.val x).val=1 from (A.val x).property];norm_num
    rw [hr] at hh
    exact abs_le.mp hh
  · intro i hi j hj
    let D:=actualIsometryRepresentative A
    have hrep:MetricIsometry F D:=(actualIsometryRepresentative_spec A).1
    let v:=tangentProjection x.val (localBasis i)
    have hv:Tangent x.val v:=normalProjectionNormal _ _ x.property
    have H:=hD D hrep x.val v x.property hv
    have hb:roundLength v≤R:=Finset.single_le_sum (f:=fun k : Fin (n+1)=>roundLength (tangentProjection x.val (localBasis k))) (fun i hi=>Real.sqrt_nonneg _) (Finset.mem_univ i)
    have hc:=componentAbsLeRoundLength (fderiv ℝ D.f x.val v) j
    apply abs_le.mp
    change |(fderiv ℝ D.f x.val v) j|≤M
    exact hc.trans (H.trans (by dsimp [M];nlinarith [mul_le_mul_of_nonneg_left hb hC.le]))

theorem actualJetCoordinateClosureCompact {n:ℕ} (hn:1<n) (F:SphereMetric (Fin (n+1)))
    (x:RoundSphereType n):
    IsCompact (closure (Set.range (actualJetCoordinateMap (F:=F) x))):=by
  obtain ⟨M,hM,hB⟩:=actualJetCoordinateMap_boundedBox hn F x
  let K:Set (Vec (Fin (n+1))×(Fin (n+1)→Vec (Fin (n+1)))):=
    (Set.pi univ (fun _=>Icc (-1:ℝ) 1)) ×ˢ
    (Set.pi univ (fun _=>Set.pi univ (fun _=>Icc (-M:ℝ) M)))
  have hK:IsCompact K:=(isCompact_univ_pi fun _=>isCompact_Icc).prod
    (isCompact_univ_pi fun _=>isCompact_univ_pi fun _=>isCompact_Icc)
  have hsub:Set.range (actualJetCoordinateMap (F:=F) x)⊆K:=by
    rintro z ⟨A,rfl⟩
    exact hB A
  exact hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed)

end
end HomogeneousRanders
