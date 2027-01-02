import HomogeneousRanders.AbstractActualScalarMovingBaseInverse
import HomogeneousRanders.AbstractActualIsometryJetClosure

/-! Realize a limit jet field by a genuinely smooth point map.
The true global flow intertwining gives radial equivariance
and the local nonzero exponential chart reconstructs smooth
point values. Actual unit geodesics then identify its
derivative with the limiting norm-preserving linear map. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [SimplyConnectedSpace M]
  {I : Type v} (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))
  (hn : 3≤n) (hK : AbstractAtlasScalarFlag A)
    (τTime : ℝ) (hτPos : 0<τTime)
    (hτAll : ∀ z : AbstractManifoldUnitState A,AbstractAtlasFirstConjugateAt A (fun r=>G.flow r z) τTime)
  (J : AbstractActualUnitJetField A) (hJ : J∈abstractActualUnitJetClosure A)
local notation "P" => abstractActualJetPoint A (by omega : 1≤n) J

set_option linter.unusedSectionVars false in
include hJ in
theorem abstractScalarJetGaugePreserving (i j : I) (q : (A.chart i).target)
    (hj : P ((A.chart i).symm q.val)∈(A.chart j).source)
    (w : Vec (Fin n)) :
    A.norm j (A.chart j (P ((A.chart i).symm q.val))) (abstractActualJetLinear A J i j q w)=
      A.norm i q.val w := by
  let N := abstractAtlasGauge A i q
  let L := abstractActualJetLinear A J i j q
  by_cases hw : w=0
  · simp [hw,A.normZero j _ ((A.chart j).map_source hj)]
    exact (A.normZero i q.val q.property).symm
  · have hN := N.positiveN w hw
    let u := abstractGaugeNormalize N w hN
    let z := J (abstractChartUnitState A i q u)
    have hb : abstractUnitStateBase A z=P ((A.chart i).symm q.val) := by
      rw [←abstractActualJetPointEq A (by omega : 1≤n) J hJ,abstractChartUnitStateBase]
    have hz : abstractUnitStateBase A z∈(A.chart j).source := by rwa [hb]
    have hV : abstractStateVelocity A j z=L u.val :=
      abstractActualJetUnitCoordinate A (by omega : 1≤n) J hJ i j q hj u
    have he := abstractAtlasUnitCoordinateNorm A j z hz
    rw [hV] at he
    unfold abstractStatePosition at he
    rw [hb] at he
    have hw' : N.N w • u.val=w := abstractGaugeNormalizeReconstruct N w hN
    rw [←hw',map_smul,A.normHomogeneous j _ _ _ ((A.chart j).map_source hj) hN,he,mul_one,hw']
    rfl

include hJ in
theorem abstractScalarJetLinearInjective (i j : I) (q : (A.chart i).target)
    (hj : P ((A.chart i).symm q.val)∈(A.chart j).source) :
    Injective (abstractActualJetLinear A J i j q) := by
  let L := abstractActualJetLinear A J i j q
  intro u v h
  have he : L (u-v)=0 := by rw [map_sub,h,sub_self]
  have hNorm := abstractScalarJetGaugePreserving A hn J hJ i j q hj (u-v)
  change A.norm j (A.chart j (P ((A.chart i).symm q.val))) (L (u-v))=A.norm i q.val (u-v) at hNorm
  rw [he,A.normZero j _ ((A.chart j).map_source hj)] at hNorm
  by_contra hne
  exact (ne_of_gt (A.normPositive i q.val (u-v) q.property (sub_ne_zero.mpr hne))) hNorm.symm

include hJ in
theorem abstractScalarJetRadialEquivariance (i j : I) (q : (A.chart i).target)
    (hj : P ((A.chart i).symm q.val)∈(A.chart j).source)
    (p : (A.chart j).target) (hp : p.val=A.chart j (P ((A.chart i).symm q.val)))
    (u₀ : AbstractGaugeUnit (abstractAtlasGauge A i q))
    (v₀ : AbstractGaugeUnit (abstractAtlasGauge A j p)) (σ : ℝ) (w : Vec (Fin n)) :
    P (abstractActualSignedExp A G i q u₀ σ w)=
      abstractActualSignedExp A G j p v₀ σ (abstractActualJetLinear A J i j q w) := by
  let N := abstractAtlasGauge A i q
  let R := abstractAtlasGauge A j p
  let L := abstractActualJetLinear A J i j q
  have hI := abstractScalarJetLinearInjective A hn J hJ i j q hj
  have hpBase : (A.chart j).symm p.val=P ((A.chart i).symm q.val) := by rw [hp];exact (A.chart j).left_inv hj
  by_cases hw : w=0
  · rw [hw,map_zero,abstractActualSignedExpZero,abstractActualSignedExpZero,hpBase]
  · have hLw : L w≠0 := fun h=>hw (hI (by rwa [map_zero]))
    have hN : R.N (L w)=N.N w := by
      change A.norm j p.val (L w)=A.norm i q.val w
      rw [hp]
      exact abstractScalarJetGaugePreserving A hn J hJ i j q hj w
    let u := abstractGaugeNormalize N w (N.positiveN w hw)
    let v := abstractGaugeNormalize R (L w) (R.positiveN _ hLw)
    have hJV : J (abstractChartUnitState A i q u)=abstractChartUnitState A j p v := by
      have hb : abstractUnitStateBase A (J (abstractChartUnitState A i q u))=(A.chart j).symm p.val := by
        rw [←abstractActualJetPointEq A (by omega : 1≤n) J hJ,abstractChartUnitStateBase,hpBase]
      apply abstractUnitStateChartCoordinatesUnique A j
      · rw [hb];exact (A.chart j).map_target p.property
      · exact (A.chart j).map_target p.property
      · unfold abstractStatePosition
        rw [hb,abstractChartUnitStateBase]
      · rw [abstractActualJetUnitCoordinate A (by omega : 1≤n) J hJ i j q hj u,abstractChartUnitStateVelocity]
        change L ((N.N w)⁻¹ • w)=(R.N (L w))⁻¹ • L w
        rw [map_smul,hN]
    have hU : abstractActualRadialInitial A i q u₀ w=abstractChartUnitState A i q u := by
      unfold abstractActualRadialInitial
      rw [dif_neg hw]
    have hV : abstractActualRadialInitial A j p v₀ (L w)=abstractChartUnitState A j p v := by
      unfold abstractActualRadialInitial
      rw [dif_neg hLw]
    unfold abstractActualSignedExp
    rw [hU,hV,hN,abstractActualJetPointFlow A G (by omega : 1≤n) J hJ,hJV]

set_option linter.unusedSectionVars false in
include G hK τTime hτPos hτAll hJ in
theorem abstractScalarJetPointContinuousAtSmooth
    (x : M) (i j : I) (hi : x∈(A.chart i).source) (hj : P x∈(A.chart j).source) :
    ContinuousAt P x ∧ ContDiffAt ℝ ∞ (A.chart j ∘ P ∘ (A.chart i).symm) (A.chart i x) := by
  let qx : (A.chart i).target := ⟨A.chart i x,(A.chart i).map_source hi⟩
  let ux := Classical.choice (abstractGaugeUnitNonempty (by omega : 1≤n) (abstractAtlasGauge A i qx))
  let X := abstractChartUnitState A i qx ux
  let d := τTime/2
  have hd : 0<d := by dsimp [d];linarith [hτPos]
  let Y := G.flow (-d) X
  let y := abstractUnitStateBase A Y
  obtain ⟨l,hl⟩ := A.cover y
  obtain ⟨m,hm⟩ := A.cover (P y)
  let q : (A.chart l).target := ⟨A.chart l y,(A.chart l).map_source hl⟩
  let p : (A.chart m).target := ⟨A.chart m (P y),(A.chart m).map_source hm⟩
  have hq : (A.chart l).symm q.val=y := (A.chart l).left_inv hl
  let u := abstractChartReadUnit A l q Y hq.symm
  let v := Classical.choice (abstractGaugeUnitNonempty (by omega : 1≤n) (abstractAtlasGauge A m p))
  let w := d • u.val
  let L := abstractActualJetLinear A J l m q
  have hu : u.val≠0 := by intro h;have hu':=u.property;rw [h,(abstractAtlasGauge A l q).zeroN] at hu';norm_num at hu'
  have hw : w≠0 := smul_ne_zero hd.ne' hu
  have hr : (abstractAtlasGauge A l q).N w<τTime := by
    unfold w
    rw [(abstractAtlasGauge A l q).homogeneousN u.val d hd,u.property,mul_one]
    dsimp [d];linarith [hτPos]
  let E := abstractActualSignedExp A G l q u 1
  let F := abstractActualSignedExp A G m p v 1
  have hExp : E w=x := by
    change abstractActualSignedExp A G l q u 1 (d • u.val)=x
    rw [abstractActualSignedExpUnitScale A G l q u 1 d hd u,one_mul,
      abstractChartReadUnitReconstruct A l q Y hq.symm]
    unfold Y X
    rw [←G.groupLaw,add_neg_cancel,G.initial,abstractChartUnitStateBase]
    exact (A.chart i).left_inv hi
  have hEquiv : ∀ a,P (E a)=F (L a) :=
    abstractScalarJetRadialEquivariance A G hn J hJ l m q (by rwa [hq]) p
      (by change A.chart m (P y)=A.chart m (P ((A.chart l).symm q.val));rw [hq]) u v 1
  have hLInj : Injective L := abstractScalarJetLinearInjective A hn J hJ l m q (by rwa [hq])
  have hLw : L w≠0 := fun he=>hw (hLInj (by rw [he,map_zero]))
  have hFL : F (L w)=P x := by rw [←hEquiv,hExp]
  let fallback := X
  have hEF : ∀ a,abstractActualVariableExponential A G l fallback 1 (q.val,a)=E a :=
    abstractActualVariableExponentialAgree A G l fallback q u 1
  obtain ⟨e,heSrc,he,hInv⟩ := abstractActualScalarMovingBaseInverse A G l fallback (by omega) τTime hτAll (q.val,w)
    ⟨q.property,hw⟩ hr i (by rw [hEF,hExp];exact hi)
  have hEq0 : e (q.val,w)=(q.val,A.chart i x) := by
    rw [he]
    change (q.val,A.chart i (abstractActualVariableExponential A G l fallback 1 (q.val,w)))=(q.val,A.chart i x)
    rw [hEF,hExp]
  let R := fun r : Vec (Fin n)=>(e.symm (q.val,r)).2
  have hR0 : R (A.chart i x)=w := by unfold R;rw [←hEq0,e.left_inv heSrc]
  have hR : ContDiffAt ℝ ∞ R (A.chart i x) := by
    rw [hEq0] at hInv
    exact contDiffAt_snd.comp _ (hInv.comp _ (contDiffAt_const.prodMk contDiffAt_id))
  have hInverse : ∀ᶠ r in nhds (A.chart i x),E (R r)=(A.chart i).symm r := by
    have hsrc : (q.val,A.chart i x)∈e.target := by rw [←hEq0];exact e.map_source heSrc
    have hZ0 : e.symm (q.val,A.chart i x)=(q.val,w) := by rw [←hEq0,e.left_inv heSrc]
    have hZ : ContinuousAt (fun r : Vec (Fin n)=>e.symm (q.val,r)) (A.chart i x) := by
      rw [hEq0] at hInv
      exact hInv.continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt
    have hC := (abstractActualVariableExponentialSmooth A G l fallback 1 (q.val,w) ⟨q.property,hw⟩ i
      (by rw [hEF,hExp];exact hi)).1
    rw [←hZ0] at hC
    have hCE : ContinuousAt (fun r : Vec (Fin n)=>abstractActualVariableExponential A G l fallback 1 (e.symm (q.val,r))) (A.chart i x) :=
      hC.comp (f:=fun r : Vec (Fin n)=>e.symm (q.val,r)) hZ
    have hNear : ∀ᶠ r in nhds (A.chart i x),abstractActualVariableExponential A G l fallback 1 (e.symm (q.val,r))∈(A.chart i).source := by
      apply hCE.eventually
      change (A.chart i).source∈nhds (abstractActualVariableExponential A G l fallback 1 (e.symm (q.val,A.chart i x)))
      rw [hZ0,hEF,hExp]
      exact (A.chart i).open_source.mem_nhds hi
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually (e.open_target.mem_nhds hsrc),
      (A.chart i).open_target.mem_nhds ((A.chart i).map_source hi),
      hNear] with r hr₁ hr₂ hr₃
    have heq := e.right_inv hr₁
    rw [he] at heq
    have hfirst : (e.symm (q.val,r)).1=q.val := congrArg Prod.fst heq
    have hsecond : A.chart i (abstractActualVariableExponential A G l fallback 1 (e.symm (q.val,r)))=r :=
      congrArg Prod.snd heq
    have hpair : (q.val,R r)=e.symm (q.val,r) := Prod.ext hfirst.symm rfl
    rw [←hEF,hpair]
    exact (A.chart i).injOn hr₃ ((A.chart i).map_target hr₂) (hsecond.trans ((A.chart i).right_inv hr₂).symm)
  have hF := abstractActualVariableExponentialSmooth A G m fallback 1 (p.val,L w) ⟨p.property,hLw⟩ j
    (by
      rw [abstractActualVariableExponentialAgree A G m fallback p v 1 (L w)]
      change F (L w)∈(A.chart j).source
      rwa [hFL])
  have hmap : ContDiffAt ℝ ∞ (fun r : Vec (Fin n)=>(p.val,L (R r))) (A.chart i x) :=
    contDiffAt_const.prodMk (L.contDiff.contDiffAt.comp _ hR)
  have hAgree : ∀ r : Vec (Fin n), F (L (R r))=
      abstractActualVariableExponential A G m fallback 1 (p.val,L (R r)) :=
    fun r=>(abstractActualVariableExponentialAgree A G m fallback p v 1 (L (R r))).symm
  have hSmooth : ContDiffAt ℝ ∞ (fun r=>A.chart j (F (L (R r)))) (A.chart i x) := by
    have h := hF.2
    rw [←hR0] at h
    have h' := ContDiffAt.comp
      (g:=(A.chart j)∘abstractActualVariableExponential A G m fallback 1)
      (f:=fun r : Vec (Fin n)=>(p.val,L (R r))) (A.chart i x) h hmap
    exact h'.congr_of_eventuallyEq
      (Eventually.of_forall (fun r=>congrArg (A.chart j) (hAgree r)))
  have hEq : (A.chart j∘P∘(A.chart i).symm)=ᶠ[nhds (A.chart i x)]
      (fun r=>A.chart j (F (L (R r)))) := by
    filter_upwards [hInverse] with r hr
    rw [Function.comp_apply,Function.comp_apply,←hr,hEquiv]
  have hCont : ContinuousAt (fun r=>F (L (R r))) (A.chart i x) := by
    have h := hF.1
    rw [←hR0] at h
    have h' := ContinuousAt.comp
      (g:=abstractActualVariableExponential A G m fallback 1)
      (f:=fun r : Vec (Fin n)=>(p.val,L (R r))) h hmap.continuousAt
    exact h'.congr_of_eventuallyEq (Eventually.of_forall hAgree)
  have hPC : ContinuousAt (P∘(A.chart i).symm) (A.chart i x) := by
    apply hCont.congr_of_eventuallyEq
    filter_upwards [hInverse] with r hr
    change P ((A.chart i).symm r)=F (L (R r))
    rw [←hr,hEquiv]
  have hc := hPC.comp (((A.chart i).continuousOn_toFun x hi).continuousAt ((A.chart i).open_source.mem_nhds hi))
  have he' : P=ᶠ[nhds x] (P∘(A.chart i).symm∘A.chart i) := by
    filter_upwards [(A.chart i).open_source.mem_nhds hi] with r hr
    exact (congrArg P ((A.chart i).left_inv hr)).symm
  exact ⟨hc.congr_of_eventuallyEq he',hSmooth.congr_of_eventuallyEq hEq⟩

end
end HomogeneousRanders
