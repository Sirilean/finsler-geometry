import HomogeneousRanders.AbstractScalarIsometrySecondCountable
import HomogeneousRanders.AbstractActualScalarExponentialGlobal
import HomogeneousRanders.AbstractScalarIsometryLocalJetFormula

/-! Genuine no-small-subgroups for the compact abstract
Finsler isometry group. A local spatial jet formula gives one
common chart with derivative uniformly close to identity.
All points of a small orbit stay in that chart. An almost
largest displacement in a nontrivial subgroup would be nearly
doubled by the same element, contradicting its supremum.
No global Euclidean sphere coordinates are assumed. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [SimplyConnectedSpace M] [CompactSpace M]
  {I : Type v} (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))
  (hn : 3≤n) (hK : AbstractAtlasScalarFlag A)
    (τTime : ℝ) (hτPos : 0<τTime)
    (hτAll : ∀ z : AbstractManifoldUnitState A,AbstractAtlasFirstConjugateAt A (fun r=>G.flow r z) τTime)
local instance abstractScalarIsometryLocalNSSLocalTopology : TopologicalSpace (AbstractActualIsometryGroup A) := abstractScalarIsometryTopology A
local notation "K" => AbstractActualIsometryGroup A

set_option linter.unusedSectionVars false in
include G hn hK τTime hτPos hτAll in
theorem abstractScalarLocalIdentityIsometry (D : K)
    (x : M) (hD : ∀ᶠ y in nhds x,D.val y=y) : D=1 := by
  obtain ⟨i,hi⟩ := A.cover x
  let q : (A.chart i).target := ⟨A.chart i x,(A.chart i).map_source hi⟩
  let u := Classical.choice (abstractGaugeUnitNonempty (by omega : 1≤n) (abstractAtlasGauge A i q))
  let E := abstractActualSignedExp A G i q u 1
  have hq : (A.chart i).symm q.val=x := (A.chart i).left_inv hi
  have hDEq : (fun y : M=>D.val y)=ᶠ[nhds x] id := hD
  have hDx : D.val x=x := hDEq.eq_of_nhds
  have hNear : abstractIsometryCoordinateMap A D.val i i=ᶠ[nhds q.val] id := by
    have hc := ((A.chart i).continuousOn_invFun q.val q.property).continuousAt ((A.chart i).open_target.mem_nhds q.property)
    have hAt : ∀ᶠ y : M in nhds ((A.chart i).symm q.val),D.val y=y := by
      rw [hq]; exact hD
    have hNearInv : ∀ᶠ r : Vec (Fin n) in nhds q.val,D.val ((A.chart i).symm r)=(A.chart i).symm r :=
      hc.eventually hAt
    filter_upwards [hNearInv,(A.chart i).open_target.mem_nhds q.property] with r hr hrt
    unfold abstractIsometryCoordinateMap
    rw [Function.comp_apply,Function.comp_apply,hr,(A.chart i).right_inv hrt]
    rfl
  have hDer : fderiv ℝ (abstractIsometryCoordinateMap A D.val i i) q.val=ContinuousLinearMap.id ℝ (Vec (Fin n)) := by
    rw [hNear.fderiv_eq,fderiv_id]
  have hIso := abstractActualIsometryExponentialEquivariant A G (abstractActualIsometryRepresentative A D)
    i i q (by rw [abstractActualIsometryRepresentativeBase,hq,hDx];exact hi) u q
    (by rw [abstractActualIsometryRepresentativeBase]; exact hNear.eq_of_nhds.symm)
    u 1
  have hEq : ∀ w,D.val (E w)=E w := by
    intro w
    have h := hIso w
    rw [abstractActualIsometryRepresentativeBase,hDer,ContinuousLinearMap.id_apply] at h
    exact h
  apply Subtype.ext
  ext y
  obtain ⟨w,hw⟩ := (abstractActualCompleteScalarExpInjectiveSurjective A G i q u hn hK τTime (hτAll (abstractChartUnitState A i q u))).2 y
  rw [←hw]
  exact hEq w

set_option linter.unusedSectionVars false in
include G hn hK τTime hτPos hτAll in
theorem abstractScalarIsometryLocalDerivativeNeighborhood
    (x : M) (i : I) (hi : x∈(A.chart i).source) :
    ∃ δ>0,∃ U : Set K,IsOpen U ∧ (1:K)∈U ∧
      Metric.closedBall (A.chart i x) δ⊆(A.chart i).target ∧
      (∀ D∈U,∀ r∈Metric.closedBall (A.chart i x) δ,
        D.val ((A.chart i).symm r)∈(A.chart i).source ∧
        ‖fderiv ℝ (abstractIsometryCoordinateMap A D.val i i) r-ContinuousLinearMap.id ℝ _‖≤1/4) ∧
      ∀ D∈U,‖abstractIsometryCoordinateMap A D.val i i (A.chart i x)-A.chart i x‖<δ/8 := by
  let σ := abstractActualIsometryRepresentative A
  have hAct : Continuous (fun p : K×M=>(σ p.1).base p.2) := by
    simpa only [σ,abstractActualIsometryRepresentativeBase] using abstractScalarIsometryGroupJointEvaluation A G hn hK τTime hτPos hτAll
  let qx : (A.chart i).target := ⟨A.chart i x,(A.chart i).map_source hi⟩
  let ux := Classical.choice (abstractGaugeUnitNonempty (by omega : 1≤n) (abstractAtlasGauge A i qx))
  let X := abstractChartUnitState A i qx ux
  let d := τTime/2
  have hd : 0<d := by dsimp [d];linarith [hτPos]
  let Y := G.flow (-d) X
  let y := abstractUnitStateBase A Y
  obtain ⟨l,hl⟩ := A.cover y
  let q : (A.chart l).target := ⟨A.chart l y,(A.chart l).map_source hl⟩
  have hq : (A.chart l).symm q.val=y := (A.chart l).left_inv hl
  let u := abstractChartReadUnit A l q Y hq.symm
  let w := d • u.val
  have hu : u.val≠0 := by intro h;have hh:=u.property;rw [h,(abstractAtlasGauge A l q).zeroN] at hh;norm_num at hh
  have hw : w≠0 := smul_ne_zero hd.ne' hu
  have hr : (abstractAtlasGauge A l q).N w<τTime := by
    unfold w
    rw [(abstractAtlasGauge A l q).homogeneousN u.val d hd,u.property,mul_one]
    dsimp [d];linarith [hτPos]
  have hExp : abstractActualSignedExp A G l q u 1 w=x := by
    rw [abstractActualSignedExpUnitScale A G l q u 1 d hd u,one_mul,abstractChartReadUnitReconstruct A l q Y hq.symm]
    unfold Y
    rw [←G.groupLaw,add_neg_cancel,G.initial,abstractChartUnitStateBase]
    exact (A.chart i).left_inv hi
  obtain ⟨θ,hθ,_,F,hF,hEq⟩ := abstractScalarIsometryLocalJetFormula A G σ hn hK τTime hτPos hτAll hAct 1 y x l l i i q hq hi
    (by simpa [σ,abstractActualIsometryRepresentativeBase] using hl)
    (by simpa [σ,abstractActualIsometryRepresentativeBase] using hi) u w hw hr hExp
  let r₀ := A.chart i x
  have hFId : (fun r=>F (r,θ 1))=ᶠ[nhds r₀] id := by
    have hp := (continuous_const.prodMk continuous_id).continuousAt.eventually hEq
    filter_upwards [hp,(A.chart i).open_target.mem_nhds ((A.chart i).map_source hi)] with r hr hrt
    change F (r,θ 1)=r
    have he := hr.2.symm
    change F (r,θ 1)=A.chart i ((σ (1:K)).base ((A.chart i).symm r)) at he
    have hOne : (σ (1:K)).base ((A.chart i).symm r)=(A.chart i).symm r := by
      change (abstractActualIsometryRepresentative A (1:K)).base _=_
      rw [abstractActualIsometryRepresentativeBase]
      exact one_smul K ((A.chart i).symm r)
    rw [hOne,(A.chart i).right_inv hrt] at he
    exact he
  let DF := fun p : Vec (Fin n)×AbstractIsometryJetParameter n=>
    (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ (Vec (Fin n)) (AbstractIsometryJetParameter n))
  have hDF : ContinuousAt DF (r₀,θ 1) := by
    have hDiff : ContDiffAt ℝ 1 (fderiv ℝ F) (r₀,θ 1) :=
      hF.fderiv_right (WithTop.coe_le_coe.mpr (le_top : ((1:ℕ∞)+1) ≤ ⊤))
    let L := ContinuousLinearMap.inl ℝ (Vec (Fin n)) (AbstractIsometryJetParameter n)
    have hPre : Continuous (fun D : (Vec (Fin n)×AbstractIsometryJetParameter n)→L[ℝ]Vec (Fin n)=>D.comp L) :=
      continuous_id.clm_comp_const L
    exact ContinuousAt.comp (g:=fun D : (Vec (Fin n)×AbstractIsometryJetParameter n)→L[ℝ]Vec (Fin n)=>D.comp L)
      (f:=fderiv ℝ F) hPre.continuousAt hDiff.continuousAt
  have hDF1 : DF (r₀,θ 1)=ContinuousLinearMap.id ℝ (Vec (Fin n)) := by
    have h := (hF.differentiableAt (by simp)).hasFDerivAt.comp r₀
      (by fun_prop : HasFDerivAt (fun r : Vec (Fin n)=>(r,θ 1)) (ContinuousLinearMap.inl ℝ _ _) r₀)
    have he := h.fderiv
    change fderiv ℝ (fun r=>F (r,θ 1)) r₀=DF (r₀,θ 1) at he
    rw [hFId.fderiv_eq,fderiv_id] at he
    exact he.symm
  have hmap : ContinuousAt (fun p : K×Vec (Fin n)=>(p.2,θ p.1)) (1,r₀) := by
    have hfst : ContinuousAt (Prod.fst : K×Vec (Fin n)→K) (1,r₀) := continuous_fst.continuousAt
    have hsnd : ContinuousAt (Prod.snd : K×Vec (Fin n)→Vec (Fin n)) (1,r₀) := continuous_snd.continuousAt
    have hParam : ContinuousAt (fun p : K×Vec (Fin n)=>θ p.1) (1,r₀) :=
      ContinuousAt.comp (g:=θ) (f:=Prod.fst) hθ hfst
    exact hsnd.prodMk hParam
  have hBound : ∀ᶠ p : K×Vec (Fin n) in nhds (1,r₀),
      ‖DF (p.2,θ p.1)-ContinuousLinearMap.id ℝ _‖<1/4 := by
    have hComp : ContinuousAt (fun p : K×Vec (Fin n)=>DF (p.2,θ p.1)) (1,r₀) :=
      ContinuousAt.comp (g:=DF) (f:=fun p : K×Vec (Fin n)=>(p.2,θ p.1)) hDF hmap
    have h := hComp.eventually (Metric.ball_mem_nhds (DF (r₀,θ 1)) (by norm_num : 0<(1:ℝ)/4))
    simpa [Metric.mem_ball,dist_eq_norm,hDF1] using h
  have hF1 : ContDiffAt ℝ 1 F (r₀,θ 1) := hF.of_le (WithTop.coe_le_coe.mpr (le_top : (1:ℕ∞) ≤ ⊤))
  obtain ⟨O,hOo,hO0,hFO⟩ := hF1.contDiffOn' le_rfl (by norm_num)
  simp only [insert_eq_of_mem (mem_univ _),univ_inter] at hFO
  have hOHere : ∀ᶠ p : K×Vec (Fin n) in nhds (1,r₀),(p.2,θ p.1)∈O := hmap.eventually (hOo.mem_nhds hO0)
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp (inter_mem (inter_mem hEq hBound) hOHere)
  obtain ⟨U₀,hU₀U,hU₀o,hU₀1⟩ := mem_nhds_iff.mp hU
  obtain ⟨δ₀,hδ₀,hδsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hV
    ((A.chart i).open_target.mem_nhds ((A.chart i).map_source hi)))
  let δ := δ₀/2
  have hδ : 0<δ := by positivity
  have hBall : Metric.closedBall r₀ δ⊆V∩(A.chart i).target :=
    fun r hr=>hδsub (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hr).trans_lt (by dsimp [δ];linarith)))
  have hCenter : ContinuousAt (fun D : K=>abstractIsometryCoordinateMap A D.val i i r₀) 1 := by
    unfold abstractIsometryCoordinateMap r₀
    change ContinuousAt (fun D : K=>A.chart i (D.val ((A.chart i).symm (A.chart i x)))) 1
    rw [(A.chart i).left_inv hi]
    exact ((A.chart i).continuousOn_toFun _ hi).continuousAt ((A.chart i).open_source.mem_nhds hi) |>.comp
      (abstractScalarIsometryBaseEvaluationContinuous A hn x).continuousAt
  have hCenterNear : ∀ᶠ D in nhds (1:K),‖abstractIsometryCoordinateMap A D.val i i r₀-r₀‖<δ/8 := by
    have h0 : abstractIsometryCoordinateMap A (1:K).val i i r₀=r₀ := by
      change A.chart i ((1:K).val ((A.chart i).symm (A.chart i x)))=A.chart i x
      rw [(A.chart i).left_inv hi,show (1:K).val x=x from one_smul K x]
    have hN : ∀ᶠ y : Vec (Fin n) in nhds (abstractIsometryCoordinateMap A (1:K).val i i r₀),y∈Metric.ball r₀ (δ/8) := by
      rw [h0];exact Metric.ball_mem_nhds r₀ (by positivity : 0<δ/8)
    have hh := hCenter.eventually hN
    simpa [Metric.mem_ball,dist_eq_norm] using hh
  obtain ⟨U₁,hU₁sub,hU₁o,hU₁1⟩ := mem_nhds_iff.mp (inter_mem (hU₀o.mem_nhds hU₀1) hCenterNear)
  refine ⟨δ,hδ,U₁,hU₁o,hU₁1,fun r hr=>(hBall hr).2,?_,fun D hD=>(hU₁sub hD).2⟩
  intro D hD r hr
  have huD : D∈U := hU₀U (hU₁sub hD).1
  have hv : r∈V := (hBall hr).1
  have hPair : (D,r)∈U×ˢV := ⟨huD,hv⟩
  have hh := hUV hPair
  have hLocal : abstractIsometryCoordinateMap A D.val i i=ᶠ[nhds r](fun t=>F (t,θ D)) := by
    -- The larger open ball is contained in the same neighborhood V.
    filter_upwards [Metric.ball_mem_nhds r (by positivity : 0<δ₀/4)] with t ht
    have hT : t∈V := (hδsub (Metric.mem_ball.mpr (by
      have h := dist_triangle t r r₀
      have a := Metric.mem_ball.mp ht
      have b := Metric.mem_closedBall.mp hr
      dsimp [δ] at b;linarith))).1
    have hp : (D,t)∈U×ˢV := ⟨huD,hT⟩
    have he := (hUV hp).1.1.2
    change A.chart i ((σ D).base ((A.chart i).symm t))=F (t,θ D) at he
    change A.chart i (D.val ((A.chart i).symm t))=F (t,θ D)
    simpa only [σ,abstractActualIsometryRepresentativeBase] using he
  have hInO : (r,θ D)∈O := hh.2
  have hFD : ContDiffAt ℝ 1 F (r,θ D) :=
    (hFO _ hInO).contDiffAt (hOo.mem_nhds hInO)
  refine ⟨by simpa [σ,abstractActualIsometryRepresentativeBase] using hh.1.1.1,?_⟩
  have hdF := ((hFD.differentiableAt_one.hasFDerivAt).comp r
    (by fun_prop : HasFDerivAt (fun t : Vec (Fin n)=>(t,θ D)) (ContinuousLinearMap.inl ℝ _ _) r)).fderiv
  change fderiv ℝ (fun t=>F (t,θ D)) r=DF (r,θ D) at hdF
  rw [hLocal.fderiv_eq,hdF]
  exact (show ‖DF (r,θ D)-ContinuousLinearMap.id ℝ _‖<1/4 from hh.1.2).le

end
end HomogeneousRanders
