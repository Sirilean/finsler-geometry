import HomogeneousRanders.AbstractScalarIsometryCompactTopology

/-! Joint continuity of the genuine compact isometry action.
At any point choose a preceding nonzero radial center.
Pointwise field convergence controls its actual base image
and finite limiting jet, and the genuine moving-base
exponential formula supplies joint continuity. -/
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
local instance abstractScalarIsometryJointEvaluationLocalTopology : TopologicalSpace (AbstractActualIsometryGroup A) := abstractScalarIsometryTopology A
local notation "K" => AbstractActualIsometryGroup A

set_option linter.unusedSectionVars false in
include G hn hK τTime hτPos hτAll in
theorem abstractScalarIsometryGroupJointEvaluation :
    Continuous (fun p : K×M=>p.1.val p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let a := p.1
  let x := p.2
  obtain ⟨i,hi⟩ := A.cover x
  let qx : (A.chart i).target := ⟨A.chart i x,(A.chart i).map_source hi⟩
  let ux := Classical.choice (abstractGaugeUnitNonempty (by omega : 1≤n) (abstractAtlasGauge A i qx))
  let X := abstractChartUnitState A i qx ux
  let d := τTime/2
  have hd : 0<d := by dsimp [d];linarith [hτPos]
  let Y := G.flow (-d) X
  let y := abstractUnitStateBase A Y
  obtain ⟨l,hl⟩ := A.cover y
  obtain ⟨m,hm⟩ := A.cover (a.val y)
  obtain ⟨j,hj⟩ := A.cover (a.val x)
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
  let E := abstractActualSignedExp A G l q u 1
  have hExp : E w=x := by
    change abstractActualSignedExp A G l q u 1 (d • u.val)=x
    rw [abstractActualSignedExpUnitScale A G l q u 1 d hd u,one_mul,abstractChartReadUnitReconstruct A l q Y hq.symm]
    unfold Y X
    rw [←G.groupLaw,add_neg_cancel,G.initial,abstractChartUnitStateBase]
    exact (A.chart i).left_inv hi
  let F := abstractActualVariableExponential A G l X 1
  have hEF : ∀ a,F (q.val,a)=E a := abstractActualVariableExponentialAgree A G l X q u 1
  obtain ⟨e,heSrc,he,hInv⟩ := abstractActualScalarMovingBaseInverse A G l X (by omega) τTime hτAll (q.val,w)
    ⟨q.property,hw⟩ hr i (by change F (q.val,w)∈(A.chart i).source; rw [hEF,hExp];exact hi)
  have he0 : e (q.val,w)=(q.val,A.chart i x) := by
    rw [he]
    change (q.val,A.chart i (F (q.val,w)))=(q.val,A.chart i x)
    rw [hEF,hExp]
  let W := fun z : M=>(e.symm (q.val,A.chart i z)).2
  have hW0 : W x=w := by unfold W;rw [←he0,e.left_inv heSrc]
  have hc : ContinuousAt (fun z : M=>A.chart i z) x :=
    ((A.chart i).continuousOn_toFun x hi).continuousAt ((A.chart i).open_source.mem_nhds hi)
  have hPair : ContinuousAt (fun z : M=>(q.val,A.chart i z)) x :=
    continuousAt_const.prodMk hc
  have hZ : ContinuousAt (fun z : M=>e.symm (q.val,A.chart i z)) x := by
    rw [he0] at hInv
    exact hInv.continuousAt.comp (f:=fun z : M=>(q.val,A.chart i z)) hPair
  have hW : ContinuousAt W x :=
    continuous_snd.continuousAt.comp (f:=fun z : M=>e.symm (q.val,A.chart i z)) hZ
  have hWexp : ∀ᶠ z in nhds x,E (W z)=z := by
    have hqt : (q.val,A.chart i x)∈e.target := by rw [←he0];exact e.map_source heSrc
    have hZ0 : e.symm (q.val,A.chart i x)=(q.val,w) := by rw [←he0,e.left_inv heSrc]
    have hF : ContinuousAt F (q.val,w) := (abstractActualVariableExponentialSmooth A G l X 1 (q.val,w) ⟨q.property,hw⟩ i
      (by change F (q.val,w)∈(A.chart i).source; rw [hEF,hExp];exact hi)).1
    rw [←hZ0] at hF
    have hFcomp : ContinuousAt (fun z : M=>F (e.symm (q.val,A.chart i z))) x :=
      hF.comp (f:=fun z : M=>e.symm (q.val,A.chart i z)) hZ
    have hNear : ∀ᶠ z in nhds x,F (e.symm (q.val,A.chart i z))∈(A.chart i).source := by
      apply hFcomp.eventually
      change (A.chart i).source∈nhds (F (e.symm (q.val,A.chart i x)))
      rw [hZ0,hEF,hExp]
      exact (A.chart i).open_source.mem_nhds hi
    filter_upwards [hPair.eventually (e.open_target.mem_nhds hqt),
      (A.chart i).open_source.mem_nhds hi,hNear] with z hz hzi hFz
    have hh := e.right_inv hz
    rw [he] at hh
    have h1 : (e.symm (q.val,A.chart i z)).1=q.val := congrArg Prod.fst hh
    have h2 : A.chart i (F (e.symm (q.val,A.chart i z)))=A.chart i z := congrArg Prod.snd hh
    have hpair : (q.val,W z)=e.symm (q.val,A.chart i z) := Prod.ext h1.symm rfl
    rw [←hEF,hpair]
    exact (A.chart i).injOn hFz hzi h2
  let θ := fun D : K=>abstractActualJetLinear A (abstractActualIsometryUnitField A D) l m q
  have hθ : ContinuousAt θ a := by
    have hD := abstractActualJetLinearContinuousAt A (abstractActualIsometryUnitField A a) l m q
      (fun k=>by
        unfold abstractActualIsometryUnitField
        rw [abstractAtlasUnitLiftBase,abstractActualIsometryRepresentativeBase,abstractChartUnitStateBase,hq]
        exact hm)
    exact hD.comp (abstractScalarIsometryFieldContinuous A).continuousAt
  have hθw : θ a w≠0 := by
    have h := abstractActualJetLinearActual A a l m q (by rwa [hq])
    change abstractActualJetLinear A (abstractActualIsometryUnitField A a) l m q w≠0
    rw [h]
    have hInj := abstractIsometryCoordinateDerivativeInjective A (abstractActualIsometryRepresentative A a)
      l m q.val q.property (by rw [abstractActualIsometryRepresentativeBase,hq];exact hm)
    rw [abstractActualIsometryRepresentativeBase] at hInj
    exact fun h=>hw (hInj (by rw [h,map_zero]))
  let B := fun b : K×M=>(A.chart m (b.1.val y),θ b.1 (W b.2))
  let H := abstractActualVariableExponential A G m X 1
  have hpbase : (B p).1∈(A.chart m).target := (A.chart m).map_source hm
  have hpvel : (B p).2≠0 := by change θ a (W x)≠0;rw [hW0];exact hθw
  have hBase : ContinuousAt (fun b : K×M=>b.1.val y) p :=
    ContinuousAt.comp (f:=fun b : K×M=>b.1) (g:=fun D : K=>D.val y)
      (abstractScalarIsometryBaseEvaluationContinuous A hn y).continuousAt continuous_fst.continuousAt
  have hBaseChart : ContinuousAt (fun b : K×M=>A.chart m (b.1.val y)) p :=
    ContinuousAt.comp (f:=fun b : K×M=>b.1.val y) (g:=A.chart m)
      (((A.chart m).continuousOn_toFun _ hm).continuousAt ((A.chart m).open_source.mem_nhds hm)) hBase
  have hB : ContinuousAt B p :=
    hBaseChart.prodMk
      ((hθ.comp continuous_fst.continuousAt).clm_apply (hW.comp continuous_snd.continuousAt))
  have hH0 : H (B p)=a.val x := by
    let q' : (A.chart m).target := ⟨A.chart m (a.val y),hpbase⟩
    let u' := Classical.choice (abstractGaugeUnitNonempty (by omega : 1≤n) (abstractAtlasGauge A m q'))
    have hθa := abstractActualJetLinearActual A a l m q (by rwa [hq])
    change H (q'.val,θ a (W x))=a.val x
    rw [hW0,show θ a=fderiv ℝ (abstractIsometryCoordinateMap A a.val l m) q.val from hθa]
    unfold H
    rw [abstractActualVariableExponentialAgree A G m X q' u' 1]
    have h := abstractActualIsometryExponentialEquivariant A G (abstractActualIsometryRepresentative A a)
      l m q (by rw [abstractActualIsometryRepresentativeBase,hq];exact hm) u q'
      (by
        change A.chart m (a.val y)=A.chart m ((abstractActualIsometryRepresentative A a).base ((A.chart l).symm q.val))
        rw [abstractActualIsometryRepresentativeBase,hq]) u' 1 w
    rw [abstractActualIsometryRepresentativeBase] at h
    change a.val (E w)=_ at h
    rw [hExp] at h
    exact h.symm
  have hH := (abstractActualVariableExponentialSmooth A G m X 1 (B p) ⟨hpbase,hpvel⟩ j
    (by change H (B p)∈(A.chart j).source; rw [hH0];exact hj)).1
  apply (hH.comp hB).congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.eventually hWexp,
    ((abstractScalarIsometryBaseEvaluationContinuous A hn y).continuousAt.comp continuous_fst.continuousAt).eventually
      ((A.chart m).open_source.mem_nhds hm)] with b hb hm'
  let q' : (A.chart m).target := ⟨A.chart m (b.1.val y),(A.chart m).map_source hm'⟩
  let u' := Classical.choice (abstractGaugeUnitNonempty (by omega : 1≤n) (abstractAtlasGauge A m q'))
  have hθb := abstractActualJetLinearActual A b.1 l m q (by rwa [hq])
  change b.1.val b.2=H (q'.val,θ b.1 (W b.2))
  rw [show θ b.1=fderiv ℝ (abstractIsometryCoordinateMap A b.1.val l m) q.val from hθb]
  unfold H
  rw [abstractActualVariableExponentialAgree A G m X q' u' 1]
  have h := abstractActualIsometryExponentialEquivariant A G (abstractActualIsometryRepresentative A b.1)
    l m q (by rw [abstractActualIsometryRepresentativeBase,hq];exact hm') u q'
    (by
      change A.chart m (b.1.val y)=A.chart m ((abstractActualIsometryRepresentative A b.1).base ((A.chart l).symm q.val))
      rw [abstractActualIsometryRepresentativeBase,hq]) u' 1 (W b.2)
  rw [abstractActualIsometryRepresentativeBase] at h
  change b.1.val (E (W b.2))=_ at h
  rw [hb] at h
  exact h

include G hn hK τTime hτPos hτAll in
theorem abstractScalarIsometryTopologicalGroup : IsTopologicalGroup K := by
  letI := abstractScalarIsometryCompact A G hn hK τTime hτPos hτAll
  letI := abstractScalarIsometryHausdorff A hn
  have he := abstractScalarIsometryPointwiseEmbedding A G hn hK τTime hτPos hτAll
  have hEval := abstractScalarIsometryGroupJointEvaluation A G hn hK τTime hτPos hτAll
  have hmul : Continuous (fun p : K×K=>p.1*p.2) := he.isInducing.continuous_iff.mpr
    (continuous_pi (fun x=>hEval.comp (continuous_fst.prodMk
      (hEval.comp (continuous_snd.prodMk continuous_const)))))
  have hinv : Continuous (fun k : K=>k⁻¹) := by
    let C : Set (K×K) := {p | p.1*p.2=1}
    have hC : IsClosed C := isClosed_eq hmul continuous_const
    letI : CompactSpace C := isCompact_iff_compactSpace.mp hC.isCompact
    let f : C→K := fun p=>p.val.1
    have hf : Continuous f := continuous_fst.comp continuous_subtype_val
    have hs : Surjective f := fun k=>⟨⟨(k,k⁻¹),mul_inv_cancel k⟩,rfl⟩
    have hq := IsQuotientMap.of_surjective_continuous hs hf
    apply hq.continuous_iff.mpr
    have he : (fun k : K=>k⁻¹)∘f=(fun p : C=>p.val.2) := by
      funext p
      exact (mul_eq_one_iff_eq_inv'.mp p.property).symm
    rw [he]
    exact continuous_snd.comp continuous_subtype_val
  letI : ContinuousMul K := ⟨hmul⟩
  letI : ContinuousInv K := ⟨hinv⟩
  exact {}

end
end HomogeneousRanders
