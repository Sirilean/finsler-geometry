import HomogeneousRanders.AbstractActualIsometryLocalJetFormula
import HomogeneousRanders.AbstractScalarIsometryJetContinuity

/-! True local smooth spatial formulas for a continuously
parameterized family of isometries: use a nonzero radial chart
centered at a preceding point on an actual geodesic, and the
moving-base exponential at its image. The parameter is only
the recovered continuous finite-dimensional first jet. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v k
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [SimplyConnectedSpace M]
  {I : Type v} (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))
  {K : Type k} [TopologicalSpace K] (σ : K→AbstractAtlasIsometry A)

theorem abstractScalarIsometryLocalJetFormula
    (hn : 3≤n) (hK : AbstractAtlasScalarFlag A)
    (τTime : ℝ) (hτPos : 0<τTime)
    (hτAll : ∀ z : AbstractManifoldUnitState A,AbstractAtlasFirstConjugateAt A (fun r=>G.flow r z) τTime)
    (hAct : Continuous (fun z : K×M=>(σ z.1).base z.2))
    (a : K) (y x : M)
    (i j l m : I) (q : (A.chart i).target)
    (hy : (A.chart i).symm q.val=y) (hx : x∈(A.chart l).source)
    (hja : (σ a).base y∈(A.chart j).source) (hma : (σ a).base x∈(A.chart m).source)
    (u : AbstractGaugeUnit (abstractAtlasGauge A i q))
    (w : Vec (Fin n)) (hw : w≠0) (hr : (abstractAtlasGauge A i q).N w<τTime)
    (hExp : abstractActualSignedExp A G i q u 1 w=x) :
    ∃ θ : K→AbstractIsometryJetParameter n,ContinuousAt θ a ∧
      ContinuousOn θ {g | (σ g).base y∈(A.chart j).source} ∧
      ∃ F : Vec (Fin n)×AbstractIsometryJetParameter n→Vec (Fin n),
      ContDiffAt ℝ ∞ F (A.chart l x,θ a) ∧
      ∀ᶠ p : K×Vec (Fin n) in nhds (a,A.chart l x),
        (σ p.1).base ((A.chart l).symm p.2)∈(A.chart m).source ∧
        A.chart m ((σ p.1).base ((A.chart l).symm p.2))=F (p.2,θ p.1) := by
  let fallback := abstractChartUnitState A i q u
  let E := abstractActualVariableExponential A G i fallback 1
  let z : AbstractChartPhase n := (q.val,w)
  have hz : z∈abstractChartSlit A i := ⟨q.property,hw⟩
  have hE : E z=x := (abstractActualVariableExponentialAgree A G i fallback q u 1 w).trans hExp
  obtain ⟨e,heSrc,he,hInv⟩ := abstractActualScalarMovingBaseInverse A G i fallback (by omega) τTime hτAll z hz hr l
    (by change E z∈(A.chart l).source; rwa [hE])
  let r₀ := A.chart l x
  have hE0 : e z=(q.val,r₀) := by rw [he];exact Prod.ext rfl (congrArg (A.chart l) hE)
  let W := fun r : Vec (Fin n)=>(e.symm (q.val,r)).2
  have hW0 : W r₀=w := by unfold W r₀;rw [←hE0,e.left_inv heSrc]
  have hW : ContDiffAt ℝ ∞ W r₀ := by
    rw [hE0] at hInv
    exact contDiffAt_snd.comp r₀ (hInv.comp r₀ (contDiffAt_const.prodMk contDiffAt_id))
  let p := fun g : K=>A.chart j ((σ g).base y)
  let L := fun g : K=>fderiv ℝ (abstractIsometryCoordinateMap A (σ g).base i j) q.val
  let θ := fun g : K=>(p g,L g)
  have hBase (g : K) : ContinuousAt (fun b : K=>(σ b).base y) g :=
    hAct.continuousAt.comp
      (show ContinuousAt (fun b : K=>(b,y)) g from
        (continuous_id.prodMk continuous_const).continuousAt)
  have hp : ContinuousAt p a :=
    (((A.chart j).continuousOn_toFun _ hja).continuousAt
      ((A.chart j).open_source.mem_nhds hja)).comp
        (f:=fun b : K=>(σ b).base y) (hBase a)
  have hL := abstractScalarIsometryJetContinuous A G σ hn hK τTime hτPos hτAll hAct a i j q (by rwa [hy])
  have hθ : ContinuousAt θ a := hp.prodMk hL
  let F := fun b : Vec (Fin n)×AbstractIsometryJetParameter n=>
    A.chart m (abstractActualVariableExponential A G j fallback 1 (b.2.1,b.2.2 (W b.1)))
  let z₁ : AbstractChartPhase n := (p a,L a w)
  let q₁ : (A.chart j).target := ⟨p a,(A.chart j).map_source hja⟩
  let u₁ := Classical.choice (abstractGaugeUnitNonempty (by omega : 1≤n) (abstractAtlasGauge A j q₁))
  have hLInj : Injective (L a) :=
    abstractIsometryCoordinateDerivativeInjective A (σ a) i j q.val
      q.property (by rwa [hy])
  have hLw : L a w≠0 := fun h=>hw (hLInj (by rw [h,map_zero]))
  have hz₁ : z₁∈abstractChartSlit A j := ⟨q₁.property,hLw⟩
  have hE₁ : abstractActualVariableExponential A G j fallback 1 z₁=(σ a).base x := by
    rw [show z₁=(q₁.val,L a w) from rfl,
      abstractActualVariableExponentialAgree A G j fallback q₁ u₁ 1 (L a w),←hExp]
    exact (abstractActualIsometryExponentialEquivariant A G (σ a) i j q (by rwa [hy]) u q₁
      (by
        change A.chart j ((σ a).base y)=
          A.chart j ((σ a).base ((A.chart i).symm q.val))
        rw [hy]) u₁ 1 w).symm
  have hF : ContDiffAt ℝ ∞ F (r₀,θ a) := by
    have hC := (abstractActualVariableExponentialSmooth A G j fallback 1 z₁ hz₁ m (by rwa [hE₁])).2
    have hbW : ContDiffAt ℝ ∞ (fun b : Vec (Fin n)×AbstractIsometryJetParameter n=>W b.1)
        (r₀,θ a) :=
      ContDiffAt.comp (g:=W)
        (f:=fun b : Vec (Fin n)×AbstractIsometryJetParameter n=>b.1)
        (r₀,θ a) hW contDiffAt_fst
    have hbP : ContDiffAt ℝ ∞ (fun b : Vec (Fin n)×AbstractIsometryJetParameter n=>b.2.1)
        (r₀,θ a) := contDiffAt_fst.comp (r₀,θ a) contDiffAt_snd
    have hbL : ContDiffAt ℝ ∞ (fun b : Vec (Fin n)×AbstractIsometryJetParameter n=>b.2.2)
        (r₀,θ a) := contDiffAt_snd.comp (r₀,θ a) contDiffAt_snd
    have hd : ContDiffAt ℝ ∞ (fun b : Vec (Fin n)×AbstractIsometryJetParameter n=>
        (b.2.1,b.2.2 (W b.1))) (r₀,θ a) :=
      hbP.prodMk (hbL.clm_apply hbW)
    have hOuter : ContDiffAt ℝ ∞ ((A.chart m)∘abstractActualVariableExponential A G j fallback 1) (p a,L a (W r₀)) := by
      simpa [z₁,hW0,θ] using hC
    exact ContDiffAt.comp
      (g := (A.chart m)∘abstractActualVariableExponential A G j fallback 1)
      (f := fun b : Vec (Fin n)×AbstractIsometryJetParameter n=>(b.2.1,b.2.2 (W b.1)))
      (r₀,θ a) hOuter hd
  have hθOn : ContinuousOn θ {g | (σ g).base y∈(A.chart j).source} := by
    intro g hg
    have hp' : ContinuousAt p g :=
      (((A.chart j).continuousOn_toFun _ hg).continuousAt
        ((A.chart j).open_source.mem_nhds hg)).comp
          (f:=fun b : K=>(σ b).base y) (hBase g)
    have hL' := abstractScalarIsometryJetContinuous A G σ hn hK τTime hτPos hτAll hAct g i j q (by rwa [hy])
    exact (hp'.prodMk hL').continuousWithinAt
  refine ⟨θ,hθ,hθOn,F,hF,?_⟩
  have hnear : ∀ᶠ r in nhds r₀,(q.val,r)∈e.target ∧
      (e.symm (q.val,r)).1=q.val ∧
      E (q.val,W r)=(A.chart l).symm r ∧ W r≠0 := by
    have ht : (q.val,r₀)∈e.target := by rw [←hE0];exact e.map_source heSrc
    have hEInv : e.symm (q.val,r₀)=z := by rw [←hE0,e.left_inv heSrc]
    have hECont : ContinuousAt (fun r=>e.symm (q.val,r)) r₀ := by
      rw [hE0] at hInv
      exact hInv.continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt
    have hNearSource : ContinuousAt E z :=
      (abstractActualVariableExponentialSmooth A G i fallback 1 z hz l
        (by change E z∈(A.chart l).source; rwa [hE])).1
    rw [←hEInv] at hNearSource
    have hCE : ContinuousAt (fun r : Vec (Fin n)=>E (e.symm (q.val,r))) r₀ :=
      hNearSource.comp (f:=fun r : Vec (Fin n)=>e.symm (q.val,r)) hECont
    have hSrcNear : ∀ᶠ r : Vec (Fin n) in nhds r₀,E (e.symm (q.val,r))∈(A.chart l).source := by
      apply hCE.eventually
      change (A.chart l).source∈nhds (E (e.symm (q.val,r₀)))
      rw [hEInv,hE]
      exact (A.chart l).open_source.mem_nhds hx
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually (e.open_target.mem_nhds ht),
      (A.chart l).open_target.mem_nhds ((A.chart l).map_source hx),
      hSrcNear,
      hW.continuousAt.eventually_ne (by rwa [hW0])] with r ht' hrt hsrc hw'
    have h := e.right_inv ht'
    rw [he] at h
    have hq : (e.symm (q.val,r)).1=q.val := congrArg Prod.fst h
    have hEq : E (e.symm (q.val,r))=(A.chart l).symm r :=
      (A.chart l).injOn hsrc ((A.chart l).map_target hrt) ((congrArg Prod.snd h).trans ((A.chart l).right_inv hrt).symm)
    have hPairs : (q.val,W r)=e.symm (q.val,r) := Prod.ext hq.symm rfl
    exact ⟨ht',hq,by rw [hPairs,hEq],hw'⟩
  have hGnear : ∀ᶠ g in nhds a,(σ g).base y∈(A.chart j).source :=
    (hBase a).eventually ((A.chart j).open_source.mem_nhds hja)
  have hGNearTarget : ∀ᶠ b : K×Vec (Fin n) in nhds (a,r₀),
      (σ b.1).base ((A.chart l).symm b.2)∈(A.chart m).source := by
    have hX : ContinuousAt (fun r=>(A.chart l).symm r) r₀ :=
      ((A.chart l).continuousOn_invFun _ ((A.chart l).map_source hx)).continuousAt
        ((A.chart l).open_target.mem_nhds ((A.chart l).map_source hx))
    have hXX : ContinuousAt (fun b : K×Vec (Fin n)=>(A.chart l).symm b.2) (a,r₀) :=
      hX.comp (f:=fun b : K×Vec (Fin n)=>b.2) continuous_snd.continuousAt
    have hInput : ContinuousAt (fun b : K×Vec (Fin n)=>(b.1,(A.chart l).symm b.2))
        (a,r₀) := continuous_fst.continuousAt.prodMk hXX
    have h : ContinuousAt (fun b : K×Vec (Fin n)=>(σ b.1).base ((A.chart l).symm b.2))
        (a,r₀) := hAct.continuousAt.comp hInput
    apply h.eventually
    change (A.chart m).source∈nhds ((σ a).base ((A.chart l).symm r₀))
    rw [(A.chart l).left_inv hx]
    exact (A.chart m).open_source.mem_nhds hma
  filter_upwards [continuous_snd.continuousAt.eventually hnear,continuous_fst.continuousAt.eventually hGnear,
    hGNearTarget] with b hb hg hm
  let qg : (A.chart j).target := ⟨p b.1,(A.chart j).map_source hg⟩
  let ug := Classical.choice (abstractGaugeUnitNonempty (by omega : 1≤n) (abstractAtlasGauge A j qg))
  have heq : abstractActualSignedExp A G i q u 1 (W b.2)=(A.chart l).symm b.2 := by
    rw [←abstractActualVariableExponentialAgree A G i fallback q u 1 (W b.2)]
    exact hb.2.2.1
  have h := abstractActualIsometryExponentialEquivariant A G (σ b.1) i j q (by rwa [hy]) u qg
    (by
      change A.chart j ((σ b.1).base y)=
        A.chart j ((σ b.1).base ((A.chart i).symm q.val))
      rw [hy]) ug 1 (W b.2)
  rw [heq,←abstractActualVariableExponentialAgree A G j fallback qg ug 1 (L b.1 (W b.2))] at h
  exact ⟨hm,congrArg (A.chart m) h⟩

end
end HomogeneousRanders
