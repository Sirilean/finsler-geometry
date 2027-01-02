import HomogeneousRanders.AbstractActualMatrixHaarKernel
import HomogeneousRanders.AbstractActualWeightedAverageInverse

/-! A local finite-dimensional jet formula for a continuous
group action yields a genuine smooth averaged spatial chart.
The kernel is supported in a sufficiently small identity
neighborhood, where the local spatial derivative is close
to identity. Its orbit is smooth in any smooth matrix
parameter, so the actual original orbit chart is smooth by
the averaged chart inverse. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology MeasureTheory
open MeasureTheory.Measure (IsOpenPosMeasure)
open scoped ContDiff
universe u v k
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  {K : Type k} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  [MulAction K M] [ContinuousSMul K M]
  (μ : Measure K) [IsFiniteMeasure μ] [IsOpenPosMeasure μ] [μ.IsMulLeftInvariant]
variable {H : Type} [NormedRing H] [NormedAlgebra ℝ H] [FiniteDimensional ℝ H] [CompleteSpace H]
  (φ : K→* Hˣ) (hφ : Continuous φ) (hFaith : Injective φ)
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J] [CompleteSpace J]

set_option linter.unusedSectionVars false in
include μ hφ hFaith in
theorem abstractActualLocalHaarOrbitChartSmooth
    (i : I) (x : M) (hx : x∈(A.chart i).source)
    (θ : K→J) (U : Set K) (hU : IsOpen U) (hU1 : (1:K)∈U)
    (hθ : ContinuousOn θ U)
    (F : Vec (Fin n)×J→Vec (Fin n)) (hF : ContDiffAt ℝ ∞ F (A.chart i x,θ 1))
    (hFormula : ∀ᶠ p : K×Vec (Fin n) in nhds (1,A.chart i x),
      p.1⁻¹ • (A.chart i).symm p.2∈(A.chart i).source ∧
      A.chart i (p.1⁻¹ • (A.chart i).symm p.2)=F (p.2,θ p.1))
    (g : Vec (Fin n)→K) (hg0 : g 0=1) (hgC : ContinuousAt g 0)
    (hgS : ContDiffAt ℝ ∞ (fun r=>(φ (g r)).val) 0) :
    ContDiffAt ℝ ∞ (fun r=>A.chart i (g r • x)) 0 := by
  classical
  apply contDiffAt_infty.mpr
  intro k
  let m : WithTop ℕ∞ := (k:WithTop ℕ∞)+1
  have hm : 1 ≤ m := by unfold m; simp
  let E := Vec (Fin n)
  let q := A.chart i x
  obtain ⟨a,ha,hagerm⟩ := abstractActualChartGlobalContinuousExtension A i x hx
  obtain ⟨Θ,hΘ,V,hVo,hV1,hVU,hΘeq⟩ := abstractActualJetParameterCutoff φ hφ hFaith θ U hU hU1 hθ
  have hΘ1 : Θ 1=θ 1 := hΘeq 1 hV1
  obtain ⟨F₀,hF₀,hEqF⟩ := compactFiniteOrderRepresentative (k+2) F (q,θ 1) hF
  have hFOrder : (1:WithTop ℕ∞) ≤ (↑(k+2:ℕ):WithTop ℕ∞) := by
    exact_mod_cast (show (1:ℕ) ≤ k+2 by omega)
  have hF1 : ContDiff ℝ 1 F₀ := hF₀.of_le hFOrder
  have hMap : ContinuousAt (fun p : K×E=>(p.2,Θ p.1)) (1,q) := by
    have hsnd : ContinuousAt (fun p : K×E=>p.2) (1,q) := continuous_snd.continuousAt
    have hfst : ContinuousAt (fun p : K×E=>Θ p.1) (1,q) :=
      ContinuousAt.comp (f:=fun p : K×E=>p.1) (g:=Θ)
        hΘ.continuousAt continuous_fst.continuousAt
    exact hsnd.prodMk hfst
  have hNear : ∀ᶠ p : K×E in nhds (1,q),
      F₀ (p.2,Θ p.1)=a (p.1⁻¹ • (A.chart i).symm p.2) := by
    have hAmap : ContinuousAt (fun p : K×E=>p.1⁻¹ • (A.chart i).symm p.2) (1,q) := by
      have hq : q∈(A.chart i).target := (A.chart i).map_source hx
      have hInv : ContinuousAt (fun r : E=>(A.chart i).symm r) q :=
        ((A.chart i).continuousOn_invFun q hq).continuousAt
          ((A.chart i).open_target.mem_nhds hq)
      have hInvP : ContinuousAt (fun p : K×E=>(A.chart i).symm p.2) (1,q) :=
        ContinuousAt.comp (f:=fun p : K×E=>p.2)
          (g:=fun r : E=>(A.chart i).symm r) hInv continuous_snd.continuousAt
      have hInvK : ContinuousAt (fun p : K×E=>p.1⁻¹) (1,q) :=
        continuous_fst.continuousAt.inv
      exact hInvK.smul hInvP
    filter_upwards [hFormula,continuous_fst.continuousAt.eventually (hVo.mem_nhds hV1),
      hMap.eventually (by change ∀ᶠ w in nhds (q,Θ 1), F₀ w = F w; rw [hΘ1];exact hEqF),
      hAmap.eventually (by simpa [q,(A.chart i).left_inv hx] using hagerm)] with p hp hv hb ha'
    rw [show F₀ (p.2,Θ p.1)=F (p.2,Θ p.1) from hb,hΘeq _ hv,←hp.2]
    exact ha'.symm
  obtain ⟨U₁,hU₁,W,hW,hUW⟩ := mem_nhds_prod_iff.mp hNear
  have hIdNear : (fun r : E=>F₀ (r,Θ 1))=ᶠ[nhds q] id := by
    have hmap : Continuous (fun r : E=>((1:K),r)) := continuous_const.prodMk continuous_id
    have h' : ∀ᶠ r : E in nhds q,F₀ (r,Θ 1)=a ((1:K)⁻¹ • (A.chart i).symm r) :=
      hmap.continuousAt.eventually hNear
    have h'': ∀ᶠ r in nhds q,a ((A.chart i).symm r)=r := by
      have hq : q∈(A.chart i).target := (A.chart i).map_source hx
      have hC : ContinuousAt (fun r : E=>(A.chart i).symm r) q :=
        ((A.chart i).continuousOn_invFun q hq).continuousAt
          ((A.chart i).open_target.mem_nhds hq)
      filter_upwards [hC.eventually (by simpa [q,(A.chart i).left_inv hx] using hagerm),
        (A.chart i).open_target.mem_nhds hq] with r hr ht
      exact hr.trans ((A.chart i).right_inv ht)
    filter_upwards [h',h''] with r hr ha'
    have hr' : F₀ (r,Θ 1)=a ((A.chart i).symm r) := by simpa using hr
    exact hr'.trans ha'
  let D := fun k : K=>fderiv ℝ (fun r : E=>F₀ (r,Θ k)) q
  have hD : Continuous D := by
    have he : D=(fun k=>(fderiv ℝ F₀ (q,Θ k)).comp (ContinuousLinearMap.inl ℝ E J)) := by
      funext k
      have hmap : HasFDerivAt (fun r : E=>(r,Θ k)) (ContinuousLinearMap.inl ℝ E J) q :=
        (hasFDerivAt_id q).prodMk (hasFDerivAt_const (Θ k) q)
      exact ((hF1.differentiable le_rfl (q,Θ k)).hasFDerivAt.comp q hmap).fderiv
    rw [he]
    exact ((hF1.continuous_fderiv le_rfl).comp (continuous_const.prodMk hΘ)).clm_comp continuous_const
  have hD1 : D 1=ContinuousLinearMap.id ℝ E := by unfold D;rw [hIdNear.fderiv_eq,fderiv_id]
  have hDNear : ∀ᶠ k in nhds (1:K),‖D k-ContinuousLinearMap.id ℝ E‖<1/2 := by
    have h := hD.continuousAt.eventually (Metric.ball_mem_nhds (D 1) (by norm_num : 0<(1:ℝ)/2))
    simpa [hD1,Metric.mem_ball,dist_eq_norm] using h
  obtain ⟨U₂,hU₂,hU₂o,hU₂1⟩ := mem_nhds_iff.mp (inter_mem hU₁ hDNear)
  obtain ⟨κ,hκ,hκpos,hκsupp,hκmass⟩ := abstractActualNormalizedMatrixHaarKernel μ φ hφ hFaith U₂ hU₂o hU₂1
  let Ξ := fun k : K=>((φ k).val,Θ k)
  have hΞ : Continuous Ξ := (Units.continuous_val.comp hφ).prodMk hΘ
  letI : MeasurableSpace (H×J) := borel _
  letI : BorelSpace (H×J) := ⟨rfl⟩
  let C := range Ξ
  let ν := Measure.map Ξ μ
  have hC : IsCompact C := isCompact_range hΞ
  have hν : ν.restrict C=ν := by
    unfold ν
    rw [Measure.restrict_map_of_aemeasurable hΞ.measurable.aemeasurable hC.isClosed.measurableSet,
      show Ξ ⁻¹' C=univ from by ext k;simp [C],Measure.restrict_univ]
  have hνC : ν C≠⊤ := by
    unfold ν
    rw [Measure.map_apply hΞ.measurable hC.isClosed.measurableSet,
      show Ξ ⁻¹' C=univ from by ext k;simp [C]]
    exact measure_ne_top μ univ
  let T := fun p : E×(H×J)=>F₀ (p.1,p.2.2)
  let κ' : H×J → ℝ := κ ∘ Prod.fst
  have hT : ContDiff ℝ ((↑(k+2:ℕ)):WithTop ℕ∞) T := by
    have hmap : ContDiff ℝ ((↑(k+2:ℕ)):WithTop ℕ∞)
        (fun p : E×(H×J)=>(p.1,p.2.2)) :=
      contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
    exact hF₀.comp hmap
  have hκ' : ContDiff ℝ ∞ κ' := hκ.comp contDiff_fst
  have hMass : (∫ t in C,κ' t ∂ν)=1 := by
    rw [hν,integral_map hΞ.measurable.aemeasurable hκ'.continuous.aestronglyMeasurable]
    exact hκmass
  have hClose : ∀ b∈C,κ' b≠0→‖fderiv ℝ (fun r : E=>T (r,b)) q-ContinuousLinearMap.id ℝ E‖≤1/2 := by
    intro b hb hκb
    obtain ⟨k,rfl⟩ := hb
    have hk : k∈U₂ := by by_contra h;exact hκb (hκsupp k h)
    exact (hU₂ hk).2.le
  let TT := fun p : E×(H×J) => κ' p.2 • T p
  have hTT : ContDiff ℝ ((↑(k+2:ℕ)):WithTop ℕ∞) TT :=
    ((contDiff_infty.mp hκ' (k+2)).comp contDiff_snd).smul hT
  have hAvg : ContDiff ℝ m (fun r:E => ∫ b in C, κ' b • T (r,b) ∂ν) := by
    have ha := actualCompactParametricIntegral_order (k:=k+1) ν C hC hνC TT
      (by simpa only [Nat.cast_succ] using hTT)
    simpa only [m,TT,Nat.cast_succ] using ha
  obtain ⟨e,heSrc,he,hInv⟩ := weightedFiniteOrderInverse m hm ν C hC hνC T
    (hT.of_le hFOrder) κ' hκ' (fun b=>hκpos b.1) hAvg hMass q hClose
  let avg := abstractActualHaarSpatialAverage μ φ κ a
  have hAvg : (fun r : E=>avg ((A.chart i).symm r))=ᶠ[nhds q] e := by
    filter_upwards [hW] with r hr
    rw [he]
    change (∫ k : K,κ (φ k).val • a (k⁻¹ • (A.chart i).symm r) ∂μ)=
      ∫ b : H×J,κ' b • T (r,b) ∂(ν.restrict C)
    rw [hν]
    have hIntegrand : Continuous (fun b : H×J=>κ' b • T (r,b)) := by
      have hmap : Continuous (fun b : H×J=>(r,b)) := continuous_const.prodMk continuous_id
      exact hκ'.continuous.smul (hT.continuous.comp hmap)
    have hMapIntegral : (∫ b : H×J,κ' b • T (r,b) ∂ν)=
        ∫ k : K,κ' (Ξ k) • T (r,Ξ k) ∂μ := by
      unfold ν
      exact integral_map hΞ.measurable.aemeasurable hIntegrand.aestronglyMeasurable
    rw [hMapIntegral]
    apply integral_congr_ae
    exact Eventually.of_forall (fun k=>by
      change κ (φ k).val • a (k⁻¹ • (A.chart i).symm r)=
        κ (φ k).val • F₀ (r,Θ k)
      by_cases hk : k∈U₂
      · have hEq : F₀ (r,Θ k)=a (k⁻¹ • (A.chart i).symm r) :=
          hUW (show (k,r)∈U₁ ×ˢ W from ⟨(hU₂ hk).1,hr⟩)
        rw [hEq]
      · simp only [hκsupp k hk,zero_smul])
  let orbit := fun r : E=>avg (g r • x)
  have hOrbit : ContDiffAt ℝ ∞ orbit 0 := abstractActualHaarOrbitParameterSmooth μ φ hφ κ hκ a ha x g 0 hgS
  have hAction : ContinuousAt (fun r : E=>g r • x) 0 := hgC.smul continuousAt_const
  have hAction0 : g 0 • x=x := by rw [hg0,one_smul]
  have hActNear : (A.chart i).source ∈ nhds (g 0 • x) := by
    rw [hAction0]
    exact (A.chart i).open_source.mem_nhds hx
  have hSource : ∀ᶠ r in nhds (0:E),g r • x∈(A.chart i).source :=
    hAction.eventually hActNear
  let c := fun r : E=>A.chart i (g r • x)
  have hC0 : c 0=q := by simp [c,hg0,q]
  have hc : ContinuousAt c 0 := by
    have hChart : ContinuousAt (A.chart i) (g 0 • x) := by
      rw [hAction0]
      exact ((A.chart i).continuousOn_toFun x hx).continuousAt
        ((A.chart i).open_source.mem_nhds hx)
    exact ContinuousAt.comp (f:=fun r : E=>g r • x) (g:=A.chart i) hChart hAction
  have heq : orbit=ᶠ[nhds 0](fun r=>e (c r)) := by
    filter_upwards [hc.eventually (by rw [hC0];exact hAvg),hSource] with r hr hs
    have hr' : avg ((A.chart i).symm (A.chart i (g r • x)))=e (A.chart i (g r • x)) := hr
    rw [(A.chart i).left_inv hs] at hr'
    exact hr'
  have h0 : orbit 0=e q := by have h:=heq.eq_of_nhds; rwa [hC0] at h
  have hComp : ContDiffAt ℝ k (e.symm∘orbit) 0 := by
    rw [←h0] at hInv
    exact (hInv.of_le (by unfold m; simp)).comp 0 (contDiffAt_infty.mp hOrbit k)
  apply hComp.congr_of_eventuallyEq
  filter_upwards [heq,hc.eventually (by rw [hC0];exact e.open_source.mem_nhds heSrc)] with r hr hs
  change c r=e.symm (orbit r)
  rw [hr,e.left_inv hs]

end
end HomogeneousRanders
