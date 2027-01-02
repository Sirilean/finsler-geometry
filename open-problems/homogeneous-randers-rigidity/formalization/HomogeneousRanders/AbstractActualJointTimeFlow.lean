import HomogeneousRanders.AbstractActualZeroExponential

/-! True joint initial/time chart differentiability. Introduce
time speed as an extra constant coordinate in the actual local
autonomous ODE. Its fixed-time C¹ map, already constructed by
Picard variation, gives the desired joint C¹ map near zero
time. No interchange of independently differentiable
parameters is required. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))

theorem abstractActualJointTimeChartNearZero
    (i : I) (x : AbstractManifoldUnitState A)
    (hi : abstractUnitStateBase A x∈(A.chart i).source) :
    ∃ H : AbstractChartPhase n×ℝ→AbstractChartPhase n,
      ContDiffAt ℝ 1 H (abstractStatePhaseCoordinates A i x,0) ∧
      ∀ᶠ z : AbstractManifoldUnitState A×ℝ in nhds (x,0),
        abstractUnitStateBase A (G.flow z.2 z.1)∈(A.chart i).source ∧
        abstractStatePhaseCoordinates A i (G.flow z.2 z.1)=H (abstractStatePhaseCoordinates A i z.1,z.2) := by
  let p := abstractStatePhaseCoordinates A i x
  let f := abstractChartPhaseField A i
  let V : Set (AbstractChartPhase n×ℝ) := abstractChartSlit A i ×ˢ univ
  let F := fun z : AbstractChartPhase n×ℝ=>(z.2 • f z.1,(0:ℝ))
  have hV : IsOpen V := (abstractChartSlitOpen A i).prod isOpen_univ
  have hp : (p,(0:ℝ))∈V := ⟨abstractUnitStateSlit A i x hi,mem_univ _⟩
  have hF : ContDiffAt ℝ 1 F (p,0) :=
    (contDiffAt_snd.smul (((abstractChartPhaseFieldSmooth A i p hp.1).of_le (by simp : (1:WithTop ℕ∞)≤∞)).comp (p,(0:ℝ)) contDiffAt_fst)).prodMk
      contDiffAt_const
  obtain ⟨r,hr,ε,hε,Φ,h0,hODE,hStay,hVar⟩ :=
    abstractLocalC1ODEFlowInsideOpen F (p,(0:ℝ)) hF V hV hp
  let d := ε/2
  have hd : 0<d := by positivity
  have hdε : d∈Icc 0 ε := ⟨hd.le,by unfold d;linarith⟩
  obtain ⟨J,hJ0,hJD,hJF,hC⟩ := hVar d hdε
  let H := fun z : AbstractChartPhase n×ℝ=>(Φ (z.1,z.2/d) d).1
  have hHC : ContDiffAt ℝ 1 H (p,0) := by
    have h := hC.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
    have hscale : ContDiffAt ℝ 1 (fun z : AbstractChartPhase n×ℝ=>(z.1,z.2/d)) (p,0) := by fun_prop
    have h' : ContDiffAt ℝ 1 (fun x=>Φ x d) (p,(0:ℝ)/d) := by rw [zero_div];exact h
    exact (h'.comp (f:=fun z:AbstractChartPhase n×ℝ=>(z.1,z.2/d)) (p,0) hscale).fst
  refine ⟨H,hHC,?_⟩
  have hbase : ∀ᶠ z : AbstractManifoldUnitState A×ℝ in nhds (x,0),
      abstractUnitStateBase A z.1∈(A.chart i).source := by
    exact ((abstractUnitStateBaseContinuous A).comp continuous_fst).continuousAt.eventually
      ((A.chart i).open_source.mem_nhds hi)
  have hsmall : ∀ᶠ z : AbstractManifoldUnitState A×ℝ in nhds (x,0),
      (abstractStatePhaseCoordinates A i z.1,z.2/d)∈Metric.ball (p,(0:ℝ)) r := by
    have he1 : ContinuousAt (fun z:AbstractManifoldUnitState A×ℝ=>abstractStatePhaseCoordinates A i z.1) (x,(0:ℝ)) := ContinuousAt.comp (g:=abstractStatePhaseCoordinates A i) (f:=Prod.fst) (abstractStatePhaseCoordinatesContinuousAt A i x hi) continuous_fst.continuousAt
    have he2 : ContinuousAt (fun z:AbstractManifoldUnitState A×ℝ=>z.2/d) (x,(0:ℝ)) := continuous_snd.continuousAt.div_const d
    have he := he1.prodMk he2
    exact he.eventually (show Metric.ball (p,(0:ℝ)) r∈𝓝 (abstractStatePhaseCoordinates A i x,(0:ℝ)/d) by rw [zero_div];exact Metric.ball_mem_nhds _ hr)
  filter_upwards [hbase,hsmall] with z hz hzBall
  let b := z.2/d
  let y := abstractStatePhaseCoordinates A i z.1
  let ψ := Φ (y,b)
  have hsnd : ∀ t∈Icc (-ε) ε,(ψ t).2=b := by
    intro t ht
    have hD : ∀ s∈Icc (-ε) ε,HasDerivAt (fun r=>(ψ r).2) 0 s :=
      fun s hs=>(hODE _ hzBall s hs).snd
    have hconst := (convex_Icc (-ε) ε).norm_image_sub_le_of_norm_fderiv_le
      (fun s hs=>(hD s hs).differentiableAt)
      (fun s hs=>by rw [(hD s hs).hasFDerivAt.fderiv])
      (show (0:ℝ)∈Icc (-ε) ε from by constructor <;> linarith) ht
    have he : (ψ t).2=(ψ 0).2 := by
      have h : ‖(ψ t).2-(ψ 0).2‖≤0 := by simpa using hconst
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
    exact he.trans (congrArg Prod.snd (h0 _ hzBall))
  have hfirst : ∀ t∈Icc (-ε) ε,
      HasDerivAt (fun s=>(ψ s).1) (b • f (ψ t).1) t := by
    intro t ht
    rw [←hsnd t ht]
    exact (hODE _ hzBall t ht).fst
  have hS : ∀ t∈Icc (-ε) ε,(ψ t).1∈abstractChartSlit A i :=
    fun t ht=>(hStay _ hzBall t ht).1
  by_cases hb : b=0
  · have hz2 : z.2=0 := (div_eq_zero_iff.mp hb).resolve_right hd.ne'
    have hconst : (ψ d).1=y := by
      have hD : ∀ s∈Icc (-ε) ε,HasDerivAt (fun r=>(ψ r).1) 0 s := by
        intro s hs;simpa [hb] using hfirst s hs
      have h := radialCurveIncrementBound (fun s=>(ψ s).1) (fun _=>0) 0 d 0 hd.le
        (fun s hs=>hD s ⟨by linarith [hs.1],hs.2.trans hdε.2⟩) (fun _ _=>by simp)
      have he := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa using h) (norm_nonneg _)))
      exact he.trans (congrArg Prod.fst (h0 _ hzBall))
    refine ⟨by rw [hz2,G.initial];exact hz,?_⟩
    exact (congrArg (fun s=>abstractStatePhaseCoordinates A i (G.flow s z.1)) hz2).trans (by rw [G.initial];exact hconst.symm)
  · let D := |b| *ε
    have hD : 0<D := mul_pos (abs_pos.mpr hb) hε
    let χ := fun s : ℝ=>(ψ (s/b)).1
    have htime : ∀ s∈Icc (-D) D,s/b∈Icc (-ε) ε := by
      intro s hs
      apply abs_le.mp
      rw [abs_div,div_le_iff₀ (abs_pos.mpr hb)]
      exact (abs_le.mpr hs).trans_eq (mul_comm _ _)
    have hχ : ∀ s∈Icc (-D) D,HasDerivAt χ (f (χ s)) s := by
      intro s hs
      have hh := (hfirst (s/b) (htime s hs)).scomp s
        ((hasDerivAt_id s).div_const b)
      simpa [χ,smul_smul,hb] using hh
    have hχ0 : χ 0=abstractStatePhaseCoordinates A i z.1 := by unfold χ;rw [zero_div];exact congrArg Prod.fst (h0 _ hzBall)
    have ht : z.2∈Ioo (-D) D := by
      have h : z.2=b*d := by dsimp [b];field_simp
      apply abs_lt.mp
      rw [h,abs_mul,abs_of_pos hd]
      exact mul_lt_mul_of_pos_left (by dsimp [d];linarith) (abs_pos.mpr hb)
    have h := abstractActualFlowLocalODEIdentification A G i D hD χ hχ
      (fun s hs=>hS _ (htime s hs)) z.1 hz hχ0 z.2 ht
    refine ⟨h.1,?_⟩
    rw [h.2]
    change (ψ (z.2/b)).1=(ψ d).1
    have he : z.2/b=d := by
      apply (div_eq_iff hb).mpr
      unfold b
      field_simp
    rw [he]

theorem abstractActualJointTimeChart
    (s : ℝ) (x : AbstractManifoldUnitState A) (i j : I)
    (hi : abstractUnitStateBase A x∈(A.chart i).source)
    (hj : abstractUnitStateBase A (G.flow s x)∈(A.chart j).source) :
    ∃ H : AbstractChartPhase n×ℝ→AbstractChartPhase n,
      ContDiffAt ℝ 1 H (abstractStatePhaseCoordinates A i x,s) ∧
      ∀ᶠ z : AbstractManifoldUnitState A×ℝ in nhds (x,s),
        abstractUnitStateBase A (G.flow z.2 z.1)∈(A.chart j).source ∧
        abstractStatePhaseCoordinates A j (G.flow z.2 z.1)=H (abstractStatePhaseCoordinates A i z.1,z.2) := by
  let y := G.flow s x
  have h := abstractActualFlowGlobalC1 A G s x
  obtain ⟨F,hF,hFactual⟩ := h.2 i j hi hj
  obtain ⟨K,hK,hKactual⟩ := abstractActualJointTimeChartNearZero A G j y hj
  let H := fun z : AbstractChartPhase n×ℝ=>K (F z.1,z.2-s)
  have he : F (abstractStatePhaseCoordinates A i x)=abstractStatePhaseCoordinates A j y := hFactual.eq_of_nhds.symm
  have hH : ContDiffAt ℝ 1 H (abstractStatePhaseCoordinates A i x,s) := by
    have hmap : ContDiffAt ℝ 1 (fun z : AbstractChartPhase n×ℝ=>(F z.1,z.2-s))
        (abstractStatePhaseCoordinates A i x,s) :=
      (hF.comp (abstractStatePhaseCoordinates A i x,s) contDiffAt_fst).prodMk (contDiffAt_snd.sub contDiffAt_const)
    exact (by simpa [he] using hK : ContDiffAt ℝ 1 K ((F (abstractStatePhaseCoordinates A i x)),s-s)).comp (f:=fun z:AbstractChartPhase n×ℝ=>(F z.1,z.2-s)) (abstractStatePhaseCoordinates A i x,s) hmap
  refine ⟨H,hH,?_⟩
  have hmap : ContinuousAt (fun z : AbstractManifoldUnitState A×ℝ=>(G.flow s z.1,z.2-s)) (x,s) :=
    (h.1.comp continuous_fst.continuousAt).prodMk (continuous_snd.continuousAt.sub continuous_const.continuousAt)
  have hnear := hmap.eventually (show ∀ᶠ z : AbstractManifoldUnitState A×ℝ in nhds (G.flow s x,s-s), abstractUnitStateBase A (G.flow z.2 z.1)∈(A.chart j).source ∧ abstractStatePhaseCoordinates A j (G.flow z.2 z.1)=K (abstractStatePhaseCoordinates A j z.1,z.2) by rw [sub_self];exact hKactual)
  filter_upwards [hnear,continuous_fst.continuousAt.eventually hFactual] with z hz hFz
  have heq : G.flow (z.2-s) (G.flow s z.1)=G.flow z.2 z.1 := by rw [←G.groupLaw,sub_add_cancel]
  rw [heq,hFz] at hz
  exact hz

end
end HomogeneousRanders
