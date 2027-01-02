import HomogeneousRanders.AbstractActualCommonFirstTime
import HomogeneousRanders.AbstractActualAngularTimeEndpoint

/-! For a genuine variable scalar curvature common first time,
the actual fixed-time angular endpoint differential vanishes on all
true punctured tangent directions. Connectedness gives one endpoint. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))
  (i : I) (q : (A.chart i).target)
  (u₀ : AbstractGaugeUnit (abstractAtlasGauge A i q)) (T : ℝ)

theorem abstractActualScalarAngularTimeEndpointDerivativeZero
    (hn : 2≤n) (hK : AbstractAtlasScalarFlag A) (w : Vec (Fin n)) (hw : w≠0)
    (hT : AbstractAtlasConjugateAt A (fun r=>G.flow r (abstractActualRadialInitial A i q u₀ w)) T)
    (j : I) (hj : abstractActualAngularTimeEndpoint A G i q u₀ T w∈(A.chart j).source) :
    fderiv ℝ ((A.chart j)∘abstractActualAngularTimeEndpoint A G i q u₀ T) w=0 := by
  let E : Vec (Fin n) → M := abstractActualAngularTimeEndpoint A G i q u₀ T
  let f : Vec (Fin n) → AbstractManifoldUnitState A := abstractActualRadialInitial A i q u₀
  have hE : DifferentiableAt ℝ ((A.chart j) ∘ E) w :=
    (abstractActualAngularTimeEndpointChartC1 A G i q u₀ T w hw j hj).differentiableAt_one
  apply ContinuousLinearMap.ext
  intro b
  let l : ℝ → Vec (Fin n) := fun s => w + s • b
  let c : ℝ → AbstractManifoldUnitState A := f ∘ l
  have hline : HasDerivAt l b 0 := affineHasDerivAt w b 0
  have h0 : l 0 = w := by simp [l]
  have hc0 : c 0 = f w := congrArg f h0
  have hc : AbstractSmoothInitialFamily A c := by
    have hf : ContinuousAt f (l 0) := by
      rw [h0]
      exact abstractActualRadialInitialContinuousAt A i q u₀ w hw
    have hfc : ContinuousAt (f ∘ l) 0 := hf.comp hline.continuousAt
    refine ⟨hfc, ?_⟩
    intro k hk
    have hk' : (A.chart i).symm q.val∈(A.chart k).source := by
      rw [hc0] at hk
      change abstractUnitStateBase A (abstractActualRadialInitial A i q u₀ w) ∈ _ at hk
      rw [abstractActualRadialInitialBase A i q u₀] at hk
      exact hk
    have h : ContDiffAt ℝ 1 (abstractStatePhaseCoordinates A k ∘ f) (l 0) := by
      rw [h0]
      exact (abstractActualRadialInitialSmoothChart A i q u₀ w hw k hk').of_le
        (by simp : (1 : WithTop ℕ∞) ≤ ∞)
    have hl : ContDiffAt ℝ 1 l 0 := by
      change ContDiffAt ℝ 1 (fun s : ℝ => w + s • b) 0
      fun_prop
    have hh : ContDiffAt ℝ 1 ((abstractStatePhaseCoordinates A k ∘ f) ∘ l) 0 :=
      h.comp 0 hl
    simpa only [c, Function.comp_def] using hh
  have hb : ∀ᶠ s in nhds 0,abstractUnitStateBase A (c s)=abstractUnitStateBase A (c 0) :=
    Eventually.of_forall (fun s=>by
      change abstractUnitStateBase A (abstractActualRadialInitial A i q u₀ (l s)) =
        abstractUnitStateBase A (abstractActualRadialInitial A i q u₀ (l 0))
      rw [abstractActualRadialInitialBase,abstractActualRadialInitialBase])
  obtain ⟨hJ,hzero⟩ := abstractActualFixedBaseNormalJacobi A G c hc hb
  have hj0 : abstractUnitStateBase A (G.flow T (c 0))∈(A.chart j).source := by
    rw [hc0]
    exact hj
  obtain ⟨k,hk⟩ := A.cover (abstractUnitStateBase A (G.flow 0 (c 0)))
  have hT' : AbstractAtlasConjugateAt A (fun r=>G.flow r (c 0)) T := by
    rw [hc0]
    exact hT
  obtain ⟨F,fp,g,gp,hf0,hfp0,hg0,hgp0,hf,hfp,hg,hgp,hW,hIff⟩ :=
    abstractActualScalarConjugateIff A G hn hK (c 0)
  let κ := fun r=>abstractActualStateScalar A (G.flow r (c 0))
  have hκ := abstractActualScalarAlongCompleteFlow A G hn hK (c 0)
  have hgt := (hIff T).mp hT'
  have hG := abstractScalarJacobiZeroGramExpansion A (fun t=>G.flow t (c 0))
    (abstractActualInitialJacobi A G c) (abstractAtlasCompleteFlowGlobalGeodesic A G (c 0)) hJ κ
    F fp g gp hκ hf0 hfp0 hg0 hgp0 hf hfp hg hgp hW hzero k hk T
  let γ : ℝ → AbstractManifoldUnitState A := fun t => G.flow t (c 0)
  let J : ℝ → AbstractManifoldTangent A := abstractActualInitialJacobi A G c
  have hGram : abstractScalarJacobiGram A γ J T = 0 := by
    have hExp : abstractScalarJacobiGram A γ J T =
        g T ^ 2 * abstractNormalJacobiInitialDerivativeGram A γ J k := hG.1
    rw [hExp,hgt,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_mul]
  have hGram' : abstractAtlasGram A (γ T) (J T) (J T) = 0 := by
    simpa only [abstractScalarJacobiGram] using hGram
  have hJπ : abstractNormalJacobiZeroAt A γ J T :=
    (abstractNormalJacobiGramZeroIff A γ J hJ T).mp hGram' 
  have hd : HasDerivAt (fun s => (abstractStatePhaseCoordinates A j (G.flow T (c s))).1)
      (abstractActualInitialVariationPhase A G c j T).1 0 :=
    (abstractActualInitialVariationHasDerivAt A G c hc j T hj0).fst
  have hD0 : (abstractActualInitialVariationPhase A G c j T).1=0 := by
    rw [←abstractActualInitialJacobiCoordinate A G c hc j T hj0]
    exact hJπ j hj0
  rw [hD0] at hd
  have hED : HasFDerivAt ((A.chart j) ∘ E) (fderiv ℝ ((A.chart j) ∘ E) (l 0)) (l 0) := by
    rw [h0]
    exact hE.hasFDerivAt
  have hchain := hED.comp_hasDerivAt 0 hline
  have hEq : ((A.chart j) ∘ E) ∘ l =
      (fun s => (abstractStatePhaseCoordinates A j (G.flow T (c s))).1) := rfl
  have hchain' : HasDerivAt (fun s => (abstractStatePhaseCoordinates A j (G.flow T (c s))).1)
      ((fderiv ℝ ((A.chart j) ∘ E) w) b) 0 := by
    simpa only [hEq, h0] using hchain
  simpa only [ContinuousLinearMap.zero_apply] using hchain'.unique hd

theorem abstractActualScalarAngularTimeEndpointCommon
    (hn : 2≤n) (hK : AbstractAtlasScalarFlag A)
    (hT : ∀ w : Vec (Fin n),w≠0→AbstractAtlasConjugateAt A
      (fun r=>G.flow r (abstractActualRadialInitial A i q u₀ w)) T) :
    ∃ x : M,∀ w,w≠0→abstractActualAngularTimeEndpoint A G i q u₀ T w=x := by
  let E := abstractActualAngularTimeEndpoint A G i q u₀ T
  let K := ({0}:Set (Vec (Fin n)))ᶜ
  letI : PathConnectedSpace K := abstractPuncturedTangentPathConnected hn
  let v := u₀.val
  have hv : v≠0 := by intro h;have hh:=u₀.property;rw [show u₀.val=0 from h,(abstractAtlasGauge A i q).zeroN] at hh;norm_num at hh
  let S : Set K := {w | E w.val=E v}
  have hEc : Continuous (K.restrict E) := continuous_iff_continuousAt.mpr (fun w=>
    (abstractActualAngularTimeEndpointContinuousAt A G i q u₀ T w.val w.property).comp continuous_subtype_val.continuousAt)
  have hSc : IsClosed S := isClosed_eq hEc continuous_const
  have hSo : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    obtain ⟨j,hj⟩ := A.cover (E w.val)
    have hN : E ⁻¹' (A.chart j).source ∩ K∈nhds w.val :=
      inter_mem ((abstractActualAngularTimeEndpointContinuousAt A G i q u₀ T w.val w.property).eventually
        ((A.chart j).open_source.mem_nhds hj)) (isClosed_singleton.isOpen_compl.mem_nhds w.property)
    obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hN
    have hd : ∀ z∈Metric.ball w.val r,DifferentiableAt ℝ ((A.chart j)∘E) z :=
      fun z hz=>(abstractActualAngularTimeEndpointChartC1 A G i q u₀ T z (hsub hz).2 j (hsub hz).1).differentiableAt_one
    have hD : ∀ z∈Metric.ball w.val r,‖fderiv ℝ ((A.chart j)∘E) z‖≤(0:ℝ) := by
      intro z hz
      rw [abstractActualScalarAngularTimeEndpointDerivativeZero A G i q u₀ T hn hK z (hsub hz).2 (hT z (hsub hz).2) j (hsub hz).1]
      simp
    filter_upwards [continuous_subtype_val.continuousAt.eventually (Metric.ball_mem_nhds w.val hr)] with z hz
    have h := (convex_ball w.val r).norm_image_sub_le_of_norm_fderiv_le hd hD (Metric.mem_ball_self hr) hz
    have he : (A.chart j) (E z.val)=(A.chart j) (E w.val) := by
      have hh : ‖(A.chart j) (E z.val)-(A.chart j) (E w.val)‖≤0 := by simpa using h
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))
    exact ((A.chart j).injOn (hsub hz).1 hj he).trans hw
  have hS : S=univ := IsClopen.eq_univ ⟨hSc,hSo⟩ ⟨⟨v,hv⟩,rfl⟩
  refine ⟨E v,?_⟩
  intro w hw
  have hm : (⟨w,hw⟩ : K)∈S := by rw [hS];trivial
  exact hm

theorem abstractActualScalarRadialFirstTimeAndEndpoint
    (hn : 3≤n) (hK : AbstractAtlasScalarFlag A)
    (hT : AbstractAtlasFirstConjugateAt A
      (fun r=>G.flow r (abstractChartUnitState A i q u₀)) T) :
    ∃ y : M,∀ w : Vec (Fin n),w≠0→
      AbstractAtlasFirstConjugateAt A (fun r=>G.flow r (abstractActualRadialInitial A i q u₀ w)) T ∧
      abstractActualAngularTimeEndpoint A G i q u₀ T w=y := by
  let fallback := abstractChartUnitState A i q u₀
  have hu₀ : u₀.val≠0 := by
    intro he
    have h := u₀.property
    rw [show u₀.val=0 from he,(abstractAtlasGauge A i q).zeroN] at h
    norm_num at h
  have hnorm : ∀ u : AbstractGaugeUnit (abstractAtlasGauge A i q),
      abstractActualVariableNormalizedState A i fallback (q.val,u.val)=abstractChartUnitState A i q u := by
    intro u
    have hu : u.val≠0 := by
      intro he
      have h := u.property
      rw [show u.val=0 from he,(abstractAtlasGauge A i q).zeroN] at h
      norm_num at h
    unfold abstractActualVariableNormalizedState
    rw [dif_pos (show (q.val,u.val)∈abstractChartSlit A i from ⟨q.property,hu⟩)]
    congr 1
    apply Subtype.ext
    change ((abstractAtlasGauge A i q).N u.val)⁻¹ • u.val=u.val
    rw [u.property,inv_one,one_smul]
  have hT₀ : AbstractAtlasFirstConjugateAt A
      (fun r=>G.flow r (abstractActualVariableNormalizedState A i fallback (q.val,u₀.val))) T := by
    rwa [hnorm u₀]
  have hAll := abstractActualCommonFirstTimeAtBase A G hn hK i q fallback u₀ T hT₀
  have hFirst : ∀ w : Vec (Fin n),w≠0→AbstractAtlasFirstConjugateAt A
      (fun r=>G.flow r (abstractActualRadialInitial A i q u₀ w)) T := by
    intro w hw
    let u := abstractGaugeNormalize (abstractAtlasGauge A i q) w
      ((abstractAtlasGauge A i q).positiveN w hw)
    have h := hAll u
    rw [hnorm u] at h
    unfold abstractActualRadialInitial
    rw [dif_neg hw]
    exact h
  obtain ⟨y,hy⟩ := abstractActualScalarAngularTimeEndpointCommon A G i q u₀ T (by omega) hK
    (fun w hw=>(hFirst w hw).2.1)
  exact ⟨y,fun w hw=>⟨hFirst w hw,hy w hw⟩⟩

end
end HomogeneousRanders
