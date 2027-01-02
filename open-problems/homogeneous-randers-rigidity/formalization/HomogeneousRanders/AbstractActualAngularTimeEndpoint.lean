import HomogeneousRanders.AbstractActualAngularEndpoint

/-! The common endpoint proof works at every zero of sine, in particular at negative pi. This yields the inverse terminal map without invoking a separate topological invariance of domain theorem. -/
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

def abstractActualAngularTimeEndpoint (w : Vec (Fin n)) : M :=
  abstractUnitStateBase A (G.flow T (abstractActualRadialInitial A i q u₀ w))

theorem abstractActualAngularTimeEndpointContinuousAt (w : Vec (Fin n)) (hw : w≠0) :
    ContinuousAt (abstractActualAngularTimeEndpoint A G i q u₀ T) w :=
  (abstractUnitStateBaseContinuous A).continuousAt.comp
    ((abstractActualFlowGlobalC1 A G T (abstractActualRadialInitial A i q u₀ w)).1.comp
      (abstractActualRadialInitialContinuousAt A i q u₀ w hw))

theorem abstractActualAngularTimeEndpointChartC1 (w : Vec (Fin n)) (hw : w≠0)
    (j : I) (hj : abstractActualAngularTimeEndpoint A G i q u₀ T w∈(A.chart j).source) :
    ContDiffAt ℝ 1 ((A.chart j)∘abstractActualAngularTimeEndpoint A G i q u₀ T) w := by
  let f := abstractActualRadialInitial A i q u₀
  have hi : abstractUnitStateBase A (f w)∈(A.chart i).source := by
    rw [abstractActualRadialInitialBase A i q u₀ w]
    exact (A.chart i).map_target q.property
  obtain ⟨H,hH,hEq⟩ := (abstractActualFlowGlobalC1 A G T (f w)).2 i j hi hj
  have hB := (abstractActualRadialInitialSmoothChart A i q u₀ w hw i
    ((A.chart i).map_target q.property)).of_le (by simp : (1:WithTop ℕ∞)≤∞)
  have h := contDiffAt_fst.comp w (hH.comp w hB)
  apply h.congr_of_eventuallyEq
  filter_upwards [(abstractActualRadialInitialContinuousAt A i q u₀ w hw).eventually hEq] with z hz
  exact congrArg Prod.fst hz

theorem abstractActualAngularTimeEndpointDerivativeZero
    (hK : AbstractAtlasConstantFlag A 1) (hT : Real.sin T=0) (w : Vec (Fin n)) (hw : w≠0)
    (j : I) (hj : abstractActualAngularTimeEndpoint A G i q u₀ T w∈(A.chart j).source) :
    fderiv ℝ ((A.chart j)∘abstractActualAngularTimeEndpoint A G i q u₀ T) w=0 := by
  let E := abstractActualAngularTimeEndpoint A G i q u₀ T
  let f := abstractActualRadialInitial A i q u₀
  have hE := (abstractActualAngularTimeEndpointChartC1 A G i q u₀ T w hw j hj).differentiableAt_one
  apply ContinuousLinearMap.ext; intro b
  let c := fun s : ℝ=> f (w+s • b)
  have hline := affineHasDerivAt w b 0
  have hc : AbstractSmoothInitialFamily A c := by
    have h0 : w+(0:ℝ) • b=w := by simp
    have hcont : ContinuousAt f (w+(0:ℝ) • b) := by
      rw [h0]
      exact abstractActualRadialInitialContinuousAt A i q u₀ w hw
    refine ⟨hcont.comp (f := fun s:ℝ=>w+s • b) hline.continuousAt,?_⟩

    intro k hk
    have hk' : (A.chart i).symm q.val∈(A.chart k).source := by
      change abstractUnitStateBase A (abstractActualRadialInitial A i q u₀ (w+(0:ℝ) • b))∈_ at hk
      rw [abstractActualRadialInitialBase A i q u₀] at hk
      exact hk
    have h := abstractActualRadialInitialSmoothChart A i q u₀ w hw k hk'
    have ht : ContDiffAt ℝ 1 (abstractStatePhaseCoordinates A k ∘ f) (w+(0:ℝ) • b) := by
      rw [h0]
      exact h.of_le (by simp)
    have hcomp := ht.comp (f := fun s:ℝ=>w+s • b) 0
      (by fun_prop : ContDiffAt ℝ 1 (fun s : ℝ=>w+s • b) 0)
    exact hcomp
  have hb : ∀ᶠ s in nhds 0,abstractUnitStateBase A (c s)=abstractUnitStateBase A (c 0) :=
    Eventually.of_forall (fun s=>by unfold c f;rw [abstractActualRadialInitialBase,abstractActualRadialInitialBase])
  obtain ⟨hJ,hzero⟩ := abstractActualFixedBaseNormalJacobi A G c hc hb
  have hj0 : abstractUnitStateBase A (G.flow T (c 0))∈(A.chart j).source := by
    simpa [c,f,E,abstractActualAngularTimeEndpoint] using hj
  obtain ⟨k,hk⟩ := A.cover (abstractUnitStateBase A (G.flow 0 (c 0)))
  have hSin := abstractConstantNormalJacobiSinSquare A (fun t=>G.flow t (c 0))
    (abstractActualInitialJacobi A G c) (abstractAtlasCompleteFlowGlobalGeodesic A G (c 0)) hJ hK hzero k hk T
  rw [hT,zero_pow (by norm_num : (2:ℕ)≠0),zero_mul] at hSin
  have hJπ := (abstractNormalJacobiGramZeroIff A _ _ hJ T).mp hSin
  have hd : HasDerivAt (fun s=>(abstractStatePhaseCoordinates A j (G.flow T (c s))).1) (abstractActualInitialVariationPhase A G c j T).1 0 := (abstractActualInitialVariationHasDerivAt A G c hc j T hj0).fst
  have hD0 : (abstractActualInitialVariationPhase A G c j T).1=0 := by
    rw [←abstractActualInitialJacobiCoordinate A G c hc j T hj0]
    exact hJπ j hj0
  rw [hD0] at hd
  have hl : HasDerivAt (fun s:ℝ=>w+s • b) b 0 := hline
  have he' : HasFDerivAt ((A.chart j)∘E) (fderiv ℝ ((A.chart j)∘E) w) (w+(0:ℝ) • b) := by
    rw [zero_smul,add_zero]
    exact hE.hasFDerivAt
  have hchain := he'.comp_hasDerivAt 0 hl
  have hEq : (fun s=>((A.chart j)∘E) (w+s • b))=
      (fun s=>(abstractStatePhaseCoordinates A j (G.flow T (c s))).1) := rfl
  change HasDerivAt (fun s=>((A.chart j)∘E) (w+s • b)) _ 0 at hchain
  rw [hEq] at hchain
  exact hchain.unique hd

theorem abstractActualAngularTimeEndpointCommon
    (hn : 2≤n) (hK : AbstractAtlasConstantFlag A 1) (hT : Real.sin T=0) :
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
      rw [abstractActualAngularTimeEndpointDerivativeZero A G i q u₀ T hK hT z (hsub hz).2 j (hsub hz).1]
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

end
end HomogeneousRanders
