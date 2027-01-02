import HomogeneousRanders.AbstractActualNormalJacobi

/-! The angular map at time pi is the actual complete geodesic
flow with the actual normalized tangent as initial state. Its
derivative is zero by the proved global Jacobi Gram formula,
and connectedness of the punctured tangent gives the genuine
common terminal base point. -/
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
  (u₀ : AbstractGaugeUnit (abstractAtlasGauge A i q))

def abstractActualRadialInitial (w : Vec (Fin n)) : AbstractManifoldUnitState A :=
  if h : w=0 then abstractChartUnitState A i q u₀
  else abstractChartUnitState A i q
    (abstractGaugeNormalize (abstractAtlasGauge A i q) w ((abstractAtlasGauge A i q).positiveN w h))

theorem abstractActualRadialInitialBase (w : Vec (Fin n)) :
    abstractUnitStateBase A (abstractActualRadialInitial A i q u₀ w)=(A.chart i).symm q.val := by
  have _haus : T2Space M := inferInstance
  unfold abstractActualRadialInitial
  split <;> rfl

theorem abstractActualRadialInitialPositionVelocity (w : Vec (Fin n)) (hw : w≠0) :
    abstractStatePhaseCoordinates A i (abstractActualRadialInitial A i q u₀ w)=
      (q.val,((abstractAtlasGauge A i q).N w)⁻¹ • w) := by
  have _haus : T2Space M := inferInstance
  unfold abstractActualRadialInitial
  rw [dif_neg hw]
  apply Prod.ext
  · exact (A.chart i).right_inv q.property
  · exact abstractTangentCoordinateVelocitySame A i
      (q,(abstractGaugeNormalize (abstractAtlasGauge A i q) w
        ((abstractAtlasGauge A i q).positiveN w hw)).val)

theorem abstractActualRadialNormalizeSmooth (w : Vec (Fin n)) (hw : w≠0) :
    ContDiffAt ℝ ∞ (fun z : Vec (Fin n)=>((abstractAtlasGauge A i q).N z)⁻¹ • z) w := by
  have _haus : T2Space M := inferInstance
  have hN := (A.normSlitSmooth i q.val w q.property hw).comp w
    (by fun_prop : ContDiffAt ℝ ∞ (fun z : Vec (Fin n)=>(q.val,z)) w)
  exact (hN.inv ((abstractAtlasGauge A i q).positiveN w hw).ne').smul contDiffAt_id

theorem abstractActualRadialInitialContinuousAt (w : Vec (Fin n)) (hw : w≠0) :
    ContinuousAt (abstractActualRadialInitial A i q u₀) w := by
  have _haus : T2Space M := inferInstance
  let U := ({0}:Set (Vec (Fin n)))ᶜ
  let a : U→AbstractGaugeUnit (abstractAtlasGauge A i q) := fun z=>
    abstractGaugeNormalize (abstractAtlasGauge A i q) z.val
      ((abstractAtlasGauge A i q).positiveN _ z.property)
  have ha : Continuous a := by
    apply Continuous.subtype_mk
    exact (((abstractAtlasGauge A i q).continuousN.comp continuous_subtype_val).inv₀
      (fun z=>((abstractAtlasGauge A i q).positiveN _ z.property).ne')).smul continuous_subtype_val
  have he : U.restrict (abstractActualRadialInitial A i q u₀)=abstractChartUnitState A i q ∘ a := by
    funext z
    change abstractActualRadialInitial A i q u₀ z.val=_
    unfold abstractActualRadialInitial
    rw [dif_neg (show z.val≠0 from z.property)]
    rfl
  apply ContinuousWithinAt.continuousAt _ (isClosed_singleton.isOpen_compl.mem_nhds hw)
  rw [continuousWithinAt_iff_continuousAt_restrict _ (show w∈U from hw),he]
  exact ((abstractChartUnitStateContinuous A i q).comp ha).continuousAt

theorem abstractActualRadialInitialSmoothChart (w : Vec (Fin n)) (hw : w≠0)
    (j : I) (hj : (A.chart i).symm q.val∈(A.chart j).source) :
    ContDiffAt ℝ ∞ (abstractStatePhaseCoordinates A j ∘ abstractActualRadialInitial A i q u₀) w := by
  let f := abstractActualRadialInitial A i q u₀
  let B := fun z : Vec (Fin n)=>(q.val,((abstractAtlasGauge A i q).N z)⁻¹ • z)
  have hB : ContDiffAt ℝ ∞ B w := contDiffAt_const.prodMk (abstractActualRadialNormalizeSmooth A i q w hw)
  have hT := abstractTangentPhaseTransitionSmooth A i j (B w) q.property hj
  apply (hT.comp w hB).congr_of_eventuallyEq
  filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hw] with z hz
  have hbase := abstractActualRadialInitialBase A i q u₀ z
  have hi : abstractUnitStateBase A (f z)∈(A.chart i).source := by rw [hbase];exact (A.chart i).map_target q.property
  have hj' : abstractUnitStateBase A (f z)∈(A.chart j).source := by rwa [hbase]
  change abstractStatePhaseCoordinates A j (f z)=_
  rw [abstractStatePhaseTransition A i j (f z) hi hj',
    abstractActualRadialInitialPositionVelocity A i q u₀ z hz]
  rfl

def abstractActualAngularEndpoint (w : Vec (Fin n)) : M :=
  abstractUnitStateBase A (G.flow Real.pi (abstractActualRadialInitial A i q u₀ w))

theorem abstractActualAngularEndpointContinuousAt (w : Vec (Fin n)) (hw : w≠0) :
    ContinuousAt (abstractActualAngularEndpoint A G i q u₀) w :=
  (abstractUnitStateBaseContinuous A).continuousAt.comp
    ((abstractActualFlowGlobalC1 A G Real.pi (abstractActualRadialInitial A i q u₀ w)).1.comp
      (abstractActualRadialInitialContinuousAt A i q u₀ w hw))

theorem abstractActualAngularEndpointChartC1 (w : Vec (Fin n)) (hw : w≠0)
    (j : I) (hj : abstractActualAngularEndpoint A G i q u₀ w∈(A.chart j).source) :
    ContDiffAt ℝ 1 ((A.chart j)∘abstractActualAngularEndpoint A G i q u₀) w := by
  let f := abstractActualRadialInitial A i q u₀
  have hi : abstractUnitStateBase A (f w)∈(A.chart i).source := by
    rw [abstractActualRadialInitialBase A i q u₀ w]
    exact (A.chart i).map_target q.property
  obtain ⟨H,hH,hEq⟩ := (abstractActualFlowGlobalC1 A G Real.pi (f w)).2 i j hi hj
  have hB := (abstractActualRadialInitialSmoothChart A i q u₀ w hw i
    ((A.chart i).map_target q.property)).of_le (by simp : (1:WithTop ℕ∞)≤∞)
  have h := contDiffAt_fst.comp w (hH.comp w hB)
  apply h.congr_of_eventuallyEq
  filter_upwards [(abstractActualRadialInitialContinuousAt A i q u₀ w hw).eventually hEq] with z hz
  exact congrArg Prod.fst hz

theorem abstractActualAngularEndpointDerivativeZero
    (hK : AbstractAtlasConstantFlag A 1) (w : Vec (Fin n)) (hw : w≠0)
    (j : I) (hj : abstractActualAngularEndpoint A G i q u₀ w∈(A.chart j).source) :
    fderiv ℝ ((A.chart j)∘abstractActualAngularEndpoint A G i q u₀) w=0 := by
  let E := abstractActualAngularEndpoint A G i q u₀
  let f := abstractActualRadialInitial A i q u₀
  have hE := (abstractActualAngularEndpointChartC1 A G i q u₀ w hw j hj).differentiableAt_one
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
  have hj0 : abstractUnitStateBase A (G.flow Real.pi (c 0))∈(A.chart j).source := by
    simpa [c,f,E,abstractActualAngularEndpoint] using hj
  obtain ⟨k,hk⟩ := A.cover (abstractUnitStateBase A (G.flow 0 (c 0)))
  have hSin := abstractConstantNormalJacobiSinSquare A (fun t=>G.flow t (c 0))
    (abstractActualInitialJacobi A G c) (abstractAtlasCompleteFlowGlobalGeodesic A G (c 0)) hJ hK hzero k hk Real.pi
  rw [Real.sin_pi,zero_pow (by norm_num : (2:ℕ)≠0),zero_mul] at hSin
  have hJπ := (abstractNormalJacobiGramZeroIff A _ _ hJ Real.pi).mp hSin
  have hd : HasDerivAt (fun s=>(abstractStatePhaseCoordinates A j (G.flow Real.pi (c s))).1) (abstractActualInitialVariationPhase A G c j Real.pi).1 0 := (abstractActualInitialVariationHasDerivAt A G c hc j Real.pi hj0).fst
  have hD0 : (abstractActualInitialVariationPhase A G c j Real.pi).1=0 := by
    rw [←abstractActualInitialJacobiCoordinate A G c hc j Real.pi hj0]
    exact hJπ j hj0
  rw [hD0] at hd
  have hl : HasDerivAt (fun s:ℝ=>w+s • b) b 0 := hline
  have he' : HasFDerivAt ((A.chart j)∘E) (fderiv ℝ ((A.chart j)∘E) w) (w+(0:ℝ) • b) := by
    rw [zero_smul,add_zero]
    exact hE.hasFDerivAt
  have hchain := he'.comp_hasDerivAt 0 hl
  have hEq : (fun s=>((A.chart j)∘E) (w+s • b))=
      (fun s=>(abstractStatePhaseCoordinates A j (G.flow Real.pi (c s))).1) := rfl
  change HasDerivAt (fun s=>((A.chart j)∘E) (w+s • b)) _ 0 at hchain
  rw [hEq] at hchain
  exact hchain.unique hd

theorem abstractActualAngularEndpointCommon
    (hn : 2≤n) (hK : AbstractAtlasConstantFlag A 1) :
    ∃ x : M,∀ w,w≠0→abstractActualAngularEndpoint A G i q u₀ w=x := by
  let E := abstractActualAngularEndpoint A G i q u₀
  let K := ({0}:Set (Vec (Fin n)))ᶜ
  letI : PathConnectedSpace K := abstractPuncturedTangentPathConnected hn
  let v := u₀.val
  have hv : v≠0 := by intro h;have hh:=u₀.property;rw [show u₀.val=0 from h,(abstractAtlasGauge A i q).zeroN] at hh;norm_num at hh
  let S : Set K := {w | E w.val=E v}
  have hEc : Continuous (K.restrict E) := continuous_iff_continuousAt.mpr (fun w=>
    (abstractActualAngularEndpointContinuousAt A G i q u₀ w.val w.property).comp continuous_subtype_val.continuousAt)
  have hSc : IsClosed S := isClosed_eq hEc continuous_const
  have hSo : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    obtain ⟨j,hj⟩ := A.cover (E w.val)
    have hN : E ⁻¹' (A.chart j).source ∩ K∈nhds w.val :=
      inter_mem ((abstractActualAngularEndpointContinuousAt A G i q u₀ w.val w.property).eventually
        ((A.chart j).open_source.mem_nhds hj)) (isClosed_singleton.isOpen_compl.mem_nhds w.property)
    obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hN
    have hd : ∀ z∈Metric.ball w.val r,DifferentiableAt ℝ ((A.chart j)∘E) z :=
      fun z hz=>(abstractActualAngularEndpointChartC1 A G i q u₀ z (hsub hz).2 j (hsub hz).1).differentiableAt_one
    have hD : ∀ z∈Metric.ball w.val r,‖fderiv ℝ ((A.chart j)∘E) z‖≤(0:ℝ) := by
      intro z hz
      rw [abstractActualAngularEndpointDerivativeZero A G i q u₀ hK z (hsub hz).2 j (hsub hz).1]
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
