import HomogeneousRanders.AbstractAtlasIsometrySpray

/-! An actual atlas isometry induces a genuine continuous unit-state
equivalence, and its local canonical EL covariance transports actual
geodesics. This supplies the symmetry transport premise of the
homogeneous completeness theorem by construction. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I) (D : AbstractAtlasIsometry A)

theorem abstractAtlasTangentLiftContinuous :
    Continuous (abstractAtlasTangentLift A D) := by
  apply (isQuotientMap_quotient_mk' (s:=abstractTangentSetoid A)).continuous_iff.mpr
  apply continuous_sigma_iff.mpr
  intro i
  apply continuous_iff_continuousAt.mpr
  intro z
  let f := fun w : AbstractTangentChartDomain A i=>
    abstractAtlasTangentLift A D (abstractTangentChartMap A i w)
  obtain ⟨j,hj⟩ := A.cover (D.base ((A.chart i).symm z.1.val))
  let W : Set (AbstractTangentChartDomain A i) :=
    {w | D.base ((A.chart i).symm w.1.val)∈(A.chart j).source}
  have hbase : Continuous (fun w : AbstractTangentChartDomain A i=>D.base ((A.chart i).symm w.1.val)) :=
    D.base.continuous.comp ((A.chart i).continuousOn_invFun.comp_continuous
      (continuous_subtype_val.comp continuous_fst) (fun w=>w.1.property))
  have hW : IsOpen W := (A.chart j).open_source.preimage hbase
  have hz : z∈W := hj
  let a := abstractIsometryCoordinateMap A D.base i j
  let T : W→AbstractTangentChartDomain A j := fun w=>
    (⟨a w.val.1.val,(A.chart j).map_source w.property⟩,fderiv ℝ a w.val.1.val w.val.2)
  have hTc : Continuous T := by
    apply continuous_iff_continuousAt.mpr
    intro w
    let q := fun z : W=>z.val.1.val
    let v := fun z : W=>z.val.2
    have hq : Continuous q := continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have hv : Continuous v := continuous_snd.comp continuous_subtype_val
    have ha := D.smoothF i j (q w) w.val.1.property w.property
    exact ((ha.continuousAt.comp hq.continuousAt).codRestrict (fun u : W => (A.chart j).map_source u.property)).prodMk
      ((((ha.fderiv_right (m:=∞) (by simp)).continuousAt).comp hq.continuousAt).clm_apply hv.continuousAt)
  have he : W.restrict f=abstractTangentChartMap A j ∘ T := by
    funext w
    let z' := abstractIsometryLocalState A D ⟨i,w.val⟩
    let k := z'.1
    have hk : D.base ((A.chart i).symm w.val.1.val)∈(A.chart k).source :=
      Classical.choose_spec (A.cover (D.base (abstractLocalStateBase A ⟨i,w.val⟩)))
    change Quotient.mk (abstractTangentSetoid A) z'=
      abstractTangentChartMap A j (T w)
    apply Quotient.sound
    refine ⟨?_,?_⟩
    · exact ((A.chart k).left_inv hk).trans ((A.chart j).left_inv w.property).symm
    · change fderiv ℝ a w.val.1.val w.val.2=fderiv ℝ (abstractChartTransition A k j)
        (abstractIsometryCoordinateMap A D.base i k w.val.1.val)
        (fderiv ℝ (abstractIsometryCoordinateMap A D.base i k) w.val.1.val w.val.2)
      exact (abstractIsometryCoordinateTargetComp A D i k j w.val.1.val w.val.1.property hk w.property w.val.2).symm
  have hf : ContinuousOn f W := continuousOn_iff_continuous_restrict.mpr
    (he.symm ▸ (abstractTangentChartMapContinuous A j).comp hTc)
  exact (hf z hz).continuousAt (hW.mem_nhds hz)

theorem abstractAtlasUnitLiftContinuous :
    Continuous (abstractAtlasUnitLift A D) :=
  ((abstractAtlasTangentLiftContinuous A D).comp continuous_subtype_val).subtype_mk _

theorem abstractAtlasUnitLiftLeftInverse (x : AbstractManifoldUnitState A) :
    abstractAtlasUnitLift A (abstractAtlasIsometryInverse A D) (abstractAtlasUnitLift A D x)=x := by
  let E := abstractAtlasIsometryInverse A D
  let y := abstractAtlasUnitLift A D x
  let z := abstractAtlasUnitLift A E y
  have hz : abstractUnitStateBase A z=abstractUnitStateBase A x := by
    change abstractUnitStateBase A (abstractAtlasUnitLift A E y)=_
    rw [abstractAtlasUnitLiftBase,show E.base=D.base.symm from rfl]
    change D.base.symm (abstractUnitStateBase A (abstractAtlasUnitLift A D x))=_
    rw [abstractAtlasUnitLiftBase,D.base.symm_apply_apply]
  obtain ⟨i,hi⟩ := A.cover (abstractUnitStateBase A x)
  obtain ⟨j,hj⟩ := A.cover (abstractUnitStateBase A y)
  have hj' : D.base (abstractUnitStateBase A x)∈(A.chart j).source := by
    rwa [show abstractUnitStateBase A y=D.base (abstractUnitStateBase A x) from abstractAtlasUnitLiftBase A D x] at hj
  have hpos : abstractStatePosition A i z=abstractStatePosition A i x := by
    unfold abstractStatePosition
    rw [hz]
  have hvel : abstractStateVelocity A i z=abstractStateVelocity A i x := by
    have h1 := abstractAtlasTangentLiftCoordinate A D i j x.val hi hj'
    have h2 := abstractAtlasTangentLiftCoordinate A E j i y.val hj
      (by change E.base (abstractUnitStateBase A y)∈_;rw [←abstractAtlasUnitLiftBase A E y,hz];exact hi)
    change abstractStateVelocity A j y=fderiv ℝ (abstractIsometryCoordinateMap A D.base i j)
      (abstractStatePosition A i x) (abstractStateVelocity A i x) at h1
    change abstractStateVelocity A i z=fderiv ℝ (abstractIsometryCoordinateMap A E.base j i)
      (abstractStatePosition A j y) (abstractStateVelocity A j y) at h2
    have hq : abstractStatePosition A j y=abstractIsometryCoordinateMap A D.base i j (abstractStatePosition A i x) := by
      change A.chart j (abstractUnitStateBase A y)=A.chart j (D.base ((A.chart i).symm (A.chart i (abstractUnitStateBase A x))))
      rw [(A.chart i).left_inv hi,show abstractUnitStateBase A y=D.base (abstractUnitStateBase A x) from abstractAtlasUnitLiftBase A D x]
    rw [h2,h1,hq,show E.base=D.base.symm from rfl]
    exact abstractIsometryCoordinateInverseDerivative A D i j (abstractStatePosition A i x)
      ((A.chart i).map_source hi) (by
        change D.base ((A.chart i).symm (A.chart i (abstractUnitStateBase A x)))∈_
        rw [(A.chart i).left_inv hi];exact hj') (abstractStateVelocity A i x)
  exact abstractUnitStateChartCoordinatesUnique A i z x (hz.symm ▸ hi) hi hpos hvel

theorem abstractAtlasUnitLiftRightInverse (x : AbstractManifoldUnitState A) :
    abstractAtlasUnitLift A D (abstractAtlasUnitLift A (abstractAtlasIsometryInverse A D) x)=x := by
  let E := abstractAtlasIsometryInverse A D
  have he : (abstractAtlasIsometryInverse A E).base=D.base := by
    ext y;rfl
  have hEq : abstractAtlasIsometryInverse A E=D := by
    cases D
    simp [E,abstractAtlasIsometryInverse]
  have h := abstractAtlasUnitLiftLeftInverse A E x
  rwa [hEq] at h

def abstractAtlasUnitLiftEquiv : AbstractManifoldUnitState A≃AbstractManifoldUnitState A where
  toFun := abstractAtlasUnitLift A D
  invFun := abstractAtlasUnitLift A (abstractAtlasIsometryInverse A D)
  left_inv := abstractAtlasUnitLiftLeftInverse A D
  right_inv := abstractAtlasUnitLiftRightInverse A D

theorem abstractAtlasIsometryGeoAt (c : ℝ→AbstractManifoldUnitState A) (t : ℝ)
    (hc : AbstractAtlasGeodesicAt A c t) :
    AbstractAtlasGeodesicAt A (abstractAtlasUnitLift A D ∘ c) t := by
  let C := abstractAtlasUnitLift A D ∘ c
  refine ⟨(abstractAtlasUnitLiftContinuous A D).continuousAt.comp hc.1,?_⟩
  intro j hj
  obtain ⟨i,hi⟩ := A.cover (abstractUnitStateBase A (c t))
  have hj' : D.base (abstractUnitStateBase A (c t))∈(A.chart j).source := by
    change abstractUnitStateBase A (abstractAtlasUnitLift A D (c t))∈_ at hj
    rwa [abstractAtlasUnitLiftBase] at hj
  let q := fun r=>abstractStatePosition A i (c r)
  let v := fun r=>abstractStateVelocity A i (c r)
  let a := abstractIsometryCoordinateMap A D.base i j
  let Q := fun r=>a (q r)
  let V := fun r=>fderiv ℝ a (q r) (v r)
  obtain ⟨hq,hv⟩ := hc.2 i hi
  have hS := abstractUnitStateSlit A i (c t) hi
  have h := abstractAtlasIsometryPreservesSpray A D i j q v t hS.1 hS.2
    (by change D.base ((A.chart i).symm (A.chart i (abstractUnitStateBase A (c t))))∈_;
        rw [(A.chart i).left_inv hi];exact hj') hq hv
  have hnearI : ∀ᶠ r in nhds t,abstractUnitStateBase A (c r)∈(A.chart i).source :=
    ((abstractUnitStateBaseContinuous A).continuousAt.comp hc.1).eventually
      ((A.chart i).open_source.mem_nhds hi)
  have hnearJ : ∀ᶠ r in nhds t,D.base (abstractUnitStateBase A (c r))∈(A.chart j).source :=
    (D.base.continuous.continuousAt.comp ((abstractUnitStateBaseContinuous A).continuousAt.comp hc.1)).eventually
      ((A.chart j).open_source.mem_nhds hj')
  have hpos : (fun r=>abstractStatePosition A j (C r))=ᶠ[nhds t] Q := by
    filter_upwards [hnearI] with r hr
    change A.chart j (abstractUnitStateBase A (abstractAtlasUnitLift A D (c r)))=
      A.chart j (D.base ((A.chart i).symm (A.chart i (abstractUnitStateBase A (c r)))))
    rw [abstractAtlasUnitLiftBase,(A.chart i).left_inv hr]
  have hvel : (fun r=>abstractStateVelocity A j (C r))=ᶠ[nhds t] V := by
    filter_upwards [hnearI,hnearJ] with r hr hrj
    exact abstractAtlasTangentLiftCoordinate A D i j (c r).val hr hrj
  have hp := h.1.congr_of_eventuallyEq hpos
  have hw := h.2.congr_of_eventuallyEq hvel
  change HasDerivAt _ ((-2:ℝ) • spray (abstractAtlasEnergy A j) (Q t) (V t)) t at hw
  change HasDerivAt _ (V t) t at hp
  rw [←hpos.eq_of_nhds,←hvel.eq_of_nhds] at hw
  rw [←hvel.eq_of_nhds] at hp
  exact ⟨hp,hw⟩

theorem abstractAtlasIsometryGeoTransport (d : ℝ) (c : ℝ→AbstractManifoldUnitState A)
    (hc : AbstractAtlasGeo A d c) :
    AbstractAtlasGeo A d (abstractAtlasUnitLiftEquiv A D ∘ c) :=
  fun t ht=>abstractAtlasIsometryGeoAt A D c t (hc t ht)

end
end HomogeneousRanders
