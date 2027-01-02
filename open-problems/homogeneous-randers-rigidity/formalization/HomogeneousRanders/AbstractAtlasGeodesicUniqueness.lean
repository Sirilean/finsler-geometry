import HomogeneousRanders.AbstractAtlasActualLocalSolutions

/-! General actual tangent-state Hausdorffness and uniqueness of
the canonical geodesic. Local smooth spray uniqueness is used in
a shared genuine chart; these equalities glue on the connected
actual time interval. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)

theorem abstractTangentChartRange (i : I) :
    range (abstractTangentChartMap A i)=abstractTangentBase A ⁻¹' (A.chart i).source := by
  have _baseHausdorff : T2Space M := inferInstance
  ext z
  constructor
  · rintro ⟨w,rfl⟩
    exact (A.chart i).map_target w.1.property
  · intro hz
    obtain ⟨w,rfl⟩ := Quotient.exists_rep z
    change abstractLocalStateBase A w∈(A.chart i).source at hz
    let q : (A.chart i).target := ⟨A.chart i (abstractLocalStateBase A w),(A.chart i).map_source hz⟩
    let v := fderiv ℝ (abstractChartTransition A w.1 i) w.2.1.val w.2.2
    refine ⟨(q,v),?_⟩
    apply Eq.symm
    apply Quotient.sound
    exact ⟨((A.chart i).left_inv hz).symm,rfl⟩

theorem abstractTangentHausdorff : T2Space (AbstractManifoldTangent A) := by
  refine ⟨?_⟩
  intro x y hxy
  by_cases hb : abstractTangentBase A x=abstractTangentBase A y
  · obtain ⟨i,hi⟩ := A.cover (abstractTangentBase A x)
    have hx : x∈range (abstractTangentChartMap A i) := by rw [abstractTangentChartRange];exact hi
    have hy : y∈range (abstractTangentChartMap A i) := by
      rw [abstractTangentChartRange]
      change abstractTangentBase A y ∈ (A.chart i).source
      rwa [←hb]
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    have hab : a≠b := fun he=>hxy (congrArg (abstractTangentChartMap A i) he)
    obtain ⟨U,V,hU,hV,ha,hb,hUV⟩ := t2_separation hab
    let f := abstractTangentChartMap A i
    refine ⟨f '' U,f '' V,abstractTangentChartMapOpen A i U hU,
      abstractTangentChartMapOpen A i V hV,⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,?_⟩
    apply Set.disjoint_left.mpr
    rintro z ⟨u,hu,huz⟩ ⟨v,hv,hvz⟩
    have he := (abstractTangentChartMapInjective A i) (huz.trans hvz.symm)
    exact Set.disjoint_left.mp hUV hu (he.symm ▸ hv)
  · obtain ⟨U,V,hU,hV,hx,hy,hUV⟩ := t2_separation hb
    let f := abstractTangentBase A
    exact ⟨f ⁻¹' U,f ⁻¹' V,hU.preimage (abstractTangentBaseContinuous A),
      hV.preimage (abstractTangentBaseContinuous A),hx,hy,hUV.preimage f⟩

theorem abstractUnitStateChartCoordinatesUnique (i : I)
    (x y : AbstractManifoldUnitState A)
    (hx : abstractUnitStateBase A x∈(A.chart i).source)
    (hy : abstractUnitStateBase A y∈(A.chart i).source)
    (hpos : abstractStatePosition A i x=abstractStatePosition A i y)
    (hvel : abstractStateVelocity A i x=abstractStateVelocity A i y) :
    x=y := by
  have hx' : x.val∈range (abstractTangentChartMap A i) := by rw [abstractTangentChartRange];exact hx
  have hy' : y.val∈range (abstractTangentChartMap A i) := by rw [abstractTangentChartRange];exact hy
  obtain ⟨a,ha⟩ := hx'
  obtain ⟨b,hb⟩ := hy'
  have hp : a.1=b.1 := by
    apply Subtype.ext
    unfold abstractStatePosition abstractUnitStateBase at hpos
    change A.chart i (abstractTangentBase A x.val)=A.chart i (abstractTangentBase A y.val) at hpos
    rw [←ha,←hb] at hpos
    change A.chart i ((A.chart i).symm a.1.val)=A.chart i ((A.chart i).symm b.1.val) at hpos
    rw [(A.chart i).right_inv a.1.property,(A.chart i).right_inv b.1.property] at hpos
    exact hpos
  have hv : a.2=b.2 := by
    unfold abstractStateVelocity at hvel
    rw [←ha,←hb,abstractTangentCoordinateVelocitySame A i a,
      abstractTangentCoordinateVelocitySame A i b] at hvel
    exact hvel
  exact Subtype.ext (ha.symm.trans ((congrArg (abstractTangentChartMap A i) (Prod.ext hp hv)).trans hb))

theorem abstractUnitStateSlit (i : I) (x : AbstractManifoldUnitState A)
    (hx : abstractUnitStateBase A x∈(A.chart i).source) :
    (abstractStatePosition A i x,abstractStateVelocity A i x)∈abstractChartSlit A i := by
  have h : x.val∈range (abstractTangentChartMap A i) := by rw [abstractTangentChartRange];exact hx
  obtain ⟨w,hw⟩ := h
  have hunit := x.property
  rw [←hw] at hunit
  have hpos : abstractStatePosition A i x=w.1.val := by
    unfold abstractStatePosition abstractUnitStateBase
    change A.chart i (abstractTangentBase A x.val)=w.1.val
    rw [←hw]
    exact (A.chart i).right_inv w.1.property
  have hvel : abstractStateVelocity A i x=w.2 := by
    unfold abstractStateVelocity
    rw [←hw,abstractTangentCoordinateVelocitySame]
  rw [hpos,hvel]
  refine ⟨w.1.property,?_⟩
  intro h0
  change A.norm i w.1.val w.2=1 at hunit
  rw [h0,A.normZero i w.1.val w.1.property] at hunit
  norm_num at hunit

theorem abstractAtlasLocalUniqueness
    (c e : ℝ→AbstractManifoldUnitState A) (d : ℝ)
    (hc : AbstractAtlasGeo A d c) (he : AbstractAtlasGeo A d e)
    (t : ℝ) (ht : t∈Ioo (-d) d) (hce : c t=e t) :
    c=ᶠ[nhds t]e := by
  obtain ⟨hcc,hcd⟩ := hc t ht
  obtain ⟨hec,hed⟩ := he t ht
  obtain ⟨i,hi⟩ := A.cover (abstractUnitStateBase A (c t))
  have hj : abstractUnitStateBase A (e t)∈(A.chart i).source := hce ▸ hi
  let u := fun r=>(abstractStatePosition A i (c r),abstractStateVelocity A i (c r))
  let v := fun r=>(abstractStatePosition A i (e r),abstractStateVelocity A i (e r))
  have h0 : u t=v t := by simp [u,v,hce]
  have hu : ContinuousAt u t := ((hcd i hi).1.prodMk (hcd i hi).2).continuousAt
  have hv : ContinuousAt v t := ((hed i hj).1.prodMk (hed i hj).2).continuousAt
  have hf := (abstractChartPhaseFieldSmooth A i (u t) (abstractUnitStateSlit A i (c t) hi)).of_le
    (by simp : (1:WithTop ℕ∞)≤∞)
  obtain ⟨K,U,hU,hLip⟩ := hf.exists_lipschitzOnWith
  have huU : ∀ᶠ r in nhds t,u r∈U := hu.eventually hU
  have hvU : ∀ᶠ r in nhds t,v r∈U := hv.eventually (by rwa [←h0])
  have hci : ∀ᶠ r in nhds t,abstractUnitStateBase A (c r)∈(A.chart i).source :=
    ((abstractUnitStateBaseContinuous A).continuousAt.comp hcc).eventually
      ((A.chart i).open_source.mem_nhds hi)
  have hei : ∀ᶠ r in nhds t,abstractUnitStateBase A (e r)∈(A.chart i).source :=
    ((abstractUnitStateBaseContinuous A).continuousAt.comp hec).eventually
      ((A.chart i).open_source.mem_nhds hj)
  have hfu : ∀ᶠ r in nhds t,HasDerivAt u (abstractChartPhaseField A i (u r)) r ∧ u r∈U := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2,hci,huU] with r hr hri hru
    exact ⟨((hc r hr).2 i hri).1.prodMk ((hc r hr).2 i hri).2,hru⟩
  have hfv : ∀ᶠ r in nhds t,HasDerivAt v (abstractChartPhaseField A i (v r)) r ∧ v r∈U := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2,hei,hvU] with r hr hri hru
    exact ⟨((he r hr).2 i hri).1.prodMk ((he r hr).2 i hri).2,hru⟩
  have hEq := ODE_solution_unique_of_eventually
    (v:=fun (_:ℝ)=>abstractChartPhaseField A i) (s:=fun _=>U)
    (Eventually.of_forall (fun _=>hLip)) hfu hfv h0
  filter_upwards [hEq,hci,hei] with r hr hc' he'
  exact abstractUnitStateChartCoordinatesUnique A i (c r) (e r) hc' he'
    (congrArg Prod.fst hr) (congrArg Prod.snd hr)

theorem abstractAtlasGeoUnique (d : ℝ) (c e : ℝ→AbstractManifoldUnitState A)
    (hd : 0<d) (hc : AbstractAtlasGeo A d c) (he : AbstractAtlasGeo A d e)
    (h0 : c 0=e 0) : EqOn c e (Ioo (-d) d) := by
  letI := abstractTangentHausdorff A
  let J := Ioo (-d) d
  let S : Set J := {t | c t.val=e t.val}
  have hcc : ContinuousOn c J := fun t ht=>(hc t ht).1.continuousWithinAt
  have hec : ContinuousOn e J := fun t ht=>(he t ht).1.continuousWithinAt
  have hC : IsClosed S := isClosed_eq
    (hcc.comp_continuous continuous_subtype_val (fun t=>t.property))
    (hec.comp_continuous continuous_subtype_val (fun t=>t.property))
  have hO : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have h := abstractAtlasLocalUniqueness A c e d hc he t.val t.property ht
    exact continuous_subtype_val.continuousAt.eventually h
  letI : PreconnectedSpace J :=
    isPreconnected_iff_preconnectedSpace.mp (convex_Ioo (-d) d).isPreconnected
  have hS : S=univ := IsClopen.eq_univ ⟨hC,hO⟩ ⟨⟨0,by constructor <;> linarith⟩,h0⟩
  intro t ht
  have hh : (⟨t,ht⟩ : J)∈S := by rw [hS];trivial
  exact hh

end
end HomogeneousRanders
