import HomogeneousRanders.AbstractActualVariableBaseExponential

/-! Actual isometries commute with the genuine geodesic flow
and with the nonzero radial exponential in chart coordinates.
This follows from true canonical spray transport and ordinary
geodesic uniqueness. The actual norm is preserved exactly. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))
  (D : AbstractAtlasIsometry A)

theorem abstractActualIsometryFlowEquivariant (x : AbstractManifoldUnitState A) (t : ℝ) :
    abstractAtlasUnitLift A D (G.flow t x)=G.flow t (abstractAtlasUnitLift A D x) := by
  let r := |t|+1
  have hr : 0<r := by dsimp [r];positivity
  let c := fun s=>abstractAtlasUnitLift A D (G.flow s x)
  let e := fun s=>G.flow s (abstractAtlasUnitLift A D x)
  have hc : AbstractAtlasGeo A r c := fun s _=>abstractAtlasIsometryGeoAt A D
    (fun r=>G.flow r x) s (abstractAtlasCompleteFlowGlobalGeodesic A G x s)
  have he : AbstractAtlasGeo A r e := fun s _=>abstractAtlasCompleteFlowGlobalGeodesic A G (abstractAtlasUnitLift A D x) s
  have h0 : c 0=e 0 := by simp [c,e,G.initial]
  exact abstractAtlasGeoUnique A r c e hr hc he h0
    (by constructor <;> dsimp [r] <;> linarith [neg_abs_le t,le_abs_self t])

theorem abstractActualIsometryExponentialEquivariant
    (i j : I) (q : (A.chart i).target)
    (h : D.base ((A.chart i).symm q.val)∈(A.chart j).source)
    (u₀ : AbstractGaugeUnit (abstractAtlasGauge A i q))
    (p : (A.chart j).target)
    (hp : p.val=abstractIsometryCoordinateMap A D.base i j q.val)
    (v₀ : AbstractGaugeUnit (abstractAtlasGauge A j p))
    (σ : ℝ) (w : Vec (Fin n)) :
    D.base (abstractActualSignedExp A G i q u₀ σ w)=
      abstractActualSignedExp A G j p v₀ σ
        (fderiv ℝ (abstractIsometryCoordinateMap A D.base i j) q.val w) := by
  let L := fderiv ℝ (abstractIsometryCoordinateMap A D.base i j) q.val
  have hInj : Injective L := abstractIsometryCoordinateDerivativeInjective A D i j q.val q.property h
  have hpBase : (A.chart j).symm p.val=D.base ((A.chart i).symm q.val) := by
    rw [hp];exact (A.chart j).left_inv h
  by_cases hw : w=0
  · rw [hw,map_zero,abstractActualSignedExpZero,abstractActualSignedExpZero,hpBase]
  have hLw : L w≠0 := fun hh=>hw (hInj (by rwa [map_zero]))
  let N := abstractAtlasGauge A i q
  let R := abstractAtlasGauge A j p
  have hN : R.N (L w)=N.N w := by
    change A.norm j p.val (L w)=A.norm i q.val w
    rw [hp]
    exact D.normPreserving i j q.val w q.property h
  let c := abstractActualRadialInitial A i q u₀ w
  let d := abstractActualRadialInitial A j p v₀ (L w)
  have hc : abstractUnitStateBase A c∈(A.chart i).source := by
    rw [abstractActualRadialInitialBase];exact (A.chart i).map_target q.property
  have hd : abstractUnitStateBase A d∈(A.chart j).source := by
    rw [abstractActualRadialInitialBase];exact (A.chart j).map_target p.property
  have hcj : D.base (abstractUnitStateBase A c)∈(A.chart j).source := by
    rw [abstractActualRadialInitialBase];exact h
  have hEq : abstractAtlasUnitLift A D c=d := by
    apply abstractUnitStateChartCoordinatesUnique A j
    · rwa [abstractAtlasUnitLiftBase]
    · exact hd
    · unfold abstractStatePosition
      rw [abstractAtlasUnitLiftBase,abstractActualRadialInitialBase,abstractActualRadialInitialBase,hpBase]
    · rw [show abstractStateVelocity A j (abstractAtlasUnitLift A D c)=
        fderiv ℝ (abstractIsometryCoordinateMap A D.base i j) (abstractStatePosition A i c)
          (abstractStateVelocity A i c) from abstractAtlasTangentLiftCoordinate A D i j c.val hc hcj]
      have h1 := abstractActualRadialInitialPositionVelocity A i q u₀ w hw
      have h2 := abstractActualRadialInitialPositionVelocity A j p v₀ (L w) hLw
      have hpos : abstractStatePosition A i c = q.val := congrArg Prod.fst h1
      have hvel : abstractStateVelocity A i c = (N.N w)⁻¹ • w := congrArg Prod.snd h1
      have hout : abstractStateVelocity A j d = (R.N (L w))⁻¹ • L w := congrArg Prod.snd h2
      rw [hpos,hvel,hout,hN,map_smul]
  change D.base (abstractUnitStateBase A (G.flow (σ*N.N w) c))=
    abstractUnitStateBase A (G.flow (σ*R.N (L w)) d)
  rw [←abstractAtlasUnitLiftBase A D,abstractActualIsometryFlowEquivariant A G D,hEq,hN]

end
end HomogeneousRanders
