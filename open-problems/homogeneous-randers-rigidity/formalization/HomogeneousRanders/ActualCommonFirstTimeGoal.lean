import HomogeneousRanders.ActualCommonEndpointNoReturn

/-! The precise manuscript common-time lemma with every original
unit geodesic, not just the chosen flow family. Uniqueness of the
actual registered coordinate ODE identifies every such geodesic
with its true initial phase flow. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set

theorem actualGeodesicIdentifiedWithUnitFlow {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hAtlas : HasAtlas (ι:=ι) n)
    (P : ActualUnitFlowFamily F hAtlas) (γ : ℝ→Vec ι) (hγ : UnitGeodesic n F γ) :
    ∀ t,P.flow (γ 0,deriv γ 0) t=(γ t,deriv γ t) := by
  obtain ⟨L,hL⟩ := P.smoothA.lipschitzWith_of_hasCompactSupport P.compactA (by simp)
  have hu : ∀ t,HasDerivAt (fun r=>(γ r,deriv γ r)) (P.A (γ t,deriv γ t)) t := by
    intro t
    have hh := actualGeodesicPhaseDerivative F hAtlas γ hγ t
    rw [P.registerA (hγ.2.1 t)] at hh
    exact hh
  exact globalLipschitzODEUnique P.A L hL (P.flow (γ 0,deriv γ 0))
    (fun r=>(γ r,deriv γ r)) (P.solution _) hu (P.initial _)

theorem actualCommonFirstTimeGoal : CommonFirstTimeGoal := by
  intro n hn F hflag x hx
  let P := actualUnitFlowFamily F hflag.1
  obtain ⟨T,hT,z,hz,hCommon⟩ := actualCommonFirstTimeNoReturnAtBase hn F hflag P x hx
  let u₀ := Classical.choice (boundaryIndicatrixNonempty (by omega : 1≤n) F hflag.1 x hx)
  have hzx : z≠x := by
    rw [←(hCommon u₀).2.1]
    exact (hCommon u₀).2.2 T hT le_rfl
  refine ⟨T,z,hT,hz,hzx,?_,?_⟩
  · intro y hy hu
    have hz0 : (x,y)∈finslerUnitTangentLocus F := ⟨hx,hy,hu⟩
    exact ⟨fun r=>(P.flow (x,y) r).1,(P.geodesic _ hz0).1,
      congrArg Prod.fst (P.initial _),((P.geodesic _ hz0).2 0).trans (congrArg Prod.snd (P.initial _))⟩
  · intro γ hγ hγ0
    let u : BoundaryUnitIndicatrix F x :=
      ⟨deriv γ 0,by rw [←hγ0];exact (hγ.2.1 0).2⟩
    have h := actualGeodesicIdentifiedWithUnitFlow F hflag.1 P γ hγ
    have hEq : (fun r=>(P.flow (x,u.val) r).1)=γ := by
      funext t
      change (P.flow (x,deriv γ 0) t).1=γ t
      rw [←hγ0]
      exact congrArg Prod.fst (h t)
    have hh := hCommon u
    rw [hEq] at hh
    exact ⟨hh.1,(congrFun hEq T).symm.trans hh.2.1,fun t ht hle => fun eq => hh.2.2 t ht hle ((congrFun hEq t).trans eq)⟩

end
end HomogeneousRanders
