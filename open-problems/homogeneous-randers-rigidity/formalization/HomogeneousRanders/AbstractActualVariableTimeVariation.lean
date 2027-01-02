import HomogeneousRanders.AbstractActualFirstScalarTimeLocal

/-! Exact derivative of a genuine complete abstract geodesic flow
when both initial unit tangent and time vary. The full phase derivative
is its actual initial variation plus the actual phase field times the
time derivative. This uses the derived joint chart smoothness. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))

theorem abstractActualVariableTimePhaseVariation
    (c : ℝ→AbstractManifoldUnitState A) (hc : AbstractSmoothInitialFamily A c)
    (T : ℝ→ℝ) (hT : DifferentiableAt ℝ T 0)
    (j : I) (hj : abstractUnitStateBase A (G.flow (T 0) (c 0))∈(A.chart j).source) :
    HasDerivAt (fun s=>abstractStatePhaseCoordinates A j (G.flow (T s) (c s)))
      (abstractActualInitialVariationPhase A G c j (T 0)+
       deriv T 0 • abstractChartPhaseField A j (abstractStatePhaseCoordinates A j (G.flow (T 0) (c 0)))) 0 := by
  obtain ⟨i,hi⟩ := A.cover (abstractUnitStateBase A (c 0))
  let ξ := fun s=>abstractStatePhaseCoordinates A i (c s)
  let t := T 0
  let y := G.flow t (c 0)
  let W := abstractChartPhaseField A j (abstractStatePhaseCoordinates A j y)
  obtain ⟨H,hH,hEq⟩ := abstractActualJointTimeChartSmooth A G t (c 0) i j hi hj
  let D := fderiv ℝ H (ξ 0,t)
  have hHD : HasFDerivAt H D (ξ 0,t) := (hH.differentiableAt (by simp)).hasFDerivAt
  have hξ : HasDerivAt ξ (deriv ξ 0) 0 := ((hc.2 i hi).differentiableAt_one).hasDerivAt
  have hTc := hT.hasDerivAt
  have hnear := (hc.1.prodMk hT.continuousAt).eventually hEq
  have hfun : (fun s=>H (ξ s,T s))=ᶠ[nhds 0]
      (fun s=>abstractStatePhaseCoordinates A j (G.flow (T s) (c s))) := by
    filter_upwards [hnear] with s hs
    exact hs.2.symm
  have hvar := (hHD.comp_hasDerivAt 0 (hξ.prodMk hTc)).congr_of_eventuallyEq hfun.symm
  have hnear0 := (hc.1.prodMk continuousAt_const).eventually hEq
  have hfun0 : (fun s=>H (ξ s,t))=ᶠ[nhds 0]
      (fun s=>abstractStatePhaseCoordinates A j (G.flow t (c s))) := by
    filter_upwards [hnear0] with s hs
    exact hs.2.symm
  have hvar0 := (hHD.comp_hasDerivAt 0 (hξ.prodMk (hasDerivAt_const (0:ℝ) t))).congr_of_eventuallyEq hfun0.symm
  have hDξ : D (deriv ξ 0,0)=abstractActualInitialVariationPhase A G c j t :=
    hvar0.unique (abstractActualInitialVariationHasDerivAt A G c hc j t hj)
  let line := fun s : ℝ=>t+s
  have hline : HasDerivAt line 1 0 := by simpa [line,add_comm] using (hasDerivAt_id (0:ℝ)).const_add t
  have hline0 : line 0=t := by simp [line]
  have hpairT : ContinuousAt (fun s : ℝ=>(c 0,line s)) 0 :=
    continuousAt_const.prodMk hline.continuousAt
  have hnearT : ∀ᶠ s in nhds 0,
      abstractUnitStateBase A (G.flow (line s) (c 0))∈(A.chart j).source ∧
      abstractStatePhaseCoordinates A j (G.flow (line s) (c 0))=H (ξ 0,line s) :=
    hpairT.eventually (by simpa only [hline0] using hEq)
  have hfunT : (fun s=>H (ξ 0,line s))=ᶠ[nhds 0]
      (fun s=>abstractStatePhaseCoordinates A j (G.flow (line s) (c 0))) := by
    filter_upwards [hnearT] with s hs
    exact hs.2.symm
  have hHDT : HasFDerivAt H D (ξ 0,line 0) := by
    rw [hline0]
    exact hHD
  have hvarT := (hHDT.comp_hasDerivAt 0 ((hasDerivAt_const (0:ℝ) (ξ 0)).prodMk hline)).congr_of_eventuallyEq hfunT.symm
  obtain ⟨hq,hv⟩ := (abstractAtlasCompleteFlowGlobalGeodesic A G (c 0) t).2 j hj
  have hphase : HasDerivAt (fun r=>abstractStatePhaseCoordinates A j (G.flow r (c 0))) W t := hq.prodMk hv
  have hphase' : HasDerivAt (fun r=>abstractStatePhaseCoordinates A j (G.flow r (c 0))) W (line 0) := by
    rw [hline0]
    exact hphase
  have htime := hphase'.scomp 0 hline
  have hDT : D (0,1)=W := by
    apply hvarT.unique
    simpa [line] using htime
  have he : D (deriv ξ 0,deriv T 0)=D (deriv ξ 0,0)+deriv T 0 • D (0,1) := by
    rw [←map_smul,←map_add]
    congr 1
    ext <;> simp
  rw [he,hDξ,hDT] at hvar
  exact hvar

theorem abstractActualVariableTimeEndpointVariation
    (c : ℝ→AbstractManifoldUnitState A) (hc : AbstractSmoothInitialFamily A c)
    (T : ℝ→ℝ) (hT : DifferentiableAt ℝ T 0)
    (j : I) (hj : abstractUnitStateBase A (G.flow (T 0) (c 0))∈(A.chart j).source) :
    let t := T 0
    let y := G.flow t (c 0)
    let J := abstractActualInitialJacobi A G c
    let V := abstractStateVelocity A j y
    HasDerivAt (fun s=>abstractStatePosition A j (G.flow (T s) (c s)))
      (abstractTangentCoordinateVelocity A j (J t)+deriv T 0 • V) 0 ∧
    HasDerivAt (fun s=>abstractStateVelocity A j (G.flow (T s) (c s)))
      (deriv (fun r=>abstractTangentCoordinateVelocity A j (J r)) t+
       deriv T 0 • ((-2:ℝ) • spray (abstractAtlasEnergy A j) (abstractStatePosition A j y) V)) 0 := by
  let t := T 0
  let y := G.flow t (c 0)
  let J := abstractActualInitialJacobi A G c
  let V := abstractStateVelocity A j y
  have h := abstractActualVariableTimePhaseVariation A G c hc T hT j hj
  have he := abstractActualInitialJacobiCoordinate A G c hc j t hj
  have h' := (abstractActualInitialJacobiChartRates A G c hc j t hj).1.deriv
  refine ⟨?_,?_⟩
  · rw [he]
    exact h.fst
  · rw [h']
    exact h.snd

end
end HomogeneousRanders
