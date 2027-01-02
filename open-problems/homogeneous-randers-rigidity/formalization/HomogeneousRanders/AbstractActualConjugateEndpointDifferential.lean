import HomogeneousRanders.AbstractActualVariableTimeVariation

/-! At an actual scalar conjugate endpoint, every genuine fixed-base
initial angular derivative of position is zero. For a time-varying
endpoint its remaining derivative is exactly terminal velocity times
the time derivative. A nonzero initial angular direction cannot be
annihilated by the terminal-velocity derivative when time derivative
is zero. These are the exact rank-one common-time obstruction inputs. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))

theorem abstractActualConjugateEndpointDifferential
    (hn : 2≤n) (hK : AbstractAtlasScalarFlag A)
    (c : ℝ→AbstractManifoldUnitState A) (hc : AbstractSmoothInitialFamily A c)
    (hbase : ∀ᶠ s in nhds 0,abstractUnitStateBase A (c s)=abstractUnitStateBase A (c 0))
    (T : ℝ→ℝ) (hT : DifferentiableAt ℝ T 0)
    (hConj : AbstractAtlasConjugateAt A (fun r=>G.flow r (c 0)) (T 0))
    (i j : I) (hi : abstractUnitStateBase A (G.flow 0 (c 0))∈(A.chart i).source)
    (hj : abstractUnitStateBase A (G.flow (T 0) (c 0))∈(A.chart j).source) :
    let E := fun s=>abstractStatePosition A j (G.flow (T s) (c s))
    let U := fun s=>abstractStateVelocity A j (G.flow (T s) (c s))
    HasDerivAt E (deriv T 0 • U 0) 0 ∧ DifferentiableAt ℝ U 0 ∧
      (deriv T 0=0→deriv U 0=0→deriv (fun s=>abstractStateVelocity A i (c s)) 0=0) := by
  let γ := fun r=>G.flow r (c 0)
  let J := abstractActualInitialJacobi A G c
  let E := fun s=>abstractStatePosition A j (G.flow (T s) (c s))
  let U := fun s=>abstractStateVelocity A j (G.flow (T s) (c s))
  let κ := fun r=>abstractActualStateScalar A (γ r)
  obtain ⟨f,fp,g,gp,hf0,hfp0,hg0,hgp0,hf,hfp,hg,hgp,hW,hIff⟩ :=
    abstractActualScalarConjugateIff A G hn hK (c 0)
  have hgt := (hIff (T 0)).mp hConj
  obtain ⟨hJ,hzero⟩ := abstractActualFixedBaseNormalJacobi A G c hc hbase
  have hγ := abstractAtlasCompleteFlowGlobalGeodesic A G (c 0)
  have hκ := abstractActualScalarAlongCompleteFlow A G hn hK (c 0)
  have hG := abstractScalarJacobiZeroGramExpansion A γ J hγ hJ κ f fp g gp hκ
    hf0 hfp0 hg0 hgp0 hf hfp hg hgp hW hzero i hi (T 0)
  have hzeroT : abstractNormalJacobiZeroAt A γ J (T 0) := by
    apply (abstractNormalJacobiGramZeroIff A γ J hJ (T 0)).mp
    change abstractScalarJacobiGram A γ J (T 0)=0
    rw [hG.1,hgt,zero_pow (by decide : (2:ℕ)≠0),zero_mul]
  obtain ⟨hE,hU⟩ := abstractActualVariableTimeEndpointVariation A G c hc T hT j hj
  rw [hzeroT j hj,zero_add] at hE
  refine ⟨hE,hU.differentiableAt,?_⟩
  intro ht hu
  have hJt : deriv (fun r=>abstractTangentCoordinateVelocity A j (J r)) (T 0)=0 := by
    have h := hU.deriv
    rw [show deriv U 0=0 from hu,ht,zero_smul,add_zero] at h
    exact h.symm
  by_contra hN
  have h := abstractActualScalarFixedBaseVariationZeroIff A G c hc hbase κ f fp g gp hκ
    hf0 hfp0 hg0 hgp0 hf hfp hg hgp hW i hi hN
  exact h.2 (T 0) hgt j hj hJt

end
end HomogeneousRanders
