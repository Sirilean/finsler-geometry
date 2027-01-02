import HomogeneousRanders.AbstractActualScalarBillerClassification

/-! Original positive-scalar (or one conjugate direction) general
manifold conclusion, at the explicit pure classical sphere-action
boundary. Curvature is transferred back through true coordinate
energy identities and the actual covering atlas. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v w
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)

theorem abstractActualRoundConstantFlagReverse
    (D : AbstractRoundAtlasDiffeomorphism A) (κ : ℝ)
    (hK : ConstantFlag n (abstractActualRoundSphereMetric A D) κ) :
    AbstractAtlasConstantFlag A κ := by
  intro i q v hq hv
  let x := D.base ((A.chart i).symm q)
  obtain ⟨s,hs,hxs⟩ := actualStereoTwoCover x
  have hdom : q∈abstractRoundPulledDomain A D i s := ⟨hq,hxs⟩
  exact (abstractRoundPulledChartFlag A D i s hs q v hdom κ).mp
    (hK.2 (abstractRoundPulledSphereChart A D i s hs) q v hdom hv)

variable {E : Type w} [TopologicalSpace E] [T2Space E] [SimplyConnectedSpace E]
  (p : E→M) (hp : IsCoveringMap p)
local notation "hLocal" => abstractCoveringLocalHomeomorph hp
local notation "B" => abstractPullbackFinslerAtlas A p hLocal

theorem abstractActualCoverConstantFlagReverse (hSurj : Surjective p) (κ : ℝ)
    (hK : AbstractAtlasConstantFlag B κ) : AbstractAtlasConstantFlag A κ := by
  have _originalSimplyConnected : SimplyConnectedSpace E := inferInstance
  intro i q v hq hv
  obtain ⟨x,hx⟩ := hSurj ((A.chart i).symm q)
  obtain ⟨sheet,hxs,hpEq⟩ := hLocal x
  let j : AbstractCoverAtlasIndex A p := ⟨i,sheet,hpEq⟩
  have htarget : (A.chart i).symm q∈sheet.target := by
    rw [←hx,hpEq]
    exact sheet.map_source hxs
  have hqB : q∈((B).chart j).target := ⟨hq,htarget⟩
  exact hK j q v hqB hv

theorem abstractActualScalarFirstConjugateClassification
    (hClass : ClassicalBillerLinearModelGoal.{w}) (hn : 3≤n)
    (hK : AbstractAtlasScalarFlag A) (hH : AbstractAtlasHomogeneous A)
    (hSurj : Surjective p)
    (G : AbstractActualCompleteFlow (AbstractAtlasGeo A)) (z₀ : AbstractManifoldUnitState A)
    (T : ℝ) (hT : AbstractAtlasFirstConjugateAt A (fun r=>G.flow r z₀) T) (e₀ : E) :
    ∃ (D : AbstractRoundAtlasDiffeomorphism B) (s b : ℝ) (W : Matrix (Fin (n+1)) (Fin (n+1)) ℝ),
      0<s ∧ AbstractAtlasConstantFlag A (s^2) ∧ Skew W ∧ ConstantLength W b ∧ 0≤b ∧ b<1 ∧
      ∀ x y,OnSphere x→Tangent x y→
        support (abstractActualRoundSphereMetric B D).F x y=
          s*(roundLength y+dot y (ambientAct W x)) := by
  obtain ⟨F,hAll,⟨C⟩⟩ := abstractActualHomogeneousScalarUniversalCover A p hp hn hK hH G z₀ T hT e₀
  letI := actualCoordinateSphereCompactSpace n
  letI : CompactSpace E := isCompact_univ_iff.mp (by
    have hc : IsCompact (Set.range (C : RoundSphereType n → E)) := isCompact_range C.continuous
    rw [C.surjective.range_eq] at hc
    exact hc)
  have hE := abstractLocalPathBasisTransfer C
  have hKB := abstractPullbackAtlasScalarFlag A p hLocal hK
  obtain ⟨D,hHom,hP,hKS⟩ := abstractActualScalarBillerStandardPresentation A p hLocal
    hClass F hn hKB T hT.1 hAll hp hE hH C.symm
  let S := abstractActualRoundSphereMetric B D
  obtain ⟨s,hs,W,b,hConst,hW,hB,hb0,hb1,hSup⟩ :=
    actualStandardSphereScalarClassification n (by omega) S hHom hP hKS
  have hConstB := abstractActualRoundConstantFlagReverse B D (s^2) hConst
  have hConstA := abstractActualCoverConstantFlagReverse A p hp hSurj (s^2) hConstB
  exact ⟨D,s,b,W,hs,hConstA,hW,hB,hb0,hb1,hSup⟩

theorem abstractActualPositiveScalarClassification
    (hClass : ClassicalBillerLinearModelGoal.{w}) (hn : 3≤n)
    (hK : AbstractAtlasScalarFlag A) (hH : AbstractAtlasHomogeneous A)
    (hSurj : Surjective p) (hPos : ∀ z,0<abstractActualStateScalar A z)
    (x₀ : M) (e₀ : E) :
    ∃ (D : AbstractRoundAtlasDiffeomorphism B) (s b : ℝ) (W : Matrix (Fin (n+1)) (Fin (n+1)) ℝ),
      0<s ∧ AbstractAtlasConstantFlag A (s^2) ∧ Skew W ∧ ConstantLength W b ∧ 0≤b ∧ b<1 ∧
      ∀ x y,OnSphere x→Tangent x y→
        support (abstractActualRoundSphereMetric B D).F x y=
          s*(roundLength y+dot y (ambientAct W x)) := by
  obtain ⟨G⟩ := abstractAtlasHomogeneousComplete A (by omega : 1≤n) hH x₀
  obtain ⟨i,hi⟩ := A.cover x₀
  let q : (A.chart i).target := ⟨A.chart i x₀,(A.chart i).map_source hi⟩
  let u := Classical.choice (abstractGaugeUnitNonempty (by omega : 1≤n) (abstractAtlasGauge A i q))
  let z₀ := abstractChartUnitState A i q u
  obtain ⟨T,_,hT⟩ := abstractActualHomogeneousPositiveScalarConjugacy A G (by omega) hK hH z₀ hPos
  exact abstractActualScalarFirstConjugateClassification A p hp hClass hn hK hH hSurj G z₀ T hT e₀

theorem abstractActualSomePositiveConjugateClassification
    (hClass : ClassicalBillerLinearModelGoal.{w}) (hn : 3≤n)
    (hK : AbstractAtlasScalarFlag A) (hH : AbstractAtlasHomogeneous A)
    (hSurj : Surjective p)
    (G : AbstractActualCompleteFlow (AbstractAtlasGeo A)) (z₀ : AbstractManifoldUnitState A)
    (t : ℝ) (ht : 0<t)
    (hConj : AbstractAtlasConjugateAt A (fun r=>G.flow r z₀) t) (e₀ : E) :
    ∃ (D : AbstractRoundAtlasDiffeomorphism B) (s b : ℝ) (W : Matrix (Fin (n+1)) (Fin (n+1)) ℝ),
      0<s ∧ AbstractAtlasConstantFlag A (s^2) ∧ Skew W ∧ ConstantLength W b ∧ 0≤b ∧ b<1 ∧
      ∀ x y,OnSphere x→Tangent x y→
        support (abstractActualRoundSphereMetric B D).F x y=
          s*(roundLength y+dot y (ambientAct W x)) := by
  obtain ⟨f,fp,g,gp,hf0,hfp0,hg0,hgp0,hf,hfp,hg,hgp,hW,hIff⟩ :=
    abstractActualScalarConjugateIff A G (by omega) hK z₀
  obtain ⟨T,hT,hgT,hNo⟩ := actualFirstPositiveScalarZero g gp hg hg0 hgp0 t ht ((hIff t).mp hConj)
  have hFirst : AbstractAtlasFirstConjugateAt A (fun r=>G.flow r z₀) T :=
    ⟨hT,(hIff T).mpr hgT,fun r hr hrT hc=>hNo r hr hrT ((hIff r).mp hc)⟩
  exact abstractActualScalarFirstConjugateClassification A p hp hClass hn hK hH hSurj G z₀ T hFirst e₀

end
end HomogeneousRanders
