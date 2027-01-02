import HomogeneousRanders.ActualSphereActionMatrixSubgroupChart
import Mathlib.Topology.Algebra.Constructions

/-! The actual finite product of faithful Haar eigenspace
representations is a single finite-dimensional real normed
endomorphism algebra. Its unit-valued representation is
continuous and injective, and its compact image is closed
even in the ambient algebra. Thus the proved local matrix
subgroup chart applies to the genuine isometry group. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology

def actualPiUnits {I:Type*} (R:I→Type*) [∀ i,Monoid (R i)] :
    (∀ i,(R i)ˣ)→*(∀ i,R i)ˣ where
  toFun u:=
    {val:=fun i=>(u i).val
     inv:=fun i=>((u i)⁻¹: (R i)ˣ).val
     val_inv:=by funext i;exact (u i).val_inv
     inv_val:=by funext i;exact (u i).inv_val}
  map_one':=by apply Units.ext;funext i;rfl
  map_mul':=by intro u v;apply Units.ext;funext i;rfl

theorem actualPiUnits_injective {I:Type*} (R:I→Type*) [∀ i,Monoid (R i)]:
    Function.Injective (actualPiUnits R):=by
  intro u v h
  funext i
  apply Units.ext
  exact congrFun (congrArg Units.val h) i

theorem actualPiUnits_continuous {I:Type*} (R:I→Type*) [∀ i,Monoid (R i)] [∀ i,TopologicalSpace (R i)]:
    Continuous (actualPiUnits R):=by
  apply Units.continuous_iff.mpr
  constructor
  · exact continuous_pi fun i=>Units.continuous_val.comp (continuous_apply i)
  · exact continuous_pi fun i=>Units.continuous_coe_inv.comp (continuous_apply i)

structure ActualFiniteMatrixEmbedding (G:Type*) [Group G] [TopologicalSpace G] where
  A:Type*
  [ringA:NormedRing A]
  [algebraA:NormedAlgebra ℝ A]
  [completeA:CompleteSpace A]
  [finiteA:FiniteDimensional ℝ A]
  φ:G→*Aˣ
  continuousφ:Continuous φ
  injectiveφ:Function.Injective φ

attribute [instance] ActualFiniteMatrixEmbedding.ringA ActualFiniteMatrixEmbedding.algebraA
  ActualFiniteMatrixEmbedding.completeA ActualFiniteMatrixEmbedding.finiteA

section
universe u v w

theorem actualFiniteMatrixEmbedding_resize {G : Type u} [Group G] [TopologicalSpace G]
    (D : ActualFiniteMatrixEmbedding.{u,v} G) :
    Nonempty (ActualFiniteMatrixEmbedding.{u,w} G) := by
  let E := ULift.{w} (Fin (Module.finrank ℝ D.A)) → ℝ
  have hr : Module.finrank ℝ D.A = Module.finrank ℝ E := by
    simp [E]
  let e : D.A ≃L[ℝ] E := (LinearEquiv.ofFinrankEq D.A E hr).toContinuousLinearEquiv
  let T := e.arrowCongr e
  let L := ContinuousLinearMap.mul ℝ D.A
  let f : D.A →* (E →L[ℝ] E) :=
    { toFun := fun a => T (L a)
      map_one' := by
        apply ContinuousLinearMap.ext
        intro x
        change e (1 * e.symm x) = x
        simp
      map_mul' := by
        intro a b
        apply ContinuousLinearMap.ext
        intro x
        change e (a * b * e.symm x) = e (a * e.symm (e (b * e.symm x)))
        rw [e.symm_apply_apply, mul_assoc] }
  have hc : Continuous f := T.continuous.comp L.continuous
  have hi : Function.Injective f := by
    intro a b hab
    have h : L a = L b := T.injective hab
    have h1 := congrArg (fun g : D.A →L[ℝ] D.A => g 1) h
    change a * 1 = b * 1 at h1
    simpa using h1
  refine ⟨{ A := E →L[ℝ] E
            φ := (Units.map f).comp D.φ
            continuousφ := (Units.continuous_map hc).comp D.continuousφ
            injectiveφ := ?_ }⟩
  intro x y h
  apply D.injectiveφ
  apply Units.ext
  apply hi
  exact congrArg Units.val h

theorem actualFiniteMatrixEmbedding_pi {G : Type u} [Group G] [TopologicalSpace G]
    {J : Type v} [Fintype J] (E : J → Type v)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, CompleteSpace (E i)]
    (φ : G →* (∀ i, (E i →L[ℝ] E i)ˣ)) (hc : Continuous φ) (hi : Function.Injective φ) :
    Nonempty (ActualFiniteMatrixEmbedding.{u,w} G) := by
  let R := fun i : J => (E i →L[ℝ] E i)
  let ψ : G →* (∀ i, R i)ˣ := (actualPiUnits R).comp φ
  have hψ : Continuous ψ := (actualPiUnits_continuous R).comp hc
  have hψI : Function.Injective ψ := (actualPiUnits_injective R).comp hi
  exact actualFiniteMatrixEmbedding_resize {A:=∀ i, R i, φ:=ψ, continuousφ:=hψ, injectiveφ:=hψI}

end

theorem actualFiniteMatrixEmbedding_valueClosed {G:Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] (D:ActualFiniteMatrixEmbedding G):
    IsClosed (actualMatrixSubgroupValues D.φ.range):=by
  have he:actualMatrixSubgroupValues D.φ.range=Set.range (fun g:G=>(D.φ g).val):=by
    ext a
    constructor
    · rintro ⟨u,rfl⟩
      obtain ⟨g,hg⟩:=u.property
      exact ⟨g,congrArg Units.val hg⟩
    · rintro ⟨g,rfl⟩
      exact ⟨⟨D.φ g,⟨g,rfl⟩⟩,rfl⟩
  rw [he]
  exact (isCompact_range (Units.continuous_val.comp D.continuousφ)).isClosed

def actualFiniteMatrixEmbedding_homeomorph {G:Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] (D:ActualFiniteMatrixEmbedding G):
    G≃ₜactualMatrixSubgroupValues D.φ.range:=by
  let f:=fun g:G=>(⟨(D.φ g).val,⟨⟨D.φ g,⟨g,rfl⟩⟩,rfl⟩⟩:actualMatrixSubgroupValues D.φ.range)
  have hf:Continuous f:=(Units.continuous_val.comp D.continuousφ).subtype_mk _
  have hbij:Function.Bijective f:=by
    constructor
    · intro g h he
      apply D.injectiveφ
      exact Units.ext (congrArg Subtype.val he)
    · intro a
      obtain ⟨u,hu⟩:=a.property
      obtain ⟨g,hg⟩:=u.property
      exact ⟨g,Subtype.ext ((congrArg Units.val hg).trans hu)⟩
  exact (show Continuous (Equiv.ofBijective f hbij) from hf).homeoOfEquivCompactToT2

theorem actualCompactNSS_finiteMatrixEmbedding {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    (U:Set G) (hU:IsOpen U) (h1:(1:G)∈U) (hNSS:∀ H:Subgroup G,(H:Set G)⊆U→H=⊥):
    Nonempty (ActualFiniteMatrixEmbedding G):=by
  letI:MeasurableSpace G:=borel G
  letI:BorelSpace G:=⟨rfl⟩
  let K:TopologicalSpace.PositiveCompacts G:=⟨⟨univ,isCompact_univ⟩,by simp⟩
  let μ:=Measure.haarMeasure K
  letI:IsProbabilityMeasure μ:=⟨Measure.haarMeasure_self⟩
  let I:={a:G//a≠1}
  let V:=fun a:I=>actualHaarSeparatingSpace μ a.val (actualHaarSeparatingDatum_choose μ a)
  obtain ⟨J,φ,hφ⟩:=actualCompactNSS_Haar_finiteClosedEmbedding μ U hU h1 hNSS
  letI:∀ i:J,FiniteDimensional ℝ (V i.val):=fun i=>
    actualHaarSeparatingSpace_finite μ i.val.val (actualHaarSeparatingDatum_choose μ i.val)
  letI:∀ i:J,CompleteSpace (V i.val):=fun i=>by infer_instance
  letI : ∀ i : J, NormedAddCommGroup (V i.val) := fun i => by infer_instance
  letI : ∀ i : J, NormedSpace ℝ (V i.val) := fun i => by infer_instance
  exact actualFiniteMatrixEmbedding_pi (fun i : J => ↥(V i.val)) φ hφ.continuous hφ.injective

theorem actualIsometryGroup_finiteMatrixEmbedding {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F) (x:RoundSphereType n):
    letI:=actualIsometryGroupTopology F
    Nonempty (ActualFiniteMatrixEmbedding (ActualFinslerIsometryGroup F)):=by
  letI:=actualIsometryGroupTopology F
  letI:=actualIsometryGroup_T2 F
  letI:=actualIsometryGroup_compact hn P hShort
  letI:=actualIsometryGroup_topological hn P hShort
  letI:=actualIsometryGroup_secondCountable hn P hShort x
  obtain ⟨U,hU,h1,hNSS⟩:=actualIsometryNoSmallSubgroups hn P hShort
  exact actualCompactNSS_finiteMatrixEmbedding U hU h1 hNSS

end
end HomogeneousRanders
