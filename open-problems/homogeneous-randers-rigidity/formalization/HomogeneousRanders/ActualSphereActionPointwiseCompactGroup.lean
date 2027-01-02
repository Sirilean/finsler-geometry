import HomogeneousRanders.ActualSphereActionJetJointEvaluation

/-! The genuine smooth isometry permutations form a compact
Hausdorff topological group in their pointwise-value topology.
The continuous inverse to the one-jet/value correspondence
comes from compactness and Hausdorffness, not an isometry
classification. Multiplication and inversion are then the
ordinary operations of these actual permutations. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff

def actualIsometryPointValues {n:ℕ} {F:SphereMetric (Fin (n+1))}
    (A:ActualFinslerIsometryGroup F):RoundSphereType n→RoundSphereType n:=A.val

abbrev ActualSphereValueSpace {n:ℕ} (F:SphereMetric (Fin (n+1))) :=
  Set.range (actualIsometryPointValues (F:=F))

def actualIsometryValueEquiv {n:ℕ} (F:SphereMetric (Fin (n+1))):
    ActualFinslerIsometryGroup F≃ActualSphereValueSpace F:=
  Equiv.ofBijective (fun A=>⟨actualIsometryPointValues A,⟨A,rfl⟩⟩)
    ⟨fun A B h=>actualFinslerIsometryGroup_effective F A B (fun x=>congrFun (congrArg Subtype.val h) x),
      fun v=>by obtain ⟨A,hA⟩:=v.property;exact ⟨A,Subtype.ext hA⟩⟩

def actualJetValueMap {n:ℕ} (hn:1<n) {F:SphereMetric (Fin (n+1))}
    {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F)
    (J:ActualSphereJetClosureType F):ActualSphereValueSpace F:=
  ⟨sphereJetPoint J.val J.property,by
    let D:=sphereJetDiffeomorphism hn P hShort J.val J.property
    let A:ActualFinslerIsometryGroup F:=
      ⟨actualSpherePermutation D,D,sphereJetDiffeomorphism_isometry hn P hShort J.val J.property,rfl⟩
    refine ⟨A,?_⟩
    funext x
    apply Subtype.ext
    exact sphereJetAmbientMap_onSphere J.val J.property x⟩

theorem actualJetValueMap_continuous {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F):
    Continuous (actualJetValueMap hn P hShort):=by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro x
  exact (actualSphereJetEvaluation_continuous hn P hShort).comp (continuous_id.prodMk continuous_const)

theorem actualJetValueMap_bijective {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F):
    Function.Bijective (actualJetValueMap hn P hShort):=by
  constructor
  · intro J K hJK
    obtain ⟨A,hA⟩:=actualIsometryJetClosure_realizes hn P hShort J.val J.property
    obtain ⟨B,hB⟩:=actualIsometryJetClosure_realizes hn P hShort K.val K.property
    have he:∀ x:RoundSphereType n,A.val x=B.val x:=by
      intro x
      apply Subtype.ext
      rw [←actualIsometryJetField_value A x,←actualIsometryJetField_value B x,hA,hB]
      exact congrArg Subtype.val (congrFun (congrArg Subtype.val hJK) x)
    have hab:=actualFinslerIsometryGroup_effective F A B he
    rw [hab] at hA
    apply Subtype.ext
    exact hA.symm.trans hB
  · intro v
    obtain ⟨A,hA⟩:=v.property
    refine ⟨⟨actualIsometryJetField A,subset_closure ⟨A,rfl⟩⟩,?_⟩
    apply Subtype.ext
    funext x
    apply Subtype.ext
    exact congrArg Subtype.val (congrFun hA x)

def actualJetValueHomeomorph {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F):
    ActualSphereJetClosureType F≃ₜActualSphereValueSpace F:=by
  letI:CompactSpace (ActualSphereJetClosureType F):=isCompact_iff_compactSpace.mp (actualIsometryJetClosureCompact hn F)
  let e:=Equiv.ofBijective (actualJetValueMap hn P hShort) (actualJetValueMap_bijective hn P hShort)
  exact (show Continuous e from actualJetValueMap_continuous hn P hShort).homeoOfEquivCompactToT2

theorem actualSphereValueSpace_compact {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F):
    CompactSpace (ActualSphereValueSpace F):=by
  letI:CompactSpace (ActualSphereJetClosureType F):=isCompact_iff_compactSpace.mp (actualIsometryJetClosureCompact hn F)
  let e := actualJetValueHomeomorph hn P hShort
  exact ⟨by rw [←e.surjective.range_eq]; exact isCompact_range e.continuous⟩

theorem actualSphereValueEvaluation_continuous {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F):
    Continuous (fun p:ActualSphereValueSpace F×RoundSphereType n=>p.1.val p.2):=by
  let H:=actualJetValueHomeomorph hn P hShort
  have h: (fun p:ActualSphereValueSpace F×RoundSphereType n=>p.1.val p.2)=
      actualSphereJetEvaluation ∘ (fun p:ActualSphereValueSpace F×RoundSphereType n=>(H.symm p.1,p.2)):=by
    funext p
    exact (congrFun (congrArg Subtype.val (H.apply_symm_apply p.1)) p.2).symm
  rw [h]
  exact (actualSphereJetEvaluation_continuous hn P hShort).comp ((H.symm.continuous.comp continuous_fst).prodMk continuous_snd)

def actualSphereValueMultiply {n:ℕ} {F:SphereMetric (Fin (n+1))}
    (a b:ActualSphereValueSpace F):ActualSphereValueSpace F:=
  actualIsometryValueEquiv F ((actualIsometryValueEquiv F).symm a*(actualIsometryValueEquiv F).symm b)

def actualSphereValueInverse {n:ℕ} {F:SphereMetric (Fin (n+1))}
    (a:ActualSphereValueSpace F):ActualSphereValueSpace F:=
  actualIsometryValueEquiv F (((actualIsometryValueEquiv F).symm a)⁻¹)

theorem actualSphereValueMultiply_apply {n:ℕ} {F:SphereMetric (Fin (n+1))}
    (a b:ActualSphereValueSpace F) (x:RoundSphereType n):
    (actualSphereValueMultiply a b).val x=a.val (b.val x):=by
  let E:=actualIsometryValueEquiv F
  have ha:actualIsometryPointValues (E.symm a)=a.val:=congrArg Subtype.val (E.apply_symm_apply a)
  have hb:actualIsometryPointValues (E.symm b)=b.val:=congrArg Subtype.val (E.apply_symm_apply b)
  change actualIsometryPointValues (E.symm a) (actualIsometryPointValues (E.symm b) x)=_
  rw [ha,hb]

theorem actualSphereValueMultiply_continuous {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F):
    Continuous (fun p:ActualSphereValueSpace F×ActualSphereValueSpace F=>actualSphereValueMultiply p.1 p.2):=by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro x
  change Continuous (fun p:ActualSphereValueSpace F×ActualSphereValueSpace F => (actualSphereValueMultiply p.1 p.2).val x)
  simp only [actualSphereValueMultiply_apply]
  let h:=actualSphereValueEvaluation_continuous hn P hShort
  exact h.comp (continuous_fst.prodMk (h.comp (continuous_snd.prodMk continuous_const)))

theorem actualSphereValueInverse_graph {n:ℕ} {F:SphereMetric (Fin (n+1))}
    (a b:ActualSphereValueSpace F):
    actualSphereValueInverse a=b↔∀ x:RoundSphereType n,a.val (b.val x)=x:=by
  let E:=actualIsometryValueEquiv F
  have H:actualSphereValueMultiply a b=E 1 ↔ ∀ x:RoundSphereType n,a.val (b.val x)=x:=by
    constructor
    · intro h x
      rw [←actualSphereValueMultiply_apply]
      exact congrFun (congrArg Subtype.val h) x
    · intro h
      apply Subtype.ext
      funext x
      rw [actualSphereValueMultiply_apply]
      exact h x
  rw [←H]
  change E ((E.symm a)⁻¹)=b ↔ E ((E.symm a)*(E.symm b))=E 1
  constructor
  · intro h
    rw [←h,E.symm_apply_apply,mul_inv_cancel]
  · intro h
    have hh:(E.symm a)*(E.symm b)=1:=E.injective h
    have hInv:(E.symm a)⁻¹=E.symm b:=by
      calc
        (E.symm a)⁻¹=(E.symm a)⁻¹*1:=by rw [mul_one]
        _=(E.symm a)⁻¹*((E.symm a)*(E.symm b)):=by rw [hh]
        _=E.symm b:=by rw [←mul_assoc,inv_mul_cancel,one_mul]
    rw [hInv,E.apply_symm_apply]

theorem actualSphereValueInverse_continuous {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F):
    Continuous (actualSphereValueInverse (F:=F)):=by
  letI:=actualSphereValueSpace_compact hn P hShort
  have he:{p:ActualSphereValueSpace F×ActualSphereValueSpace F|p.2=actualSphereValueInverse p.1}=
      {p|actualSphereValueMultiply p.1 p.2=actualIsometryValueEquiv F 1}:=by
    ext p
    rw [Set.mem_setOf_eq,Set.mem_setOf_eq,eq_comm,actualSphereValueInverse_graph]
    constructor
    · intro h
      apply Subtype.ext
      funext x
      rw [actualSphereValueMultiply_apply]
      exact h x
    · intro h x
      rw [←actualSphereValueMultiply_apply]
      exact congrFun (congrArg Subtype.val h) x
  have hg : IsClosed {p:ActualSphereValueSpace F×ActualSphereValueSpace F|p.2=actualSphereValueInverse p.1} := by
    rw [he]
    exact isClosed_eq (actualSphereValueMultiply_continuous hn P hShort) continuous_const
  rw [continuous_iff_isClosed]
  intro s hs
  have h := isClosedMap_fst_of_compactSpace _ (hg.inter (hs.preimage continuous_snd))
  convert h using 1
  ext a
  constructor
  · intro ha; exact ⟨(a,actualSphereValueInverse a),⟨rfl,ha⟩,rfl⟩
  · rintro ⟨⟨b,c⟩,⟨heq,hc⟩,rfl⟩
    change c = actualSphereValueInverse b at heq
    change actualSphereValueInverse b ∈ s
    rw [← heq]
    exact hc

end
end HomogeneousRanders
