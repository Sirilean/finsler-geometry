import HomogeneousRanders.AbstractGaugeCompactCollapse
import HomogeneousRanders.SphereCoveringNoReturn

/-! The terminal collar construction for an arbitrary Hausdorff
target, rather than assuming the target is a sphere in advance.
The only geometric inputs are the actual terminal indicatrix
bijection and reverse exponential chart with the true complementary
radius. The compact disk uses the tangent gauge alone. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Topology
variable {n : ℕ}

def abstractGaugeComplement (G H : CollapseGauge n) (T : ℝ)
    (terminal : AbstractGaugeUnit G→AbstractGaugeUnit H)
    (v : CollapseGaugeDisk G T) (hv : 0<G.N v.val) : Vec (Fin n) :=
  (T-G.N v.val) • (terminal (abstractGaugeNormalize G v.val hv)).val

theorem abstractGaugeComplementNorm (G H : CollapseGauge n) (T : ℝ)
    (terminal : AbstractGaugeUnit G→AbstractGaugeUnit H)
    (v : CollapseGaugeDisk G T) (hv : 0<G.N v.val) :
    H.N (abstractGaugeComplement G H T terminal v hv)=T-G.N v.val := by
  unfold abstractGaugeComplement
  rw [abstractGaugeScaleNonneg H _ _ (sub_nonneg.mpr v.property),(terminal _).property,mul_one]

theorem abstractGaugeComplementEqual (G H : CollapseGauge n) (T : ℝ)
    (terminal : AbstractGaugeUnit G→AbstractGaugeUnit H) (hi : Injective terminal)
    (v w : CollapseGaugeDisk G T) (hv : 0<G.N v.val) (hw : 0<G.N w.val)
    (he : abstractGaugeComplement G H T terminal v hv=abstractGaugeComplement G H T terminal w hw) :
    v=w ∨ (G.N v.val=T ∧ G.N w.val=T) := by
  have hnorm : G.N v.val=G.N w.val := by
    have h := congrArg H.N he
    rw [abstractGaugeComplementNorm,abstractGaugeComplementNorm] at h
    linarith
  by_cases hB : G.N v.val=T
  · exact Or.inr ⟨hB,hnorm.symm.trans hB⟩
  · have hp : 0<T-G.N v.val := sub_pos.mpr (lt_of_le_of_ne v.property hB)
    have ht : abstractGaugeNormalize G v.val hv=abstractGaugeNormalize G w.val hw := by
      apply hi
      apply Subtype.ext
      unfold abstractGaugeComplement at he
      rw [←hnorm] at he
      have h := congrArg (fun z : Vec (Fin n)=>(T-G.N v.val)⁻¹ • z) he
      simpa only [smul_smul,inv_mul_cancel₀ hp.ne',one_smul] using h
    exact Or.inl (Subtype.ext (calc
      v.val=G.N v.val • (abstractGaugeNormalize G v.val hv).val :=
        (abstractGaugeNormalizeReconstruct G v.val hv).symm
      _=G.N w.val • (abstractGaugeNormalize G w.val hw).val := by rw [ht,hnorm]
      _=w.val := abstractGaugeNormalizeReconstruct G w.val hw))

theorem abstractGaugeComplementSurjectiveSmall (hn : 1≤n)
    (G H : CollapseGauge n) (T δ : ℝ) (_hδ : 0<δ) (hδT : δ<T)
    (terminal : AbstractGaugeUnit G→AbstractGaugeUnit H) (hs : Surjective terminal)
    (w : Vec (Fin n)) (hw : H.N w≤δ) :
    ∃ v : CollapseGaugeDisk G T,∃ hv : 0<G.N v.val,
      G.N v.val=T-H.N w ∧ abstractGaugeComplement G H T terminal v hv=w := by
  let r := T-H.N w
  have hr : 0<r := by dsimp [r];linarith
  have hrt : r≤T := sub_le_self _ (H.nonneg w)
  by_cases h0 : w=0
  · let u : AbstractGaugeUnit G := Classical.choice (abstractGaugeUnitNonempty hn G)
    let v : CollapseGaugeDisk G T :=
      ⟨r • u.val,by rw [G.homogeneousN _ _ hr,u.property,mul_one];exact hrt⟩
    have hn' : G.N v.val=r := by
      change G.N (r • u.val)=r
      rw [G.homogeneousN _ _ hr,u.property,mul_one]
    have hv : 0<G.N v.val := by rwa [hn']
    refine ⟨v,hv,hn',?_⟩
    unfold abstractGaugeComplement
    rw [hn']
    have hz : T-r=0 := by dsimp [r];rw [h0,H.zeroN];ring
    rw [hz,zero_smul,h0]
  · have hp := H.positiveN w h0
    obtain ⟨u,hu⟩ := hs (abstractGaugeNormalize H w hp)
    let v : CollapseGaugeDisk G T :=
      ⟨r • u.val,by rw [G.homogeneousN _ _ hr,u.property,mul_one];exact hrt⟩
    have hn' : G.N v.val=r := by
      change G.N (r • u.val)=r
      rw [G.homogeneousN _ _ hr,u.property,mul_one]
    have hv : 0<G.N v.val := by rwa [hn']
    refine ⟨v,hv,hn',?_⟩
    unfold abstractGaugeComplement
    rw [hn',show abstractGaugeNormalize G v.val hv=u from abstractGaugeNormalizeScale G u r hr hv,hu]
    have he : T-r=H.N w := by dsimp [r];ring
    rw [he,abstractGaugeNormalizeReconstruct]

section ArbitraryTarget
variable {X : Type*} [TopologicalSpace X] [T2Space X]
  (G : CollapseGauge n) (T : ℝ)
  (ex : CollapseGaugeDisk G T→X)
  (hBoundary : ∀ v w,G.N v.val=T→G.N w.val=T→ex v=ex w)

def abstractGaugeEndpointDescend : CollapseGaugeQuotient G T→X :=
  Quotient.lift ex (by
    intro v w he
    rcases he with rfl|⟨hv,hw⟩
    · rfl
    · exact hBoundary v w hv hw)

omit [T2Space X] in
theorem abstractGaugeEndpointContinuous (hc : Continuous ex) :
    Continuous (abstractGaugeEndpointDescend G T ex hBoundary) :=
  hc.quotient_lift _

/-- Local homeomorphism at the collapsed boundary, to an arbitrary
Hausdorff target. This is a compact collar argument, with the true
reverse tangent-coordinate map. -/
theorem abstractGaugeBoundaryLocalHomeomorph
    (hn : 1≤n) (hT : 0<T) (hc : Continuous ex)
    (H : CollapseGauge n) (ε : ℝ) (hε : 0<ε)
    (reverseExp : Vec (Fin n)→X)
    (hReverseOpen : IsOpenEmbedding ({w : Vec (Fin n) | H.N w<ε}.restrict reverseExp))
    (terminal : AbstractGaugeUnit G→AbstractGaugeUnit H) (hterminal : Bijective terminal)
    (hReverse : ∀ (v : CollapseGaugeDisk G T) (hv : 0<G.N v.val),
      ex v=reverseExp (abstractGaugeComplement G H T terminal v hv)) :
    IsLocalHomeomorphOn (abstractGaugeEndpointDescend G T ex hBoundary)
      {q | abstractGaugeRadius G T q=T} := by
  letI : CompactSpace (CollapseGaugeDisk G T) :=
    isCompact_iff_compactSpace.mp (abstractGaugeDiskCompact hn G T)
  letI : CompactSpace (CollapseGaugeQuotient G T) := inferInstance
  let R := abstractGaugeRadius G T
  let f := abstractGaugeEndpointDescend G T ex hBoundary
  let δ := min (T/2) (ε/2)
  have hδ : 0<δ := lt_min (by positivity) (by positivity)
  have hδT : δ<T := (min_le_left _ _).trans_lt (by linarith)
  have hδε : δ<ε := (min_le_right _ _).trans_lt (by linarith)
  have hR : Continuous R := abstractGaugeRadiusContinuous G T
  have hf : Continuous f := abstractGaugeEndpointContinuous G T ex hBoundary hc
  let C : Set (CollapseGaugeQuotient G T) := {q | T-δ≤R q}
  let U : Set (CollapseGaugeQuotient G T) := {q | T-δ<R q}
  have hC : IsClosed C := isClosed_le continuous_const hR
  have hU : IsOpen U := isOpen_lt continuous_const hR
  have hUC : U⊆C := fun q h => le_of_lt (show T-δ < R q from h)
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC.isCompact
  have hInj : InjOn f C := by
    intro a ha b hb hab
    obtain ⟨v,rfl⟩ := Quotient.exists_rep a
    obtain ⟨w,rfl⟩ := Quotient.exists_rep b
    change T-δ≤G.N v.val at ha
    change T-δ≤G.N w.val at hb
    have hv : 0<G.N v.val := by linarith
    have hw : 0<G.N w.val := by linarith
    change ex v=ex w at hab
    rw [hReverse v hv,hReverse w hw] at hab
    have hv' : H.N (abstractGaugeComplement G H T terminal v hv)<ε := by
      rw [abstractGaugeComplementNorm];linarith
    have hw' : H.N (abstractGaugeComplement G H T terminal w hw)<ε := by
      rw [abstractGaugeComplementNorm];linarith
    have he := hReverseOpen.injective (a₁:=⟨_,hv'⟩) (a₂:=⟨_,hw'⟩) hab
    exact Quotient.sound (abstractGaugeComplementEqual G H T terminal hterminal.1 v w hv hw
      (congrArg Subtype.val he))
  have heC : IsEmbedding (C.restrict f) :=
    ((hf.comp continuous_subtype_val).isClosedEmbedding (Set.injOn_iff_injective.mp hInj)).toIsEmbedding
  have heU : IsEmbedding (U.restrict f) := heC.comp (IsEmbedding.inclusion hUC)
  let V : Set (Vec (Fin n)) := {w | H.N w<δ}
  have hV : IsOpen V := isOpen_lt H.continuousN continuous_const
  let W : Set (Vec (Fin n)) := {w | H.N w<ε}
  have hVW : V⊆W := fun _ hw=>hw.trans hδε
  have heV : IsOpenEmbedding (V.restrict reverseExp) :=
    hReverseOpen.comp ⟨IsEmbedding.inclusion hVW,by rw [Set.range_inclusion];exact isOpen_induced hV⟩
  have hEq : range (U.restrict f)=range (V.restrict reverseExp) := by
    ext y
    constructor
    · rintro ⟨⟨q,hq⟩,rfl⟩
      obtain ⟨v,rfl⟩ := Quotient.exists_rep q
      change T-δ<G.N v.val at hq
      have hv : 0<G.N v.val := by linarith
      have hsmall : abstractGaugeComplement G H T terminal v hv∈V := by
        change H.N (abstractGaugeComplement G H T terminal v hv)<δ
        rw [abstractGaugeComplementNorm];linarith
      exact ⟨⟨_,hsmall⟩,(hReverse v hv).symm⟩
    · rintro ⟨⟨w,hw⟩,rfl⟩
      change H.N w<δ at hw
      obtain ⟨v,hv,hr,he⟩ := abstractGaugeComplementSurjectiveSmall hn G H T δ hδ hδT
        terminal hterminal.2 w hw.le
      have hsmall : Quotient.mk (collapseGaugeSetoid G T) v∈U := by
        change T-δ<G.N v.val
        rw [hr];linarith
      exact ⟨⟨_,hsmall⟩,(hReverse v hv).trans (congrArg reverseExp he)⟩
  rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
  intro q hq
  change R q=T at hq
  refine ⟨U,hU.mem_nhds ?_,⟨heU,?_⟩⟩
  · change T-δ<R q
    rw [hq];linarith
  · rw [hEq];exact heV.isOpen_range

end ArbitraryTarget
end
end HomogeneousRanders
