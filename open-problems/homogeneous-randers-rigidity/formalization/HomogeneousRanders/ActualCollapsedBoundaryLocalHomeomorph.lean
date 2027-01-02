import HomogeneousRanders.SphereCollapseDomain
import HomogeneousRanders.ActualSmoothAmbientFlowFamily

/-! The endpoint of the actual closed Finsler tangent ball is a
collapsed boundary, not a smooth ordinary chart of the exponential.
Use the terminal unit velocity, carried by the actual time-T
geodesic flow. The complementary radius is T-F(v), and its image
under the actual backward exponential is exactly the forward
endpoint of v. Compact closed collars prove a topological local
homeomorphism at the single collapsed point, without assuming
smoothness of the collapsed exponential at that point. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff

abbrev BoundaryUnitIndicatrix {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x : Vec ι) :=
  {v : Vec ι // Tangent x v ∧ F.F x v=1}

theorem boundaryNormNonnegative {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x v : Vec ι) (hx : OnSphere x) (hv : Tangent x v) :
    0≤F.F x v := by
  by_cases h : v=0
  · simp [h,F.zero x hx]
  · exact (F.positive x v hx hv h).le

theorem boundaryNormZeroIff {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x v : Vec ι) (hx : OnSphere x) (hv : Tangent x v) :
    F.F x v=0 ↔ v=0 := by
  constructor
  · intro h
    by_contra hv'
    exact (F.positive x v hx hv hv').ne' h
  · intro h
    rw [h,F.zero x hx]

def boundaryNormalize {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x v : Vec ι) (hx : OnSphere x) (hv : Tangent x v)
    (hr : 0<F.F x v) : BoundaryUnitIndicatrix F x :=
  ⟨(F.F x v)⁻¹ • v,tangentScaled x v _ hv,by
    rw [F.posHomogeneous x v _ hx hv (inv_pos.mpr hr),inv_mul_cancel₀ hr.ne']⟩

theorem boundaryNormalizeReconstruct {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x v : Vec ι) (hx : OnSphere x) (hv : Tangent x v)
    (hr : 0<F.F x v) :
    F.F x v • (boundaryNormalize F x v hx hv hr).val=v := by
  change F.F x v • ((F.F x v)⁻¹ • v)=v
  rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]

theorem boundaryUnitScaleNorm {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x : Vec ι) (hx : OnSphere x)
    (u : BoundaryUnitIndicatrix F x) (r : ℝ) (hr : 0≤r) :
    F.F x (r • u.val)=r := by
  rcases hr.eq_or_lt with h|h
  · simp [←h,F.zero x hx]
  · rw [F.posHomogeneous x u.val r hx u.property.1 h,u.property.2,mul_one]

theorem boundaryNormalizeScale {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x : Vec ι) (hx : OnSphere x)
    (u : BoundaryUnitIndicatrix F x) (r : ℝ) (hr : 0<r)
    (hp : 0<F.F x (r • u.val)) :
    boundaryNormalize F x (r • u.val) hx (tangentScaled x u.val r u.property.1) hp=u := by
  apply Subtype.ext
  change (F.F x (r • u.val))⁻¹ • (r • u.val)=u.val
  rw [boundaryUnitScaleNorm F x hx u r hr.le,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]

theorem boundaryIndicatrixNonempty {n : ℕ} (hn : 1≤n)
    (F : SphereMetric (Fin (n+1))) (hA : HasAtlas (ι:=Fin (n+1)) n)
    (x : Vec (Fin (n+1))) (hx : OnSphere x) :
    Nonempty (BoundaryUnitIndicatrix F x) := by
  obtain ⟨C,q,hq,hxq⟩ := hA x hx
  obtain ⟨p,hp,hpn⟩ := collapseChartTangentNonzero hn C q hq
  rw [hxq] at hp
  exact ⟨boundaryNormalize F x p hx hp (F.positive x p hx hp hpn)⟩

theorem actualBoundaryTangentNormContinuous {n : ℕ} (hn : 1≤n)
    (F : SphereMetric (Fin (n+1))) (hA : HasAtlas (ι:=Fin (n+1)) n)
    (x : Vec (Fin (n+1))) (hx : OnSphere x) :
    Continuous (fun v : collapseTangentSubmodule x => F.F x v.val) := by
  obtain ⟨C,q,hq,hxq⟩ := hA x hx
  obtain ⟨p,hp,hpn⟩ := collapseChartTangentNonzero hn C q hq
  rw [hxq] at hp
  exact continuousOn_iff_continuous_restrict.mp (continuousOnTangent F x p hx hp hpn)

def collapsedBoundaryRadius {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (x : Vec (Fin (n+1))) (T : ℝ) :
    ActualFinslerCollapse F x T → ℝ :=
  Quotient.lift (fun v : ActualFinslerRadiusBall F x T => F.F x v.val) (by
    intro v w h
    change v=w ∨ (F.F x v.val=T ∧ F.F x w.val=T) at h
    rcases h with h|⟨hv,hw⟩
    · exact congrArg (fun a : ActualFinslerRadiusBall F x T => F.F x a.val) h
    · exact hv.trans hw.symm)

theorem collapsedBoundaryRadiusContinuous {n : ℕ} (hn : 1≤n)
    (F : SphereMetric (Fin (n+1))) (hA : HasAtlas (ι:=Fin (n+1)) n)
    (x : Vec (Fin (n+1))) (hx : OnSphere x) (T : ℝ) :
    Continuous (collapsedBoundaryRadius F x T) := by
  let u : ActualFinslerRadiusBall F x T → collapseTangentSubmodule x :=
    fun v => ⟨v.val,v.property.1⟩
  have hu : Continuous u := continuous_subtype_val.subtype_mk _
  have h := (actualBoundaryTangentNormContinuous hn F hA x hx).comp hu
  exact h.quotient_lift _

theorem collapsedBoundaryRadiusMk {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (x : Vec (Fin (n+1))) (T : ℝ)
    (v : ActualFinslerRadiusBall F x T) :
    collapsedBoundaryRadius F x T (Quotient.mk _ v)=F.F x v.val := rfl

/-- This vector is the actual terminal forward velocity, with
positive complementary radius. The sign is handled exclusively
by the true negative-time exponential, never by reversing F(v). -/
def actualBoundaryComplementVector {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (x z : Vec (Fin (n+1))) (hx : OnSphere x)
    (T : ℝ) (terminal : BoundaryUnitIndicatrix F x → BoundaryUnitIndicatrix F z)
    (v : ActualFinslerRadiusBall F x T) (hv : 0<F.F x v.val) :
    collapseTangentSubmodule z :=
  ⟨(T-F.F x v.val) • (terminal (boundaryNormalize F x v.val hx v.property.1 hv)).val,
    tangentScaled z _ _ (terminal _).property.1⟩

theorem actualBoundaryComplementNorm {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (x z : Vec (Fin (n+1))) (hx : OnSphere x)
    (hz : OnSphere z) (T : ℝ)
    (terminal : BoundaryUnitIndicatrix F x → BoundaryUnitIndicatrix F z)
    (v : ActualFinslerRadiusBall F x T) (hv : 0<F.F x v.val) :
    F.F z (actualBoundaryComplementVector F x z hx T terminal v hv).val=T-F.F x v.val :=
  boundaryUnitScaleNorm F z hz _ _ (sub_nonneg.mpr v.property.2)

theorem actualBoundaryComplementEqual {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (x z : Vec (Fin (n+1))) (hx : OnSphere x)
    (hz : OnSphere z) (T : ℝ)
    (terminal : BoundaryUnitIndicatrix F x → BoundaryUnitIndicatrix F z)
    (hterminal : Injective terminal) (v w : ActualFinslerRadiusBall F x T)
    (hv : 0<F.F x v.val) (hw : 0<F.F x w.val)
    (he : actualBoundaryComplementVector F x z hx T terminal v hv =
      actualBoundaryComplementVector F x z hx T terminal w hw) :
    v=w ∨ (F.F x v.val=T ∧ F.F x w.val=T) := by
  have hr := congrArg (fun u : collapseTangentSubmodule z => F.F z u.val) he
  dsimp only at hr
  rw [actualBoundaryComplementNorm F x z hx hz T terminal v hv,
    actualBoundaryComplementNorm F x z hx hz T terminal w hw] at hr
  have hnorm : F.F x v.val=F.F x w.val := by linarith
  by_cases hb : F.F x v.val=T
  · exact Or.inr ⟨hb,hnorm.symm.trans hb⟩
  · have hs : 0<T-F.F x v.val := sub_pos.mpr (lt_of_le_of_ne v.property.2 hb)
    have hq := congrArg Subtype.val he
    change (T-F.F x v.val) • (terminal (boundaryNormalize F x v.val hx v.property.1 hv)).val =
      (T-F.F x w.val) • (terminal (boundaryNormalize F x w.val hx w.property.1 hw)).val at hq
    conv at hq => rhs; arg 1; rw [←hnorm]
    have hnormu : boundaryNormalize F x v.val hx v.property.1 hv =
        boundaryNormalize F x w.val hx w.property.1 hw := by
      apply hterminal
      apply Subtype.ext
      have h := congrArg (fun u : Vec (Fin (n+1)) => (T-F.F x v.val)⁻¹ • u) hq
      simpa only [smul_smul,inv_mul_cancel₀ hs.ne',one_smul] using h
    refine Or.inl (Subtype.ext ?_)
    calc
      v.val=F.F x v.val • (boundaryNormalize F x v.val hx v.property.1 hv).val :=
        (boundaryNormalizeReconstruct F x v.val hx v.property.1 hv).symm
      _=F.F x w.val • (boundaryNormalize F x w.val hx w.property.1 hw).val := by
        rw [hnormu,hnorm]
      _=w.val := boundaryNormalizeReconstruct F x w.val hx w.property.1 hw

/-- Every reverse vector in the smaller ball comes from the collar.
Its radius determines the original radius, and its direction is
lifted by the genuine terminal velocity map. -/
theorem actualBoundaryComplementSurjectiveSmall {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (x z : Vec (Fin (n+1))) (hx : OnSphere x)
    (hz : OnSphere z) (T δ : ℝ) (_hδ : 0<δ) (hδT : δ<T)
    (terminal : BoundaryUnitIndicatrix F x → BoundaryUnitIndicatrix F z)
    (hterminal : Surjective terminal) [Nonempty (BoundaryUnitIndicatrix F x)]
    (w : collapseTangentSubmodule z) (hw : F.F z w.val≤δ) :
    ∃ v : ActualFinslerRadiusBall F x T, ∃ hv : 0<F.F x v.val,
      F.F x v.val=T-F.F z w.val ∧
      actualBoundaryComplementVector F x z hx T terminal v hv=w := by
  let r := T-F.F z w.val
  have hr : 0<r := by unfold r; linarith
  have hrt : r≤T := sub_le_self _ (boundaryNormNonnegative F z w.val hz w.property)
  by_cases h0 : w.val=0
  · let u : BoundaryUnitIndicatrix F x := Classical.choice inferInstance
    let v : ActualFinslerRadiusBall F x T :=
      ⟨r • u.val,tangentScaled x _ _ u.property.1,by rwa [boundaryUnitScaleNorm F x hx u r hr.le]⟩
    have hn : F.F x v.val=r := boundaryUnitScaleNorm F x hx u r hr.le
    have hv : 0<F.F x v.val := by rwa [hn]
    refine ⟨v,hv,hn,Subtype.ext ?_⟩
    change (T-F.F x v.val) • (terminal _).val=w.val
    rw [hn]
    have he : T-r=0 := by unfold r; rw [h0,F.zero z hz]; ring
    rw [he,zero_smul,h0]
  · have hp : 0<F.F z w.val := F.positive z w.val hz w.property h0
    obtain ⟨u,hu⟩ := hterminal (boundaryNormalize F z w.val hz w.property hp)
    let v : ActualFinslerRadiusBall F x T :=
      ⟨r • u.val,tangentScaled x _ _ u.property.1,by rwa [boundaryUnitScaleNorm F x hx u r hr.le]⟩
    have hn : F.F x v.val=r := boundaryUnitScaleNorm F x hx u r hr.le
    have hv : 0<F.F x v.val := by rwa [hn]
    refine ⟨v,hv,hn,Subtype.ext ?_⟩
    change (T-F.F x v.val) • (terminal (boundaryNormalize F x (r • u.val) hx
      (tangentScaled x u.val r u.property.1) hv)).val=w.val
    rw [boundaryNormalizeScale F x hx u r hr hv,hu,hn]
    have he : T-r=F.F z w.val := by unfold r; ring
    rw [he,boundaryNormalizeReconstruct F z w.val hz w.property hp]

/-- Compact collar proof of local homeomorphism at the singular
quotient point. The local reverse exponential must already be
an actual open embedding on a tangent gauge ball. The terminal
direction map need only be bijective (no artificial differentiable
structure on the collapsed boundary is used). -/
theorem actualCollapsedBoundaryLocalHomeomorph {n : ℕ} (hn : 1≤n)
    (F : SphereMetric (Fin (n+1))) (hA : HasAtlas (ι:=Fin (n+1)) n)
    (x z : Vec (Fin (n+1))) (hx : OnSphere x) (hz : OnSphere z)
    (T ε : ℝ) (hT : 0<T) (hε : 0<ε)
    (ex : ActualFinslerRadiusBall F x T → RoundSphereType n)
    (hc : Continuous ex)
    (hBoundary : ∀ v w, F.F x v.val=T → F.F x w.val=T → ex v=ex w)
    (rev : collapseTangentSubmodule z → RoundSphereType n)
    (hRev : IsOpenEmbedding ({w : collapseTangentSubmodule z | F.F z w.val<ε}.restrict rev))
    (terminal : BoundaryUnitIndicatrix F x → BoundaryUnitIndicatrix F z)
    (hterminal : Bijective terminal)
    (hReverse : ∀ (v : ActualFinslerRadiusBall F x T) (hv : 0<F.F x v.val),
      ex v=rev (actualBoundaryComplementVector F x z hx T terminal v hv)) :
    IsLocalHomeomorphOn (actualFinslerCollapseDescend F x T ex hBoundary)
      {q | collapsedBoundaryRadius F x T q=T} := by
  letI := actualFinslerCollapseCompact hn F hA x hx hT
  letI := boundaryIndicatrixNonempty hn F hA x hx
  let f := actualFinslerCollapseDescend F x T ex hBoundary
  let R := collapsedBoundaryRadius F x T
  let δ := min (T/2) (ε/2)
  have hδ : 0<δ := lt_min (by positivity) (by positivity)
  have hδT : δ<T := (min_le_left _ _).trans_lt (by linarith)
  have hδε : δ<ε := (min_le_right _ _).trans_lt (by linarith)
  have hR : Continuous R := collapsedBoundaryRadiusContinuous hn F hA x hx T
  have hf : Continuous f := actualFinslerCollapseDescendContinuous F x T ex hc hBoundary
  let C : Set (ActualFinslerCollapse F x T) := {q | T-δ≤R q}
  let U : Set (ActualFinslerCollapse F x T) := {q | T-δ<R q}
  have hC : IsClosed C := isClosed_le continuous_const hR
  have hU : IsOpen U := isOpen_lt continuous_const hR
  have hUC : U⊆C := fun a h => le_of_lt (show T-δ<R a from h)
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC.isCompact
  have hInj : InjOn f C := by
    intro a ha b hb hab
    obtain ⟨v,rfl⟩ := Quotient.exists_rep a
    obtain ⟨w,rfl⟩ := Quotient.exists_rep b
    change T-δ≤F.F x v.val at ha
    change T-δ≤F.F x w.val at hb
    have hv : 0<F.F x v.val := by linarith
    have hw : 0<F.F x w.val := by linarith
    change ex v=ex w at hab
    rw [hReverse v hv,hReverse w hw] at hab
    have hv' : F.F z (actualBoundaryComplementVector F x z hx T terminal v hv).val<ε := by
      rw [actualBoundaryComplementNorm F x z hx hz T terminal v hv];linarith
    have hw' : F.F z (actualBoundaryComplementVector F x z hx T terminal w hw).val<ε := by
      rw [actualBoundaryComplementNorm F x z hx hz T terminal w hw];linarith
    have he := @hRev.injective ⟨actualBoundaryComplementVector F x z hx T terminal v hv,hv'⟩ ⟨actualBoundaryComplementVector F x z hx T terminal w hw,hw'⟩ hab
    exact Quotient.sound (actualBoundaryComplementEqual F x z hx hz T terminal hterminal.1 v w hv hw
      (congrArg Subtype.val he))
  have heC : IsEmbedding (C.restrict f) :=
    ((hf.comp continuous_subtype_val).isClosedEmbedding (Set.injOn_iff_injective.mp hInj)).toIsEmbedding
  have heU : IsEmbedding (U.restrict f) :=
    heC.comp (IsEmbedding.inclusion hUC)
  let V : Set (collapseTangentSubmodule z) := {w | F.F z w.val<δ}
  have hV : IsOpen V := isOpen_lt (actualBoundaryTangentNormContinuous hn F hA z hz) continuous_const
  let W : Set (collapseTangentSubmodule z) := {w | F.F z w.val<ε}
  have hVW : V⊆W := fun _ hw => hw.trans hδε
  have heV : IsOpenEmbedding (V.restrict rev) :=
    hRev.comp ⟨IsEmbedding.inclusion hVW,by rw [Set.range_inclusion]; exact isOpen_induced hV⟩
  have hEq : range (U.restrict f)=range (V.restrict rev) := by
    ext y
    constructor
    · rintro ⟨⟨q,hq⟩,rfl⟩
      obtain ⟨v,rfl⟩ := Quotient.exists_rep q
      change T-δ<F.F x v.val at hq
      have hv : 0<F.F x v.val := by linarith
      have hsmall : actualBoundaryComplementVector F x z hx T terminal v hv∈V := by
        change F.F z (actualBoundaryComplementVector F x z hx T terminal v hv).val<δ
        rw [actualBoundaryComplementNorm F x z hx hz T terminal v hv];linarith
      exact ⟨⟨_,hsmall⟩,(hReverse v hv).symm⟩
    · rintro ⟨⟨w,hw⟩,rfl⟩
      change F.F z w.val<δ at hw
      obtain ⟨v,hv,hr,he⟩ := actualBoundaryComplementSurjectiveSmall F x z hx hz T δ hδ hδT
        terminal hterminal.2 w hw.le
      have hsmall : Quotient.mk (actualFinslerCollapseSetoid F x T) v∈U := by
        change T-δ<F.F x v.val
        rw [hr];linarith
      exact ⟨⟨_,hsmall⟩,(hReverse v hv).trans (congrArg rev he)⟩
  refine (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).mpr ?_
  intro q hq
  change R q=T at hq
  refine ⟨U,hU.mem_nhds ?_,⟨heU,?_⟩⟩
  · change T-δ<R q
    rw [hq];linarith
  · rw [hEq]
    exact heV.isOpen_range

/-- Cover the actual quotient by its ordinary interior charts
and the just-proved reverse-exponential collar. No other topology
or regularity of the collapsed point is assumed. -/
theorem actualCollapsedEndpointLocalHomeomorph {n : ℕ} (hn : 1≤n)
    (F : SphereMetric (Fin (n+1))) (hA : HasAtlas (ι:=Fin (n+1)) n)
    (x z : Vec (Fin (n+1))) (hx : OnSphere x) (hz : OnSphere z)
    (T ε : ℝ) (hT : 0<T) (hε : 0<ε)
    (ex : ActualFinslerRadiusBall F x T → RoundSphereType n)
    (hc : Continuous ex)
    (hBoundary : ∀ v w, F.F x v.val=T → F.F x w.val=T → ex v=ex w)
    (rev : collapseTangentSubmodule z → RoundSphereType n)
    (hRev : IsOpenEmbedding ({w : collapseTangentSubmodule z | F.F z w.val<ε}.restrict rev))
    (terminal : BoundaryUnitIndicatrix F x → BoundaryUnitIndicatrix F z)
    (hterminal : Bijective terminal)
    (hReverse : ∀ (v : ActualFinslerRadiusBall F x T) (hv : 0<F.F x v.val),
      ex v=rev (actualBoundaryComplementVector F x z hx T terminal v hv))
    (hInterior : IsLocalHomeomorphOn (actualFinslerCollapseDescend F x T ex hBoundary)
      {q | collapsedBoundaryRadius F x T q<T}) :
    IsLocalHomeomorph (actualFinslerCollapseDescend F x T ex hBoundary) := by
  have hB := actualCollapsedBoundaryLocalHomeomorph hn F hA x z hx hz T ε hT hε
    ex hc hBoundary rev hRev terminal hterminal hReverse
  intro q
  have hq : collapsedBoundaryRadius F x T q≤T := by
    obtain ⟨v,rfl⟩ := Quotient.exists_rep q
    exact v.property.2
  rcases hq.lt_or_eq with h|h
  · exact hInterior q h
  · exact hB q h

/-- The actual time-T map carries the initial unit indicatrix
to the terminal one. The inverse is the actual time-minus-T flow,
not an assumption of any terminal diffeomorphism. -/
def actualBoundaryTerminalVelocity {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (x z : Vec (Fin (n+1))) (hx : OnSphere x) (T : ℝ)
    (flow : (Vec (Fin (n+1))×Vec (Fin (n+1)))→ℝ→(Vec (Fin (n+1))×Vec (Fin (n+1))))
    (hunit : ∀ a∈finslerUnitTangentLocus F,∀ t,flow a t∈finslerUnitTangentLocus F)
    (hForward : ∀ u : BoundaryUnitIndicatrix F x, (flow (x,u.val) T).1=z)
    (u : BoundaryUnitIndicatrix F x) : BoundaryUnitIndicatrix F z := by
  have hu := hunit (x,u.val) ⟨hx,u.property.1,u.property.2⟩ T
  change OnSphere (flow (x,u.val) T).1 ∧ Tangent (flow (x,u.val) T).1 (flow (x,u.val) T).2 ∧
    F.F (flow (x,u.val) T).1 (flow (x,u.val) T).2=1 at hu
  rw [hForward u] at hu
  exact ⟨(flow (x,u.val) T).2,hu.2⟩

theorem actualBoundaryTerminalPair {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (x z : Vec (Fin (n+1))) (hx : OnSphere x) (T : ℝ)
    (flow : (Vec (Fin (n+1))×Vec (Fin (n+1)))→ℝ→(Vec (Fin (n+1))×Vec (Fin (n+1))))
    (hunit : ∀ a∈finslerUnitTangentLocus F,∀ t,flow a t∈finslerUnitTangentLocus F)
    (hForward : ∀ u : BoundaryUnitIndicatrix F x, (flow (x,u.val) T).1=z)
    (u : BoundaryUnitIndicatrix F x) :
    flow (x,u.val) T=(z,(actualBoundaryTerminalVelocity F x z hx T flow hunit hForward u).val) :=
  Prod.ext (hForward u) rfl

theorem actualBoundaryTerminalVelocityBijective {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (x z : Vec (Fin (n+1))) (hx : OnSphere x) (hz : OnSphere z) (T : ℝ)
    (flow : (Vec (Fin (n+1))×Vec (Fin (n+1)))→ℝ→(Vec (Fin (n+1))×Vec (Fin (n+1))))
    (hunit : ∀ a∈finslerUnitTangentLocus F,∀ t,flow a t∈finslerUnitTangentLocus F)
    (h0 : ∀ a,flow a 0=a)
    (hgroup : ∀ a s t,flow (flow a s) t=flow a (s+t))
    (hForward : ∀ u : BoundaryUnitIndicatrix F x, (flow (x,u.val) T).1=z)
    (hBackward : ∀ u : BoundaryUnitIndicatrix F z,(flow (z,u.val) (-T)).1=x) :
    Bijective (actualBoundaryTerminalVelocity F x z hx T flow hunit hForward) := by
  let f := actualBoundaryTerminalVelocity F x z hx T flow hunit hForward
  let g := actualBoundaryTerminalVelocity F z x hz (-T) flow hunit hBackward
  have hfg (u : BoundaryUnitIndicatrix F x) : g (f u)=u := by
    apply Subtype.ext
    have h := congrArg (fun a => flow a (-T)) (actualBoundaryTerminalPair F x z hx T flow hunit hForward u)
    dsimp only at h
    rw [hgroup,add_neg_cancel,h0] at h
    exact (congrArg Prod.snd h).symm
  have hgf (u : BoundaryUnitIndicatrix F z) : f (g u)=u := by
    apply Subtype.ext
    have h := congrArg (fun a => flow a T) (actualBoundaryTerminalPair F z x hz (-T) flow hunit hBackward u)
    dsimp only at h
    rw [hgroup,neg_add_cancel,h0] at h
    exact (congrArg Prod.snd h).symm
  exact ⟨Function.LeftInverse.injective hfg,Function.RightInverse.surjective hgf⟩


/-- The exact group law is forced by uniqueness of the original
autonomous ODE. This includes negative time, which is necessary
for the collar even for a nonreversible Finsler metric. -/
theorem boundaryActualFlowGroupLaw
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E→E) (L : NNReal) (hL : LipschitzWith L A)
    (flow : E→ℝ→E) (h0 : ∀ a,flow a 0=a)
    (hD : ∀ a t,HasDerivAt (flow a) (A (flow a t)) t) :
    ∀ a s t,flow (flow a s) t=flow a (s+t) := by
  intro a s t
  let u := flow (flow a s)
  let v := fun r => flow a (s+r)
  have hv : ∀ r,HasDerivAt v (A (v r)) r := by
    intro r
    have hclock : HasDerivAt (fun r : ℝ => s+r) 1 r := (hasDerivAt_id r).const_add s
    simpa [v] using (hD a (s+r)).scomp r hclock
  have he : u 0=v 0 := by simp [u,v,h0]
  exact globalLipschitzODEUnique A L hL u v (hD (flow a s)) hv he t

/-- Actual radial endpoint with either sign of geodesic time.
The norm and tangent direction are never replaced by those of a
Riemannian auxiliary metric. At the origin the value is the base
point; at positive norm, the time and the direction are literal
parameters of the original unit-speed flow. -/
def actualBoundaryRadialFlowEndpoint {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (x : Vec (Fin (n+1))) (hx : OnSphere x) (σ : ℝ)
    (flow : (Vec (Fin (n+1))×Vec (Fin (n+1)))→ℝ→(Vec (Fin (n+1))×Vec (Fin (n+1))))
    (hunit : ∀ a∈finslerUnitTangentLocus F,∀ t,flow a t∈finslerUnitTangentLocus F)
    (v : collapseTangentSubmodule x) : RoundSphereType n := by
  classical
  by_cases h : v.val=0
  · exact ⟨x,hx⟩
  · let u := boundaryNormalize F x v.val hx v.property (F.positive x v.val hx v.property h)
    exact ⟨(flow (x,u.val) (σ*F.F x v.val)).1,
      (hunit (x,u.val) ⟨hx,u.property.1,u.property.2⟩ _).1⟩

theorem actualBoundaryRadialFlowEndpointZero {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (x : Vec (Fin (n+1))) (hx : OnSphere x) (σ : ℝ)
    (flow : (Vec (Fin (n+1))×Vec (Fin (n+1)))→ℝ→(Vec (Fin (n+1))×Vec (Fin (n+1))))
    (hunit : ∀ a∈finslerUnitTangentLocus F,∀ t,flow a t∈finslerUnitTangentLocus F)
    (v : collapseTangentSubmodule x) (hv : v.val=0) :
    actualBoundaryRadialFlowEndpoint F x hx σ flow hunit v=⟨x,hx⟩ := by
  unfold actualBoundaryRadialFlowEndpoint
  simp [hv]

theorem actualBoundaryRadialFlowEndpointPositive {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (x : Vec (Fin (n+1))) (hx : OnSphere x) (σ : ℝ)
    (flow : (Vec (Fin (n+1))×Vec (Fin (n+1)))→ℝ→(Vec (Fin (n+1))×Vec (Fin (n+1))))
    (hunit : ∀ a∈finslerUnitTangentLocus F,∀ t,flow a t∈finslerUnitTangentLocus F)
    (v : collapseTangentSubmodule x) (hv : 0<F.F x v.val) :
    (actualBoundaryRadialFlowEndpoint F x hx σ flow hunit v).val=
      (flow (x,(boundaryNormalize F x v.val hx v.property hv).val) (σ*F.F x v.val)).1 := by
  have h : v.val≠0 := by
    intro h
    rw [h,F.zero x hx] at hv
    exact (lt_irrefl (0:ℝ)) hv
  unfold actualBoundaryRadialFlowEndpoint
  simp [h]

/-- The true geodesic equation enters through its actual invariant
flow and group law. A positive-radius F-vector v has original
endpoint at time r=F(v). Its complementary terminal vector travels
backwards for T-r along exactly the same geodesic. -/
theorem actualBoundaryFlowReverseIdentity {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (x z : Vec (Fin (n+1))) (hx : OnSphere x) (hz : OnSphere z) (T : ℝ)
    (flow : (Vec (Fin (n+1))×Vec (Fin (n+1)))→ℝ→(Vec (Fin (n+1))×Vec (Fin (n+1))))
    (hunit : ∀ a∈finslerUnitTangentLocus F,∀ t,flow a t∈finslerUnitTangentLocus F)
    (hgroup : ∀ a s t,flow (flow a s) t=flow a (s+t))
    (hForward : ∀ u : BoundaryUnitIndicatrix F x, (flow (x,u.val) T).1=z)
    (v : ActualFinslerRadiusBall F x T) (hv : 0<F.F x v.val) :
    actualBoundaryRadialFlowEndpoint F x hx 1 flow hunit ⟨v.val,v.property.1⟩=
      actualBoundaryRadialFlowEndpoint F z hz (-1) flow hunit
        (actualBoundaryComplementVector F x z hx T
          (actualBoundaryTerminalVelocity F x z hx T flow hunit hForward) v hv) := by
  let u := boundaryNormalize F x v.val hx v.property.1 hv
  let terminal := actualBoundaryTerminalVelocity F x z hx T flow hunit hForward
  let w := actualBoundaryComplementVector F x z hx T terminal v hv
  have hn : F.F z w.val=T-F.F x v.val :=
    actualBoundaryComplementNorm F x z hx hz T terminal v hv
  have hw : w.val=(T-F.F x v.val) • (terminal u).val := rfl
  apply Subtype.ext
  rw [actualBoundaryRadialFlowEndpointPositive F x hx 1 flow hunit _ hv,one_mul]
  change (flow (x,u.val) (F.F x v.val)).1=
    (actualBoundaryRadialFlowEndpoint F z hz (-1) flow hunit w).val
  by_cases hb : F.F x v.val=T
  · have hw0 : w.val=0 := by simp [hw,hb]
    rw [actualBoundaryRadialFlowEndpointZero F z hz (-1) flow hunit w hw0,hb]
    exact hForward u
  · have hgap : 0<T-F.F x v.val := sub_pos.mpr (lt_of_le_of_ne v.property.2 hb)
    have hp : 0<F.F z w.val := by rwa [hn]
    have hnorm : boundaryNormalize F z w.val hz w.property hp=terminal u := by
      apply Subtype.ext
      change (F.F z w.val)⁻¹ • w.val=(terminal u).val
      rw [hn,hw,smul_smul,inv_mul_cancel₀ hgap.ne',one_smul]
    rw [actualBoundaryRadialFlowEndpointPositive F z hz (-1) flow hunit w hp,
      hnorm,hn,neg_one_mul]
    rw [←actualBoundaryTerminalPair F x z hx T flow hunit hForward u,hgroup]
    have he : T+ -(T-F.F x v.val)=F.F x v.val := by ring
    rw [he]

/-- The actual exponential reaches the common terminal base point
on the entire radius-T F-boundary. This proves the exact relation
needed for quotient descent, including all representatives. -/
theorem actualBoundaryRadialCommonEndpoint {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (x z : Vec (Fin (n+1))) (hx : OnSphere x) (hz : OnSphere z)
    (T : ℝ) (hT : 0<T)
    (flow : (Vec (Fin (n+1))×Vec (Fin (n+1)))→ℝ→(Vec (Fin (n+1))×Vec (Fin (n+1))))
    (hunit : ∀ a∈finslerUnitTangentLocus F,∀ t,flow a t∈finslerUnitTangentLocus F)
    (hForward : ∀ u : BoundaryUnitIndicatrix F x, (flow (x,u.val) T).1=z)
    (v : ActualFinslerRadiusBall F x T) (hv : F.F x v.val=T) :
    actualBoundaryRadialFlowEndpoint F x hx 1 flow hunit ⟨v.val,v.property.1⟩=⟨z,hz⟩ := by
  have hp : 0<F.F x v.val := by rwa [hv]
  apply Subtype.ext
  rw [actualBoundaryRadialFlowEndpointPositive F x hx 1 flow hunit _ hp,one_mul]
  exact (congrArg (fun t => (flow (x,(boundaryNormalize F x v.val hx v.property.1 hp).val) t).1) hv).trans (hForward (boundaryNormalize F x v.val hx v.property.1 hp))

/-- The fully geometric endpoint connector, leaving only the
ordinary initial and reverse exponential local inverse assertions
and the proved common forward/reverse conjugate time as inputs. -/
theorem actualBoundaryFlowCollapsedLocalHomeomorph {n : ℕ} (hn : 1≤n)
    (F : SphereMetric (Fin (n+1))) (hA : HasAtlas (ι:=Fin (n+1)) n)
    (x z : Vec (Fin (n+1))) (hx : OnSphere x) (hz : OnSphere z)
    (T ε : ℝ) (hT : 0<T) (hε : 0<ε)
    (flow : (Vec (Fin (n+1))×Vec (Fin (n+1)))→ℝ→(Vec (Fin (n+1))×Vec (Fin (n+1))))
    (hunit : ∀ a∈finslerUnitTangentLocus F,∀ t,flow a t∈finslerUnitTangentLocus F)
    (h0 : ∀ a,flow a 0=a)
    (hgroup : ∀ a s t,flow (flow a s) t=flow a (s+t))
    (hForward : ∀ u : BoundaryUnitIndicatrix F x,(flow (x,u.val) T).1=z)
    (hBackward : ∀ u : BoundaryUnitIndicatrix F z,(flow (z,u.val) (-T)).1=x)
    (hc : Continuous (actualBoundaryRadialFlowEndpoint F x hx 1 flow hunit))
    (hRev : IsOpenEmbedding ({w : collapseTangentSubmodule z | F.F z w.val<ε}.restrict
      (actualBoundaryRadialFlowEndpoint F z hz (-1) flow hunit)))
    (hInterior : ∀ hB : ∀ v w : ActualFinslerRadiusBall F x T, F.F x v.val=T → F.F x w.val=T →
        actualBoundaryRadialFlowEndpoint F x hx 1 flow hunit ⟨v.val,v.property.1⟩=
        actualBoundaryRadialFlowEndpoint F x hx 1 flow hunit ⟨w.val,w.property.1⟩,
      IsLocalHomeomorphOn (actualFinslerCollapseDescend F x T
        (fun v => actualBoundaryRadialFlowEndpoint F x hx 1 flow hunit ⟨v.val,v.property.1⟩) hB)
        {q | collapsedBoundaryRadius F x T q<T}) :
    ∃ hB : ∀ v w : ActualFinslerRadiusBall F x T, F.F x v.val=T → F.F x w.val=T →
        actualBoundaryRadialFlowEndpoint F x hx 1 flow hunit ⟨v.val,v.property.1⟩=
        actualBoundaryRadialFlowEndpoint F x hx 1 flow hunit ⟨w.val,w.property.1⟩,
      IsLocalHomeomorph (actualFinslerCollapseDescend F x T
        (fun v => actualBoundaryRadialFlowEndpoint F x hx 1 flow hunit ⟨v.val,v.property.1⟩) hB) := by
  let ex := fun v : ActualFinslerRadiusBall F x T =>
    actualBoundaryRadialFlowEndpoint F x hx 1 flow hunit ⟨v.val,v.property.1⟩
  have hB : ∀ v w : ActualFinslerRadiusBall F x T, F.F x v.val=T → F.F x w.val=T → ex v=ex w :=
    fun v w hv hw => (actualBoundaryRadialCommonEndpoint F x z hx hz T hT flow hunit hForward v hv).trans
      (actualBoundaryRadialCommonEndpoint F x z hx hz T hT flow hunit hForward w hw).symm
  let terminal := actualBoundaryTerminalVelocity F x z hx T flow hunit hForward
  have hct : Continuous ex := hc.comp (continuous_subtype_val.subtype_mk _)
  refine ⟨hB,actualCollapsedEndpointLocalHomeomorph hn F hA x z hx hz T ε hT hε ex hct hB
    (actualBoundaryRadialFlowEndpoint F z hz (-1) flow hunit) hRev terminal
    (actualBoundaryTerminalVelocityBijective F x z hx hz T flow hunit h0 hgroup hForward hBackward)
    (actualBoundaryFlowReverseIdentity F x z hx hz T flow hunit hgroup hForward) (hInterior hB)⟩

end
end HomogeneousRanders
