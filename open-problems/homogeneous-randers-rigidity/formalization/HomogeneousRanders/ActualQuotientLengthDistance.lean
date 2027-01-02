import HomogeneousRanders.ActualQuotientCurveLength
import HomogeneousRanders.ActualRoundForwardDistance

/-! The length distance associated with actual local quotient charts
equals the infimum of the finitely many upstairs orbit distances.
Every downstairs chart-piece curve lifts smoothly, with the same
length, and every upstairs piecewise C¹ curve projects. No lifting
or length-preservation claim is an additional premise. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Topology Filter MeasureTheory unitInterval
open scoped ContDiff
variable {n : ℕ}
  (Γ : ActualHomeomorphGroup (RoundSphereType n))

def actualProjectSphereCurve {x y : RoundSphereType n}
    (p : PiecewiseCurve x.val y.val) :
    ActualQuotientChartCurve Γ (actualOrbitProjection Γ x) (actualOrbitProjection Γ y) := by
  let u : I → RoundSphereType n := fun t=>⟨p.γ t,p.staysOnSphere t t.property⟩
  have hu : Continuous u := by
    apply Continuous.subtype_mk
    exact p.continuous.comp_continuous continuous_subtype_val (fun t=>t.property)
  let P : Path (actualOrbitProjection Γ x) (actualOrbitProjection Γ y) :=
    { toFun := actualOrbitProjection Γ ∘ u
      continuous_toFun := (actualOrbitProjectionContinuous Γ).comp hu
      source' := by
        change actualOrbitProjection Γ (u 0)=_
        have he : u 0=x := Subtype.ext p.start
        rw [he]
      target' := by
        change actualOrbitProjection Γ (u 1)=_
        have he : u 1=y := Subtype.ext p.finish
        rw [he] }
  refine {
    path:=P,count:=p.partitionCount,partition:=p.partition,
    partitionStart:=p.partitionStart,partitionEnd:=p.partitionEnd,
    partitionStrict:=p.partitionStrict,rep:=fun _=>p.γ,
    repOnSphere:=?_,repSmooth:=p.differentiablePieces,repOver:=?_}
  · intro i t ht
    exact p.staysOnSphere t
      ⟨(actualPiecewisePartitionBounds p i.castSucc).1.trans ht.1,
       ht.2.trans (actualPiecewisePartitionBounds p i.succ).2⟩
  · intro i t ht
    let s : I := ⟨t,⟨(actualPiecewisePartitionBounds p i.castSucc).1.trans ht.1,
       ht.2.trans (actualPiecewisePartitionBounds p i.succ).2⟩⟩
    exact (P.extend_extends' s).symm

theorem actualProjectSphereCurveLength (F : SphereMetric (Fin (n+1)))
    {x y : RoundSphereType n} (p : PiecewiseCurve x.val y.val) :
    actualQuotientCurveLength Γ (actualProjectSphereCurve Γ p) F=curveLength F p := by
  let c := actualProjectSphereCurve Γ p
  unfold actualQuotientCurveLength curveLength
  apply intervalIntegral.integral_congr_ae'
  · have hn : ∀ᵐ t : ℝ,t∉range c.partition := by
      rw [ae_iff]
      simpa using (Set.finite_range c.partition).measure_zero (μ:=volume)
    filter_upwards [hn] with t ht hi
    have ht1 : t≠1 := fun h=>ht ⟨Fin.last (c.count+1),by rw [c.partitionEnd,h]⟩
    obtain ⟨i,h⟩ := actualQuotientPieceInteriorExists Γ c t
      ⟨hi.1,lt_of_le_of_ne hi.2 ht1⟩ ht
    rw [actualQuotientCurveSpeedPiece Γ c F i t h]
    rfl
  · exact Eventually.of_forall (fun t ht=>(by linarith [ht.1,ht.2] : False).elim)

def actualSphereLengthValues (F : SphereMetric (Fin (n+1))) (x y : RoundSphereType n) :
    Set ℝ := {a | ∃ p : PiecewiseCurve x.val y.val,a=curveLength F p}

def actualSphereForwardDistance (F : SphereMetric (Fin (n+1))) (x y : RoundSphereType n) : ℝ :=
  forwardDistance F x.val y.val

theorem actualSphereCurveLengthNonneg (F : SphereMetric (Fin (n+1)))
    {x y : Vec (Fin (n+1))} (p : PiecewiseCurve x y) : 0≤curveLength F p := by
  unfold curveLength
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
    integral_Ioc_eq_integral_Ioo]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have htan := actualPiecewiseCurveInteriorTangent p t ht
  have hs := p.staysOnSphere t ⟨ht.1.le,ht.2.le⟩
  by_cases h : deriv p.γ t=0
  · rw [h,F.zero _ hs];exact le_rfl
  · exact (F.positive _ _ hs htan h).le

theorem actualSphereLengthValuesBounded (F : SphereMetric (Fin (n+1)))
    (x y : RoundSphereType n) : BddBelow (actualSphereLengthValues F x y) :=
  ⟨0,fun _ ⟨p,hp⟩=>hp.symm ▸ actualSphereCurveLengthNonneg F p⟩

theorem actualSphereLengthValuesNonempty (hn : 1≤n) (F : SphereMetric (Fin (n+1)))
    (x y : RoundSphereType n) : (actualSphereLengthValues F x y).Nonempty := by
  obtain ⟨p,_⟩ := actualRoundCurveRealizesAngle hn x.val y.val x.property y.property
  exact ⟨curveLength F p,p,rfl⟩

theorem actualSphereForwardDistanceNonneg (hn : 1≤n) (F : SphereMetric (Fin (n+1)))
    (x y : RoundSphereType n) : 0≤actualSphereForwardDistance F x y :=
  le_csInf (actualSphereLengthValuesNonempty hn F x y) (by
    rintro l ⟨p,rfl⟩; exact actualSphereCurveLengthNonneg F p)

def actualQuotientLengthValues (F : SphereMetric (Fin (n+1)))
    (q r : ActualSphereQuotient Γ) : Set ℝ :=
  {a | ∃ c : ActualQuotientChartCurve Γ q r,a=actualQuotientCurveLength Γ c F}

def actualQuotientLengthDistance (F : SphereMetric (Fin (n+1)))
    (q r : ActualSphereQuotient Γ) : ℝ :=
  sInf (actualQuotientLengthValues Γ F q r)

theorem actualQuotientLengthValuesNonempty (hn : 1≤n)
    (F : SphereMetric (Fin (n+1))) (q r : ActualSphereQuotient Γ) :
    (actualQuotientLengthValues Γ F q r).Nonempty := by
  obtain ⟨x,rfl⟩ := actualOrbitProjectionSurjective Γ q
  obtain ⟨y,rfl⟩ := actualOrbitProjectionSurjective Γ r
  obtain ⟨p,_⟩ := actualRoundCurveRealizesAngle hn x.val y.val x.property y.property
  exact ⟨_,actualProjectSphereCurve Γ p,rfl⟩

theorem actualQuotientLengthValuesNonnegative [CompactSpace (RoundSphereType n)]
    (hfin : Γ.carrier.Finite)
    (hfree : ∀ g∈Γ.carrier,g≠Homeomorph.refl (RoundSphereType n) → ∀ x,g x≠x)
    (F : SphereMetric (Fin (n+1))) (hsmooth : ActualSmoothSphereAction F Γ)
    (q r : ActualSphereQuotient Γ) : ∀ s∈actualQuotientLengthValues Γ F q r,0≤s := by
  intro s hs
  obtain ⟨c,rfl⟩ := hs
  obtain ⟨x,hx⟩ := actualOrbitProjectionSurjective Γ q
  let L := actualQuotientTopologicalLift Γ hfin hfree c x hx
  rw [←actualQuotientLiftLength Γ c hfin hfree x F hsmooth L]
  exact actualSphereCurveLengthNonneg F (actualQuotientSmoothLift Γ hfin hfree c x F hsmooth L)

theorem actualSmoothSphereActionDistance (F : SphereMetric (Fin (n+1)))
    (hsmooth : ActualSmoothSphereAction F Γ) :
    ActualActionDistanceIsometric Γ (actualSphereForwardDistance F) := by
  intro g hg x y
  obtain ⟨D,hD,hEq⟩ := hsmooth g hg
  unfold actualSphereForwardDistance
  rw [hEq,hEq]
  exact actualMetricBetweenForwardDistance F F D hD x.val y.val x.property y.property

theorem actualQuotientLengthDistanceOrbit [CompactSpace (RoundSphereType n)]
    (hn : 1≤n) (hfin : Γ.carrier.Finite)
    (hfree : ∀ g∈Γ.carrier,g≠Homeomorph.refl (RoundSphereType n) → ∀ x,g x≠x)
    (F : SphereMetric (Fin (n+1))) (hsmooth : ActualSmoothSphereAction F Γ)
    (x y : RoundSphereType n) :
    actualQuotientLengthDistance Γ F (actualOrbitProjection Γ x) (actualOrbitProjection Γ y)=
      actualQuotientForwardDistance Γ (actualSphereForwardDistance F)
        (actualOrbitProjection Γ x) (actualOrbitProjection Γ y) := by
  let q := actualOrbitProjection Γ x
  let r := actualOrbitProjection Γ y
  let A := actualQuotientLengthValues Γ F q r
  let B := actualOrbitDistanceValues Γ (actualSphereForwardDistance F) x y
  have hA := actualQuotientLengthValuesNonnegative Γ hfin hfree F hsmooth q r
  have hAb : BddBelow A := ⟨0,hA⟩
  have hBb : BddBelow B := ⟨0,by
    rintro s ⟨g,hg,he⟩
    rw [←he]
    exact actualSphereForwardDistanceNonneg hn F x (g y)⟩
  rw [actualQuotientForwardDistanceMk Γ _ (actualSmoothSphereActionDistance Γ F hsmooth)]
  change sInf A=sInf B
  apply le_antisymm
  · apply le_csInf (actualOrbitDistanceValuesNonempty Γ _ x y)
    rintro s ⟨g,hg,hs⟩
    rw [←hs]
    apply le_csInf (actualSphereLengthValuesNonempty hn F x (g y))
    rintro l ⟨p,rfl⟩
    have he : actualOrbitProjection Γ (g y)=r :=
      ((actualOrbitProjectionFiber Γ y (g y)).mpr ⟨g,hg,rfl⟩).symm
    let c := actualProjectSphereCurve Γ p
    have hc : curveLength F p∈A := by
      have hh := actualProjectSphereCurveLength Γ F p
      unfold A actualQuotientLengthValues
      rw [←he]
      exact ⟨c,hh.symm⟩
    exact csInf_le hAb hc
  · apply le_csInf (actualQuotientLengthValuesNonempty Γ hn F q r)
    rintro l ⟨c,rfl⟩
    let L := actualQuotientTopologicalLift Γ hfin hfree c x rfl
    have he := coverPathLiftEndpoint L
    obtain ⟨g,hg,hgL⟩ := (actualOrbitProjectionFiber Γ y L.endpoint).mp he.symm
    have hB : actualSphereForwardDistance F x (g y)∈B := ⟨g,hg,rfl⟩
    calc
      sInf B ≤ actualSphereForwardDistance F x (g y) := csInf_le hBb hB
      _ = actualSphereForwardDistance F x L.endpoint := by rw [hgL]
      _ ≤ curveLength F (actualQuotientSmoothLift Γ hfin hfree c x F hsmooth L) :=
        csInf_le (actualSphereLengthValuesBounded F x L.endpoint) ⟨_,rfl⟩
      _ = actualQuotientCurveLength Γ c F := actualQuotientLiftLength Γ c hfin hfree x F hsmooth L

end
end HomogeneousRanders
