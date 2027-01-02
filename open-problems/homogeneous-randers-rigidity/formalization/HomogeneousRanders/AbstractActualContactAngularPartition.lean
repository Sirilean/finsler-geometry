import HomogeneousRanders.AbstractActualContactExteriorWedge
import HomogeneousRanders.ActualContactAngularPartition
import HomogeneousRanders.ActualContactGlobalDisintegration

/-! The finite original atlas patches and the two genuine
velocity stereographic charts partition the compact radial
shell. Each piece is the image of an actual angular patch
times [1,2]; the actual velocity normalization is unchanged
when the positive radial coordinate varies. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff ENNReal BigOperators
universe u v
variable {m : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas (m+1) M I)
local notation "S" => AbstractContactRadialState A
local notation "U" => AbstractManifoldUnitState A
local instance : MeasurableSpace S := borel S
local instance : BorelSpace S := ⟨rfl⟩
local instance : MeasurableSpace U := borel U
local instance : BorelSpace U := ⟨rfl⟩
variable (C : AbstractContactFiniteCharts A) (fallback : AbstractManifoldUnitState A)

theorem abstractContactAngularUnitNonzero (i : I) (s : ℝ) (hs : s*s=1)
    (a : ContactAngularCoordinates m) (ha : a.1∈(A.chart i).target) :
    abstractContactAngularUnit A i s a.1 a.2≠0 := by
  have h := abstractContactAngularUnitNorm A i s hs a.1 a.2 ha
  intro e
  rw [e,A.normZero i a.1 ha] at h
  norm_num at h

theorem abstractContactNormalizedStateScale (i : I) (q v : Vec (Fin (m+1))) (r : ℝ)
    (hq : q∈(A.chart i).target) (hv : v≠0) (hr : 0<r) :
    abstractActualVariableNormalizedState A i fallback (q,r • v)=
      abstractActualVariableNormalizedState A i fallback (q,v) := by
  let z := abstractActualVariableNormalizedState A i fallback (q,r • v)
  let y := abstractActualVariableNormalizedState A i fallback (q,v)
  have hZ := abstractActualVariableNormalizedStateCoordinate A i fallback (q,r • v)
    ⟨hq,smul_ne_zero hr.ne' hv⟩
  have hY := abstractActualVariableNormalizedStateCoordinate A i fallback (q,v) ⟨hq,hv⟩
  apply abstractUnitStateChartCoordinatesUnique A i
  · rw [hZ.1];exact (A.chart i).map_target hq
  · rw [hY.1];exact (A.chart i).map_target hq
  · exact (congrArg Prod.fst hZ.2).trans (congrArg Prod.fst hY.2).symm
  · rw [show abstractStateVelocity A i z=(A.norm i q (r • v))⁻¹ • (r • v) from congrArg Prod.snd hZ.2,
      show abstractStateVelocity A i y=(A.norm i q v)⁻¹ • v from congrArg Prod.snd hY.2,
      A.normHomogeneous i q v r hq hr,smul_smul]
    congr 1
    field_simp [hr.ne',(A.normPositive i q v hq hv).ne']

def abstractContactAngularWrite (i : I) (s : ℝ) (a : ContactAngularCoordinates m) : S :=
  abstractContactSlitChartWrite A i fallback (a.1,abstractContactAngularUnit A i s a.1 a.2)

theorem abstractContactAngularRadialReadout (i : I) (s : ℝ) (hs : s*s=1)
    (a : ContactAngularCoordinates m) (ha : a.1∈(A.chart i).target) (r : ℝ) (hr : 0<r) :
    let z := abstractContactRadialCoordinateMap A i s (contactRadiusProductEquiv m (a,r))
    let w := abstractContactAngularWrite A fallback i s a
    z∈abstractChartSlit A i ∧ w.2=1 ∧
      abstractContactSlitChartWrite A i fallback z=(w.1,r) ∧
      contactRoundDirection z.2=actualStereoX s a.2 := by
  let v := abstractContactAngularUnit A i s a.1 a.2
  have hv := abstractContactAngularUnitNonzero A i s hs a ha
  have hN := abstractContactAngularUnitNorm A i s hs a.1 a.2 ha
  dsimp only
  rw [contactRadiusProductEquivApply]
  change (a.1,r • v)∈abstractChartSlit A i ∧ A.norm i a.1 v=1 ∧
    (abstractActualVariableNormalizedState A i fallback (a.1,r • v),A.norm i a.1 (r • v))=
      (abstractActualVariableNormalizedState A i fallback (a.1,v),r) ∧
    contactRoundDirection (r • v)=actualStereoX s a.2
  refine ⟨⟨ha,smul_ne_zero hr.ne' hv⟩,hN,?_,?_⟩
  · apply Prod.ext
    · exact abstractContactNormalizedStateScale A fallback i a.1 v r ha hv hr
    · rw [A.normHomogeneous i a.1 v r ha hr,hN,mul_one]
  · rw [contactRoundDirectionScale v hv r hr]
    exact abstractContactAngularRoundDirection A i s hs a.1 a.2 ha

def abstractContactAngularPiece (k : Fin C.count) (j : Bool) (V : Set U) : Set (ContactAngularCoordinates m) :=
  {a | a.1∈(A.chart (C.index k)).target ∧
    contactHemisphereTag (actualStereoX (contactAngularPole j) a.2)=j ∧
    abstractContactAngularWrite A fallback (C.index k) (contactAngularPole j) a∈abstractContactShellPiece A C k ∧
    (abstractContactAngularWrite A fallback (C.index k) (contactAngularPole j) a).1∈V}

theorem abstractContactAngularWriteContinuousAt (i : I) (s : ℝ) (hs : s*s=1)
    (a : ContactAngularCoordinates m) (ha : a.1∈(A.chart i).target) :
    ContinuousAt (abstractContactAngularWrite A fallback i s) a := by
  have hv := abstractContactAngularUnitNonzero A i s hs a ha
  exact (abstractContactSlitChartWriteContinuousAt A i fallback _ ⟨ha,hv⟩).comp
    (continuousAt_fst.prodMk (abstractContactAngularUnitSmooth A i s hs a.1 a.2 ha).continuousAt)

theorem abstractContactAngularPieceMeasurable (k : Fin C.count) (j : Bool) (V : Set U)
    (hV : MeasurableSet V) : MeasurableSet (abstractContactAngularPiece A C fallback k j V) := by
  let i := C.index k
  let s := contactAngularPole j
  let T : Set (ContactAngularCoordinates m) := {a | a.1∈(A.chart i).target}
  let W := abstractContactAngularWrite A fallback i s
  have hT : IsOpen T := (A.chart i).open_target.preimage continuous_fst
  have hWContinuous : ContinuousOn W T :=
    fun a ha=>(abstractContactAngularWriteContinuousAt A fallback i s (contactAngularPoleSq j) a ha).continuousWithinAt
  have hW : Measurable (T.restrict W) :=
    (continuousOn_iff_continuous_restrict.1 hWContinuous).measurable
  let R : Set S := abstractContactShellPiece A C k∩Prod.fst ⁻¹' V
  have hR : MeasurableSet R := (abstractContactShellPieceMeasurable A C k).inter ((show Continuous (Prod.fst : S→U) from continuous_fst).measurable hV)
  have he : T∩W ⁻¹' R=Subtype.val '' ((T.restrict W) ⁻¹' R) := by
    ext a;constructor
    · intro ha;exact ⟨⟨a,ha.1⟩,ha.2,rfl⟩
    · rintro ⟨b,hb,rfl⟩;exact ⟨b.property,hb⟩
  have hMeas : MeasurableSet (T∩W ⁻¹' R) := by
    rw [he];exact (MeasurableEmbedding.subtype_coe hT.measurableSet).measurableSet_image' (hW hR)
  have hTag : MeasurableSet {a : ContactAngularCoordinates m | contactHemisphereTag (actualStereoX s a.2)=j} :=
    (measurableSet_singleton j).preimage
    (contactHemisphereTagMeasurable.comp ((actualStereoXSmooth s).continuous.measurable.comp measurable_snd))
  have hEq : abstractContactAngularPiece A C fallback k j V=
      (T∩W ⁻¹' R)∩{a | contactHemisphereTag (actualStereoX s a.2)=j} := by
    ext a
    simp [abstractContactAngularPiece,T,W,R,s,i,and_assoc,and_left_comm]
    tauto
  rw [hEq]
  exact hMeas.inter hTag

def abstractContactShellFiberPiece (k : Fin C.count) (j : Bool) (V : Set U) : Set (ChartPhase (m+1)) :=
  (abstractContactShellChartDomain A C fallback k∩
    (abstractContactSlitChartWrite A (C.index k) fallback ⁻¹' (Prod.fst ⁻¹' V)))∩
      {z | contactHemisphereTag (contactRoundDirection z.2)=j}

theorem abstractContactShellFiberPieceMeasurable (k : Fin C.count) (j : Bool) (V : Set U)
    (hV : MeasurableSet V) : MeasurableSet (abstractContactShellFiberPiece A C fallback k j V) := by
  let i := C.index k
  let W := abstractContactSlitChartWrite A i fallback
  have he : abstractContactShellChartDomain A C fallback k∩W ⁻¹' (Prod.fst ⁻¹' V)=
      abstractContactShellChartDomain A C fallback k∩(abstractChartSlit A i∩W ⁻¹' (Prod.fst ⁻¹' V)) := by
    ext z;constructor
    · intro hz;exact ⟨hz.1,hz.1.1,hz.2⟩
    · intro hz;exact ⟨hz.1,hz.2.2⟩
  unfold abstractContactShellFiberPiece
  rw [he]
  exact ((abstractContactShellChartDomainMeasurable A C fallback k).inter
    (abstractContactSlitPreimageMeasurable A i fallback _ ((show Continuous (Prod.fst : S→U) from continuous_fst).measurable hV))).inter
    ((measurableSet_singleton j).preimage
      (contactHemisphereTagMeasurable.comp (contactRoundDirectionMeasurable.comp measurable_snd)))

theorem abstractContactShellFiberPieceImage (k : Fin C.count) (j : Bool) (V : Set U) :
    abstractContactShellFiberPiece A C fallback k j V=
      abstractContactRadialCoordinateMap A (C.index k) (contactAngularPole j) ''
        (contactRadiusProductEquiv m '' (abstractContactAngularPiece A C fallback k j V ×ˢ Icc (1:ℝ) 2)) := by
  let i := C.index k
  let s := contactAngularPole j
  have hs := contactAngularPoleSq j
  let B := abstractContactRadialCoordinateMap A i s
  let W := abstractContactSlitChartWrite A i fallback
  ext z
  constructor
  · intro hz
    have hq : z.1∈(A.chart i).target := hz.1.1.1.1
    have hv : z.2≠0 := hz.1.1.1.2
    let r := A.norm i z.1 z.2
    have hr : r∈Icc (1:ℝ) 2 := hz.1.1.2.1
    let u := actualStereoY s (contactRoundDirection z.2)
    let a : ContactAngularCoordinates m := (z.1,u)
    have hdir : contactRoundDirection z.2∈actualStereoDomain s := by
      have h := contactAngularPoleDomain (contactRoundDirection z.2) (contactRoundDirectionUnit z.2 hv)
      rwa [hz.2] at h
    have he : B (contactRadiusProductEquiv m (a,r))=z := by
      rw [contactRadiusProductEquivApply]
      exact abstractContactRadialCoordinateRightInverse A i s hs z hq hv hdir
    obtain ⟨hSlit,hUnit,hW,hDirection⟩ := abstractContactAngularRadialReadout A fallback i s hs a hq r (by linarith [hr.1])
    let w := abstractContactAngularWrite A fallback i s a
    change W (B (contactRadiusProductEquiv m (a,r)))=(w.1,r) at hW
    change contactRoundDirection (B (contactRadiusProductEquiv m (a,r))).2=actualStereoX s a.2 at hDirection
    change w.2=1 at hUnit
    rw [he] at hW hDirection
    have hb : abstractContactRadialBase A w=abstractContactRadialBase A (W z) := by rw [hW];rfl
    have ha : a∈abstractContactAngularPiece A C fallback k j V := by
      refine ⟨hq,?_,?_,?_⟩
      · change contactHemisphereTag (actualStereoX s a.2)=j
        rw [←hDirection]
        exact hz.2
      · exact ⟨by change w.2∈Icc (1:ℝ) 2;rw [hUnit];norm_num,
          by change abstractContactRadialBase A w∈abstractContactBasePiece A C k
             rw [hb]
             exact hz.1.1.2.2⟩
      · have h := hz.1.2
        change (W z).1∈V at h
        rw [hW] at h
        exact h
    exact ⟨contactRadiusProductEquiv m (a,r),⟨(a,r),⟨ha,hr⟩,rfl⟩,he⟩
  · rintro ⟨z,⟨⟨a,r⟩,⟨ha,hr⟩,rfl⟩,rfl⟩
    let w := abstractContactAngularWrite A fallback i s a
    obtain ⟨hSlit,hUnit,hW,hDirection⟩ :=
      abstractContactAngularRadialReadout A fallback i s hs a ha.1 r (by linarith [hr.1])
    change W (B (contactRadiusProductEquiv m (a,r)))=(w.1,r) at hW
    change contactRoundDirection (B (contactRadiusProductEquiv m (a,r))).2=actualStereoX s a.2 at hDirection
    refine ⟨⟨⟨hSlit,?_⟩,?_⟩,?_⟩
    · change W (B (contactRadiusProductEquiv m (a,r)))∈abstractContactShellPiece A C k
      rw [hW]
      exact ⟨hr,ha.2.2.1.2⟩
    · change (W (B (contactRadiusProductEquiv m (a,r)))).1∈V
      rw [hW]
      exact ha.2.2.2
    · change contactHemisphereTag (contactRoundDirection (B (contactRadiusProductEquiv m (a,r))).2)=j
      rw [hDirection]
      exact ha.2.1

end
end HomogeneousRanders
