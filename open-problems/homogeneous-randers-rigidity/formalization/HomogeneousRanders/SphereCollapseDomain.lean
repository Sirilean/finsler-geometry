import HomogeneousRanders.SphereCoveringNoReturn
import HomogeneousRanders.LegendreLink
import HomogeneousRanders.SupportDifferentiability
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The actual closed radial disk with boundary collapsed

The collapsed sphere is the quotient by equality away from the boundary
and by the single boundary class. The parametrization is continuous on
the *whole* closed disk, including both the origin and the collapsed
boundary, by an explicit rational expression whose denominator is never
zero. The local homeomorphism of the actual exponential map is a
separate geometric obligation.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Topology
open scoped BigOperators

structure CollapseGauge (n : ℕ) where
  N : Vec (Fin n) → ℝ
  continuousN : Continuous N
  zeroN : N 0=0
  positiveN : ∀ v, v≠0 → 0<N v
  homogeneousN : ∀ v (t : ℝ), 0<t → N (t • v)=t*N v

theorem CollapseGauge.nonneg {n : ℕ} (G : CollapseGauge n) (v : Vec (Fin n)) :
    0≤G.N v := by
  by_cases h : v=0
  · subst v; rw [G.zeroN]
  · exact (G.positiveN v h).le

abbrev CollapseGaugeDisk {n : ℕ} (G : CollapseGauge n) (T : ℝ) :=
  {v : Vec (Fin n) // G.N v≤T}

def collapseGaugeSetoid {n : ℕ} (G : CollapseGauge n) (T : ℝ) :
    Setoid (CollapseGaugeDisk G T) where
  r a b := a=b ∨ (G.N a.val=T ∧ G.N b.val=T)
  iseqv := by
    constructor
    · intro a; exact Or.inl rfl
    · intro a b h
      rcases h with h|h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    · intro a b c hab hbc
      rcases hab with hab|hab
      · subst b; exact hbc
      · rcases hbc with hbc|hbc
        · subst c; exact Or.inr hab
        · exact Or.inr ⟨hab.1,hbc.2⟩

abbrev CollapseGaugeQuotient {n : ℕ} (G : CollapseGauge n) (T : ℝ) :=
  Quotient (collapseGaugeSetoid G T)

def collapseGaugeGap {n : ℕ} (G : CollapseGauge n) (T : ℝ)
    (v : Vec (Fin n)) : ℝ := T-G.N v

def collapseGaugeDen {n : ℕ} (G : CollapseGauge n) (T : ℝ)
    (v : Vec (Fin n)) : ℝ := dot v v+(collapseGaugeGap G T v)^2

theorem collapseGaugeDenPositive {n : ℕ} (G : CollapseGauge n)
    {T : ℝ} (hT : 0<T) (v : Vec (Fin n)) :
    0<collapseGaugeDen G T v := by
  by_cases hv : v=0
  · subst v
    simp [collapseGaugeDen,collapseGaugeGap,G.zeroN,dot]
    positivity
  · have hdot : 0<dot v v := roundDotSelfPositive v hv
    unfold collapseGaugeDen
    positivity

def collapseGaugeSphereVec {n : ℕ} (G : CollapseGauge n) (T : ℝ)
    (v : Vec (Fin n)) : Vec (Fin (n+1)) :=
  Fin.cons ((dot v v-(collapseGaugeGap G T v)^2)/collapseGaugeDen G T v)
    ((2*collapseGaugeGap G T v/collapseGaugeDen G T v) • v)

theorem collapseGaugeSphereHead {n : ℕ} (G : CollapseGauge n) (T : ℝ)
    (v : Vec (Fin n)) :
    collapseGaugeSphereVec G T v 0 =
      (dot v v-(collapseGaugeGap G T v)^2)/collapseGaugeDen G T v := by
  simp [collapseGaugeSphereVec]

theorem collapseGaugeSphereTail {n : ℕ} (G : CollapseGauge n) (T : ℝ)
    (v : Vec (Fin n)) :
    stereoTail (collapseGaugeSphereVec G T v) =
      (2*collapseGaugeGap G T v/collapseGaugeDen G T v) • v := by
  funext j
  simp [stereoTail,collapseGaugeSphereVec]

theorem collapseGaugeSphereUnit {n : ℕ} (G : CollapseGauge n)
    {T : ℝ} (hT : 0<T) (v : Vec (Fin n)) :
    OnSphere (collapseGaugeSphereVec G T v) := by
  unfold OnSphere
  rw [stereoSplit,collapseGaugeSphereHead,collapseGaugeSphereTail,stereoDotScale]
  have hd := ne_of_gt (collapseGaugeDenPositive G hT v)
  field_simp [hd]
  simp only [collapseGaugeDen]
  ring

def collapseGaugeSpherePoint {n : ℕ} (G : CollapseGauge n)
    {T : ℝ} (hT : 0<T) (v : CollapseGaugeDisk G T) : RoundSphereType n :=
  ⟨collapseGaugeSphereVec G T v.val,collapseGaugeSphereUnit G hT v.val⟩

theorem collapseGaugePointContinuous {n : ℕ} (G : CollapseGauge n)
    {T : ℝ} (hT : 0<T) : Continuous (collapseGaugeSpherePoint G hT) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  have hgap : Continuous (collapseGaugeGap G T) := continuous_const.sub G.continuousN
  have hden : Continuous (collapseGaugeDen G T) :=
    selfDotContinuous.add (hgap.pow 2)
  have hne : ∀ v : CollapseGaugeDisk G T, collapseGaugeDen G T v.val ≠ 0 :=
    fun v => (collapseGaugeDenPositive G hT v.val).ne'
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [collapseGaugeSphereHead]
    exact ((selfDotContinuous.sub (hgap.pow 2)).comp continuous_subtype_val).div
      (hden.comp continuous_subtype_val) hne
  · simp only [collapseGaugeSphereVec,Fin.cons_succ,Pi.smul_apply,smul_eq_mul]
    exact (((continuous_const.mul hgap).comp continuous_subtype_val).div
      (hden.comp continuous_subtype_val) hne).mul ((continuous_apply i).comp continuous_subtype_val)

theorem collapseGaugePointHeadOne {n : ℕ} (G : CollapseGauge n) {T : ℝ}
    (hT : 0<T) (v : CollapseGaugeDisk G T) :
    (collapseGaugeSpherePoint G hT v).val 0=1 ↔ G.N v.val=T := by
  have hd := ne_of_gt (collapseGaugeDenPositive G hT v.val)
  change collapseGaugeSphereVec G T v.val 0=1 ↔ G.N v.val=T
  rw [collapseGaugeSphereHead]
  constructor
  · intro h
    have he := (div_eq_iff hd).mp h
    unfold collapseGaugeDen collapseGaugeGap at he
    nlinarith
  · intro h
    have hgap : collapseGaugeGap G T v.val=0 := by simp [collapseGaugeGap,h]
    apply (div_eq_iff hd).mpr
    simp [collapseGaugeDen,hgap]

theorem collapseSphereHeadOneTailZero {n : ℕ} (x : RoundSphereType n)
    (hx : x.val 0=1) : stereoTail x.val=0 := by
  have h := stereoSplit x.val
  rw [show dot x.val x.val=1 from x.property,hx,one_mul] at h
  exact stereoDotZero _ (by linarith)

theorem collapseSphereHeadTailExt {n : ℕ} (x y : RoundSphereType n)
    (hh : x.val 0=y.val 0) (ht : stereoTail x.val=stereoTail y.val) :
    x=y := by
  apply Subtype.ext
  funext j
  refine Fin.cases hh (fun i => congrFun ht i) j

theorem collapseGaugeBoundarySame {n : ℕ} (G : CollapseGauge n) {T : ℝ}
    (hT : 0<T) (v w : CollapseGaugeDisk G T)
    (hv : G.N v.val=T) (hw : G.N w.val=T) :
    collapseGaugeSpherePoint G hT v=collapseGaugeSpherePoint G hT w := by
  have h₁ := (collapseGaugePointHeadOne G hT v).2 hv
  have h₂ := (collapseGaugePointHeadOne G hT w).2 hw
  exact collapseSphereHeadTailExt _ _ (h₁.trans h₂.symm)
    ((collapseSphereHeadOneTailZero _ h₁).trans (collapseSphereHeadOneTailZero _ h₂).symm)

theorem collapseGaugeInteriorProjection {n : ℕ} (G : CollapseGauge n) {T : ℝ}
    (hT : 0<T) (v : CollapseGaugeDisk G T) (hv : G.N v.val<T) :
    stereoNorthCoord (collapseGaugeSpherePoint G hT v).val =
      (collapseGaugeGap G T v.val)⁻¹ • v.val := by
  have hg : 0<collapseGaugeGap G T v.val := sub_pos.mpr hv
  have hd := ne_of_gt (collapseGaugeDenPositive G hT v.val)
  change stereoNorthCoord (collapseGaugeSphereVec G T v.val) = _
  rw [stereoNorthCoord,collapseGaugeSphereHead,collapseGaugeSphereTail,smul_smul]
  congr 1
  have hden : 1-(dot v.val v.val-(collapseGaugeGap G T v.val)^2)/
      collapseGaugeDen G T v.val =
      2*(collapseGaugeGap G T v.val)^2/collapseGaugeDen G T v.val := by
    field_simp [hd]
    simp only [collapseGaugeDen]
    ring
  rw [hden]
  field_simp [hd,hg.ne']

def collapseGaugeRecover {n : ℕ} (G : CollapseGauge n) (T : ℝ)
    (q : Vec (Fin n)) : Vec (Fin n) :=
  (T/(1+G.N q)) • q

theorem collapseGaugeRecoverInterior {n : ℕ} (G : CollapseGauge n)
    {T : ℝ} (hT : 0<T) (q : Vec (Fin n)) :
    G.N (collapseGaugeRecover G T q)<T := by
  have hpos : 0<1+G.N q := by linarith [G.nonneg q]
  rw [collapseGaugeRecover,G.homogeneousN q _ (div_pos hT hpos)]
  rw [div_mul_eq_mul_div,div_lt_iff₀ hpos]
  nlinarith

theorem collapseGaugeRecoverGap {n : ℕ} (G : CollapseGauge n)
    {T : ℝ} (hT : 0<T) (q : Vec (Fin n)) :
    collapseGaugeGap G T (collapseGaugeRecover G T q)=T/(1+G.N q) := by
  have hpos : 0<1+G.N q := by linarith [G.nonneg q]
  rw [collapseGaugeGap,collapseGaugeRecover,G.homogeneousN q _ (div_pos hT hpos)]
  field_simp [hpos.ne']; ring

theorem collapseGaugeRecoverProjection {n : ℕ} (G : CollapseGauge n)
    {T : ℝ} (hT : 0<T) (q : Vec (Fin n)) :
    let v : CollapseGaugeDisk G T := ⟨collapseGaugeRecover G T q,
      (collapseGaugeRecoverInterior G hT q).le⟩
    stereoNorthCoord (collapseGaugeSpherePoint G hT v).val=q := by
  intro v
  rw [collapseGaugeInteriorProjection G hT v (collapseGaugeRecoverInterior G hT q)]
  change (collapseGaugeGap G T (collapseGaugeRecover G T q))⁻¹ •
      collapseGaugeRecover G T q=q
  rw [collapseGaugeRecoverGap G hT q,collapseGaugeRecover,smul_smul,
    inv_mul_cancel₀ (div_ne_zero hT.ne' (by linarith [G.nonneg q])),one_smul]

theorem collapseGaugeProjectionRecover {n : ℕ} (G : CollapseGauge n)
    {T : ℝ} (hT : 0<T) (v : CollapseGaugeDisk G T) (hv : G.N v.val<T) :
    collapseGaugeRecover G T (stereoNorthCoord (collapseGaugeSpherePoint G hT v).val)=v.val := by
  rw [collapseGaugeInteriorProjection G hT v hv]
  have ha : 0<collapseGaugeGap G T v.val := sub_pos.mpr hv
  unfold collapseGaugeRecover
  rw [G.homogeneousN _ _ (inv_pos.mpr ha)]
  have hden : 1+(collapseGaugeGap G T v.val)⁻¹*G.N v.val =
      T/collapseGaugeGap G T v.val := by
    field_simp [ha.ne']
    simp only [collapseGaugeGap]
    ring
  rw [hden,smul_smul]
  have hscalar : T/(T/collapseGaugeGap G T v.val)*(collapseGaugeGap G T v.val)⁻¹=1 := by
    field_simp [ha.ne',hT.ne']
  rw [hscalar,one_smul]

theorem collapseGaugePointEqIff {n : ℕ} (G : CollapseGauge n)
    {T : ℝ} (hT : 0<T) (v w : CollapseGaugeDisk G T) :
    collapseGaugeSpherePoint G hT v=collapseGaugeSpherePoint G hT w ↔
      (collapseGaugeSetoid G T).r v w := by
  constructor
  · intro h
    by_cases hv : G.N v.val=T
    · right
      refine ⟨hv,(collapseGaugePointHeadOne G hT w).1 ?_⟩
      rw [←h]
      exact (collapseGaugePointHeadOne G hT v).2 hv
    · have hw : G.N w.val≠T := by
        intro hw
        exact hv ((collapseGaugePointHeadOne G hT v).1 (h.symm ▸
          (collapseGaugePointHeadOne G hT w).2 hw))
      left
      apply Subtype.ext
      rw [←collapseGaugeProjectionRecover G hT v (lt_of_le_of_ne v.property hv),
        h,collapseGaugeProjectionRecover G hT w (lt_of_le_of_ne w.property hw)]
  · rintro (rfl|⟨hv,hw⟩)
    · rfl
    · exact collapseGaugeBoundarySame G hT v w hv hw

theorem collapseGaugeBoundaryExists {n : ℕ} (G : CollapseGauge n)
    (hn : 1≤n) {T : ℝ} (hT : 0<T) :
    ∃ v : CollapseGaugeDisk G T, G.N v.val=T := by
  let u : Vec (Fin n) := fun _ => 1
  have hu : u≠0 := by
    intro h
    have he := congrFun h (⟨0,by omega⟩ : Fin n)
    norm_num [u] at he
  have huN := G.positiveN u hu
  let v : Vec (Fin n) := (T/G.N u) • u
  have hv : G.N v=T := by
    change G.N ((T/G.N u) • u)=T
    rw [G.homogeneousN u _ (div_pos hT huN),div_mul_cancel₀ _ huN.ne']
  exact ⟨⟨v,hv.le⟩,hv⟩

theorem collapseGaugePointSurjective {n : ℕ} (G : CollapseGauge n)
    (hn : 1≤n) {T : ℝ} (hT : 0<T) :
    Surjective (collapseGaugeSpherePoint G hT) := by
  intro x
  by_cases hnorth : x.val 0=1
  · obtain ⟨v,hv⟩ := collapseGaugeBoundaryExists G hn hT
    have h₁ := (collapseGaugePointHeadOne G hT v).2 hv
    exact ⟨v,collapseSphereHeadTailExt _ _ (h₁.trans hnorth.symm)
      ((collapseSphereHeadOneTailZero _ h₁).trans (collapseSphereHeadOneTailZero _ hnorth).symm)⟩
  · let q := stereoNorthCoord x.val
    let v : CollapseGaugeDisk G T :=
      ⟨collapseGaugeRecover G T q,(collapseGaugeRecoverInterior G hT q).le⟩
    have hw : (collapseGaugeSpherePoint G hT v).val 0≠1 := by
      intro h
      have he := (collapseGaugePointHeadOne G hT v).1 h
      exact (ne_of_lt (collapseGaugeRecoverInterior G hT q)) he
    refine ⟨v,?_⟩
    apply Subtype.ext
    rw [←stereoNorthInvCoord _ (collapseGaugeSpherePoint G hT v).property hw,
      collapseGaugeRecoverProjection G hT q]
    exact stereoNorthInvCoord x.val x.property hnorth

def collapseGaugeQuotientMap {n : ℕ} (G : CollapseGauge n) {T : ℝ}
    (hT : 0<T) : CollapseGaugeQuotient G T → RoundSphereType n :=
  Quotient.lift (collapseGaugeSpherePoint G hT)
    (fun v w h => (collapseGaugePointEqIff G hT v w).2 h)

theorem collapseGaugeQuotientContinuous {n : ℕ} (G : CollapseGauge n) {T : ℝ}
    (hT : 0<T) : Continuous (collapseGaugeQuotientMap G hT) :=
  (collapseGaugePointContinuous G hT).quotient_lift _

theorem collapseGaugeQuotientBijective {n : ℕ} (G : CollapseGauge n)
    (hn : 1≤n) {T : ℝ} (hT : 0<T) :
    Bijective (collapseGaugeQuotientMap G hT) := by
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro v w h
    exact Quotient.sound ((collapseGaugePointEqIff G hT v w).1 h)
  · intro a
    obtain ⟨v,hv⟩ := collapseGaugePointSurjective G hn hT a
    exact ⟨Quotient.mk _ v,hv⟩

/-- This is the genuine disk quotient with the coinduced topology,
not a sphere given a posteriori using the geodesic endpoint map. -/
def collapseGaugeHomeo {n : ℕ} (G : CollapseGauge n)
    (hn : 1≤n) {T : ℝ} (hT : 0<T)
    (hc : IsCompact {v : Vec (Fin n) | G.N v≤T}) :
    CollapseGaugeQuotient G T ≃ₜ RoundSphereType n := by
  letI : CompactSpace (CollapseGaugeDisk G T) := isCompact_iff_compactSpace.mp hc
  letI : CompactSpace (CollapseGaugeQuotient G T) := inferInstance
  exact (Equiv.ofBijective _ (collapseGaugeQuotientBijective G hn hT)).toHomeomorphOfContinuousClosed (collapseGaugeQuotientContinuous G hT)
      (collapseGaugeQuotientContinuous G hT).isClosedMap


section ActualFinslerDisk

/-- The original tangent fibre as a real linear subspace. -/
def collapseTangentSubmodule {ι : Type*} [Fintype ι] (x : Vec ι) :
    Submodule ℝ (Vec ι) where
  carrier := tangentSpace x
  zero_mem' := by simp [tangentSpace,Tangent,dot]
  add_mem' := by
    intro y z hy hz
    change dot x (y+z)=0
    rw [dotAddRight,show dot x y=0 from hy,show dot x z=0 from hz,add_zero]
  smul_mem' := by
    intro c y hy
    change dot x (c • y)=0
    rw [dotSmulRight,show dot x y=0 from hy,mul_zero]

def collapseChartTangentLinearMap {n : ℕ} (C : SphereChart (Fin (n+1)) n)
    (q : Vec (Fin n)) (hq : q∈C.U) :
    Vec (Fin n) →ₗ[ℝ] collapseTangentSubmodule (C.X q) :=
  LinearMap.codRestrict _ (fderiv ℝ C.X q).toLinearMap (C.tangentImage q hq)

theorem collapseChartTangentLinearMapBijective {n : ℕ}
    (C : SphereChart (Fin (n+1)) n) (q : Vec (Fin n)) (hq : q∈C.U) :
    Bijective (collapseChartTangentLinearMap C q hq) := by
  constructor
  · intro a b h
    let w := (fderiv ℝ C.X q) b
    obtain ⟨v,hv,huniq⟩ := C.tangentBijective q hq w (C.tangentImage q hq b)
    have hab : (fderiv ℝ C.X q) a=w := congrArg Subtype.val h
    exact (huniq a hab).trans (huniq b rfl).symm
  · intro w
    obtain ⟨v,hv,_⟩ := C.tangentBijective q hq w.val w.property
    exact ⟨v,Subtype.ext hv⟩

/-- The real chart differential, not an arbitrary identification of
the tangent fibre, identifies the actual tangent subspace with n
coordinates. Its inverse is continuous by finite dimension. -/
def collapseChartTangentEquiv {n : ℕ}
    (C : SphereChart (Fin (n+1)) n) (q : Vec (Fin n)) (hq : q∈C.U) :
    Vec (Fin n) ≃L[ℝ] collapseTangentSubmodule (C.X q) :=
  (LinearEquiv.ofBijective (collapseChartTangentLinearMap C q hq)
    (collapseChartTangentLinearMapBijective C q hq)).toContinuousLinearEquiv

theorem collapseChartTangentNonzero {n : ℕ} (hn : 1≤n)
    (C : SphereChart (Fin (n+1)) n) (q : Vec (Fin n)) (hq : q∈C.U) :
    ∃ v : Vec (Fin (n+1)), Tangent (C.X q) v ∧ v≠0 := by
  let u : Vec (Fin n) := fun _ => 1
  have hu : u≠0 := by
    intro h
    have hz := congrFun h (⟨0,by omega⟩ : Fin n)
    norm_num [u] at hz
  let A := collapseChartTangentEquiv C q hq
  refine ⟨(A u).val,(A u).property,?_⟩
  intro h
  apply hu
  apply A.injective
  rw [map_zero]
  exact Subtype.ext h

/-- The gauge on chart coordinates is exactly the given Finsler norm
of the genuine chart differential. Positivity, positive homogeneity
and continuity are all proved from the original SphereMetric field
and its established continuity on the tangent fibre. -/
def actualCollapseGauge {n : ℕ} (hn : 1≤n)
    (F : SphereMetric (Fin (n+1))) (C : SphereChart (Fin (n+1)) n)
    (q : Vec (Fin n)) (hq : q∈C.U) : CollapseGauge n := by
  let A := collapseChartTangentEquiv C q hq
  have hx := C.sphereImage q hq
  have hcontinuous : Continuous (fun z : collapseTangentSubmodule (C.X q) =>
      F.F (C.X q) z.val) := by
    obtain ⟨p,hp,hpn⟩ := collapseChartTangentNonzero hn C q hq
    exact continuousOn_iff_continuous_restrict.mp (continuousOnTangent F _ p hx hp hpn)
  refine
    { N := fun u => F.F (C.X q) (A u).val
      continuousN := hcontinuous.comp A.continuous
      zeroN := ?_
      positiveN := ?_
      homogeneousN := ?_ }
  · rw [map_zero]
    exact F.zero _ hx
  · intro u hu
    apply F.positive _ _ hx (A u).property
    intro h
    apply hu
    apply A.injective
    rw [map_zero]
    exact Subtype.ext h
  · intro u t ht
    rw [map_smul]
    exact F.posHomogeneous _ _ _ hx (A u).property ht

abbrev ActualFinslerRadiusBall {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x : Vec ι) (T : ℝ) :=
  {v : Vec ι // Tangent x v ∧ F.F x v≤T}

def actualFinslerCollapseSetoid {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x : Vec ι) (T : ℝ) :
    Setoid (ActualFinslerRadiusBall F x T) where
  r a b := a=b ∨ (F.F x a.val=T ∧ F.F x b.val=T)
  iseqv := by
    constructor
    · intro a; exact Or.inl rfl
    · intro a b h
      rcases h with h|h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    · intro a b c hab hbc
      rcases hab with hab|hab
      · subst b; exact hbc
      · rcases hbc with hbc|hbc
        · subst c; exact Or.inr hab
        · exact Or.inr ⟨hab.1,hbc.2⟩

abbrev ActualFinslerCollapse {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x : Vec ι) (T : ℝ) :=
  Quotient (actualFinslerCollapseSetoid F x T)

/-- The original radius-T F-ball is exactly the dilation of the
already proved compact unit F-ball. -/
theorem actualFinslerRadiusBallCompact {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x p : Vec ι) (hx : OnSphere x)
    (hp : Tangent x p) (hpn : p≠0) {T : ℝ} (hT : 0<T) :
    IsCompact {v : Vec ι | Tangent x v ∧ F.F x v≤T} := by
  have he : (fun v : Vec ι => T • v) '' fUnitBall F x =
      {v : Vec ι | Tangent x v ∧ F.F x v≤T} := by
    apply Set.Subset.antisymm
    · rintro _ ⟨v,hv,rfl⟩
      exact ⟨tangentScaled x v T hv.1,by
        rw [F.posHomogeneous x v T hx hv.1 hT]
        exact mul_le_of_le_one_right hT.le hv.2⟩
    · intro v hv
      refine ⟨T⁻¹ • v,⟨tangentScaled x v _ hv.1,?_⟩,?_⟩
      · rw [F.posHomogeneous x v _ hx hv.1 (inv_pos.mpr hT)]
        simpa [hT.ne'] using mul_le_mul_of_nonneg_left hv.2 (inv_nonneg.mpr hT.le)
      · change T • (T⁻¹ • v)=v
        rw [smul_smul,mul_inv_cancel₀ hT.ne',one_smul]
  rw [←he]
  exact (fUnitBallCompact F x p hx hp hpn).image (by fun_prop)

def actualCollapseDiskHomeo {n : ℕ} (hn : 1≤n)
    (F : SphereMetric (Fin (n+1))) (C : SphereChart (Fin (n+1)) n)
    (q : Vec (Fin n)) (hq : q∈C.U) (T : ℝ) :
    ActualFinslerRadiusBall F (C.X q) T ≃ₜ CollapseGaugeDisk (actualCollapseGauge hn F C q hq) T := by
  let A := collapseChartTangentEquiv C q hq
  refine
    { toFun := fun v => ⟨A.symm ⟨v.val,v.property.1⟩,?_⟩
      invFun := fun u => ⟨(A u.val).val,⟨(A u.val).property,u.property⟩⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · change F.F (C.X q) ((A (A.symm ⟨v.val,v.property.1⟩)).val)≤T
    rw [A.apply_symm_apply]
    exact v.property.2
  · intro v
    apply Subtype.ext
    change ((A (A.symm ⟨v.val,v.property.1⟩)).val)=v.val
    rw [A.apply_symm_apply]
  · intro u
    apply Subtype.ext
    change A.symm (A u.val)=u.val
    exact A.symm_apply_apply _
  · apply Continuous.subtype_mk
    exact A.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  · apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (A.continuous.comp continuous_subtype_val)

theorem actualCollapseDiskHomeoNorm {n : ℕ} (hn : 1≤n)
    (F : SphereMetric (Fin (n+1))) (C : SphereChart (Fin (n+1)) n)
    (q : Vec (Fin n)) (hq : q∈C.U) (T : ℝ)
    (v : ActualFinslerRadiusBall F (C.X q) T) :
    (actualCollapseGauge hn F C q hq).N
      (actualCollapseDiskHomeo hn F C q hq T v).val=F.F (C.X q) v.val := by
  let A := collapseChartTangentEquiv C q hq
  change F.F (C.X q) ((A (A.symm ⟨v.val,v.property.1⟩)).val)=F.F (C.X q) v.val
  rw [A.apply_symm_apply]

/-- Descend a genuine relation-preserving homeomorphism to the
actual topological quotients on the two disk presentations. -/
def collapseRelationHomeo {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (s : Setoid A) (t : Setoid B) (e : A ≃ₜ B)
    (h : ∀ a b, s.r a b ↔ t.r (e a) (e b)) : Quotient s ≃ₜ Quotient t := by
  have hf : ∀ a b, s.r a b → t.r (e a) (e b) := fun a b => (h a b).1
  have hg : ∀ a b, t.r a b → s.r (e.symm a) (e.symm b) := by
    intro a b hab
    apply (h _ _).2
    simpa only [e.apply_symm_apply] using hab
  let f : Quotient s → Quotient t := Quotient.map' e hf
  let g : Quotient t → Quotient s := Quotient.map' e.symm hg
  refine
    { toFun := f
      invFun := g
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := e.continuous.quotient_map' (by intro a b h; exact hf a b h)
      continuous_invFun := e.symm.continuous.quotient_map' (by intro a b h; exact hg a b h) }
  · intro a
    refine Quotient.inductionOn a ?_
    intro v
    change Quotient.mk s (e.symm (e v))=Quotient.mk s v
    rw [e.symm_apply_apply]
  · intro b
    refine Quotient.inductionOn b ?_
    intro v
    change Quotient.mk t (e (e.symm v))=Quotient.mk t v
    rw [e.apply_symm_apply]

def actualCollapseQuotientGaugeHomeo {n : ℕ} (hn : 1≤n)
    (F : SphereMetric (Fin (n+1))) (C : SphereChart (Fin (n+1)) n)
    (q : Vec (Fin n)) (hq : q∈C.U) (T : ℝ) :
    ActualFinslerCollapse F (C.X q) T ≃ₜ
      CollapseGaugeQuotient (actualCollapseGauge hn F C q hq) T := by
  let G := actualCollapseGauge hn F C q hq
  let E := actualCollapseDiskHomeo hn F C q hq T
  apply collapseRelationHomeo (actualFinslerCollapseSetoid F (C.X q) T)
    (collapseGaugeSetoid G T) E
  intro a b
  change (a=b ∨ (F.F (C.X q) a.val=T ∧ F.F (C.X q) b.val=T)) ↔
    (E a=E b ∨ (G.N (E a).val=T ∧ G.N (E b).val=T))
  rw [actualCollapseDiskHomeoNorm hn F C q hq T a,
    actualCollapseDiskHomeoNorm hn F C q hq T b]
  exact or_congr (⟨fun h => congrArg E h,fun h => E.injective h⟩) Iff.rfl

/-- The actual original F-ball boundary quotient at a point with a
genuine chart is homeomorphic to the original round coordinate sphere.
All objects use the prescribed quotient topology. -/
def actualFinslerCollapseHomeoAtChart {n : ℕ}
    (hn : 1≤n) (F : SphereMetric (Fin (n+1))) (C : SphereChart (Fin (n+1)) n)
    (q : Vec (Fin n)) (hq : q∈C.U) {T : ℝ} (hT : 0<T) :
    ActualFinslerCollapse F (C.X q) T ≃ₜ RoundSphereType n := by
  let G := actualCollapseGauge hn F C q hq
  let E := actualCollapseDiskHomeo hn F C q hq T
  let p := Classical.choose (collapseChartTangentNonzero hn C q hq)
  have hp := (Classical.choose_spec (collapseChartTangentNonzero hn C q hq)).1
  have hpn := (Classical.choose_spec (collapseChartTangentNonzero hn C q hq)).2
  have hcF := actualFinslerRadiusBallCompact F _ p (C.sphereImage q hq) hp hpn hT
  letI : CompactSpace (ActualFinslerRadiusBall F (C.X q) T) :=
    isCompact_iff_compactSpace.mp hcF
  have he : Set.range (fun v : ActualFinslerRadiusBall F (C.X q) T => (E v).val) =
      {u : Vec (Fin n) | G.N u≤T} := by
    apply Set.Subset.antisymm
    · rintro _ ⟨v,rfl⟩
      exact (E v).property
    · intro u hu
      exact ⟨E.symm ⟨u,hu⟩,congrArg Subtype.val (E.apply_symm_apply ⟨u,hu⟩)⟩
  have hcG : IsCompact {u : Vec (Fin n) | G.N u≤T} := by
    rw [←he]
    exact isCompact_range (continuous_subtype_val.comp E.continuous)
  exact (actualCollapseQuotientGaugeHomeo hn F C q hq T).trans
    (collapseGaugeHomeo G hn hT hcG)

/-- An original atlas proof supplies the chart, so no global linear
identification is added as an assumption. -/
theorem actualFinslerCollapseHomeoExists {n : ℕ} (hn : 1≤n)
    (F : SphereMetric (Fin (n+1))) (hA : HasAtlas (ι:=Fin (n+1)) n)
    (x : Vec (Fin (n+1))) (hx : OnSphere x) {T : ℝ} (hT : 0<T) :
    Nonempty (ActualFinslerCollapse F x T ≃ₜ RoundSphereType n) := by
  obtain ⟨C,q,hq,hxq⟩ := hA x hx
  rw [←hxq]
  exact ⟨actualFinslerCollapseHomeoAtChart hn F C q hq hT⟩

def actualFinslerCollapseHomeo {n : ℕ} (hn : 1≤n)
    (F : SphereMetric (Fin (n+1))) (hA : HasAtlas (ι:=Fin (n+1)) n)
    (x : Vec (Fin (n+1))) (hx : OnSphere x) {T : ℝ} (hT : 0<T) :
    ActualFinslerCollapse F x T ≃ₜ RoundSphereType n :=
  Classical.choice (actualFinslerCollapseHomeoExists hn F hA x hx hT)

theorem actualFinslerCollapseCompact {n : ℕ} (hn : 1≤n)
    (F : SphereMetric (Fin (n+1))) (hA : HasAtlas (ι:=Fin (n+1)) n)
    (x : Vec (Fin (n+1))) (hx : OnSphere x) {T : ℝ} (hT : 0<T) :
    CompactSpace (ActualFinslerCollapse F x T) := by
  obtain ⟨C,q,hq,hxq⟩ := hA x hx
  obtain ⟨p,hp,hpn⟩ := collapseChartTangentNonzero hn C q hq
  rw [hxq] at hp
  letI : CompactSpace (ActualFinslerRadiusBall F x T) :=
    isCompact_iff_compactSpace.mp (actualFinslerRadiusBallCompact F x p hx hp hpn hT)
  infer_instance

theorem actualFinslerCollapseT2 {n : ℕ} (hn : 1≤n)
    (F : SphereMetric (Fin (n+1))) (hA : HasAtlas (ι:=Fin (n+1)) n)
    (x : Vec (Fin (n+1))) (hx : OnSphere x) {T : ℝ} (hT : 0<T) :
    T2Space (ActualFinslerCollapse F x T) :=
  let H := actualFinslerCollapseHomeo hn F hA x hx hT
  T2Space.of_injective_continuous H.injective H.continuous

theorem actualFinslerCollapsePathConnected {n : ℕ} (hn : 2≤n)
    (F : SphereMetric (Fin (n+1))) (hA : HasAtlas (ι:=Fin (n+1)) n)
    (x : Vec (Fin (n+1))) (hx : OnSphere x) {T : ℝ} (hT : 0<T) :
    PathConnectedSpace (ActualFinslerCollapse F x T) := by
  letI := sphereCoordinatePathConnected n hn
  let H := actualFinslerCollapseHomeo (by omega) F hA x hx hT
  exact H.symm.surjective.pathConnectedSpace H.symm.continuous


/-- The quotient descent is the original disk map, with precisely
the common-boundary endpoint identification. -/
def actualFinslerCollapseDescend {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (x : Vec (Fin (n+1))) (T : ℝ)
    (ex : ActualFinslerRadiusBall F x T → RoundSphereType n)
    (hBoundary : ∀ v w, F.F x v.val=T → F.F x w.val=T → ex v=ex w) :
    ActualFinslerCollapse F x T → RoundSphereType n :=
  Quotient.lift ex (fun v w h => by
    change v=w ∨ (F.F x v.val=T ∧ F.F x w.val=T) at h
    rcases h with h|⟨hv,hw⟩
    · exact congrArg ex h
    · exact hBoundary v w hv hw)

theorem actualFinslerCollapseDescendContinuous {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (x : Vec (Fin (n+1))) (T : ℝ)
    (ex : ActualFinslerRadiusBall F x T → RoundSphereType n)
    (hc : Continuous ex)
    (hBoundary : ∀ v w, F.F x v.val=T → F.F x w.val=T → ex v=ex w) :
    Continuous (actualFinslerCollapseDescend F x T ex hBoundary) :=
  hc.quotient_lift _

theorem actualFinslerCollapseDescendMk {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (x : Vec (Fin (n+1))) (T : ℝ)
    (ex : ActualFinslerRadiusBall F x T → RoundSphereType n)
    (hBoundary : ∀ v w, F.F x v.val=T → F.F x w.val=T → ex v=ex w)
    (v : ActualFinslerRadiusBall F x T) :
    actualFinslerCollapseDescend F x T ex hBoundary (Quotient.mk _ v)=ex v := rfl

def actualFinslerBallOrigin {n : ℕ} (F : SphereMetric (Fin (n+1)))
    (x : Vec (Fin (n+1))) (hx : OnSphere x) {T : ℝ} (hT : 0<T) :
    ActualFinslerRadiusBall F x T :=
  ⟨0,by simp [Tangent,dot],by rw [F.zero x hx]; exact hT.le⟩

/-- Exact global topological handoff to the geodesic endpoint proof:
the atlas and actual norm prove the required properties of the original
closed-ball boundary quotient. Once the descended exponential has
been independently proved locally homeomorphic (including the collapsed
point using the terminal-velocity and reverse-exponential charts), its
only possible equal fibres are the boundary equivalence classes. -/
theorem actualFinslerCollapseEndpointFibres {n : ℕ} (hn : 2≤n)
    (F : SphereMetric (Fin (n+1))) (hA : HasAtlas (ι:=Fin (n+1)) n)
    (x : Vec (Fin (n+1))) (hx : OnSphere x) {T : ℝ} (hT : 0<T)
    (ex : ActualFinslerRadiusBall F x T → RoundSphereType n)
    (hBoundary : ∀ v w, F.F x v.val=T → F.F x w.val=T → ex v=ex w)
    (hLocal : IsLocalHomeomorph (actualFinslerCollapseDescend F x T ex hBoundary)) :
    ∀ v w : ActualFinslerRadiusBall F x T, ex v=ex w →
      v=w ∨ (F.F x v.val=T ∧ F.F x w.val=T) := by
  letI := actualFinslerCollapseCompact (by omega) F hA x hx hT
  letI := actualFinslerCollapseT2 (by omega) F hA x hx hT
  letI := actualFinslerCollapsePathConnected hn F hA x hx hT
  have hinj := sphereCompactLocalHomeomorphNoReturn hn
    (actualFinslerCollapseDescend F x T ex hBoundary) hLocal
  intro v w he
  have hq : Quotient.mk (actualFinslerCollapseSetoid F x T) v =
      Quotient.mk (actualFinslerCollapseSetoid F x T) w := hinj he
  exact Quotient.exact hq

/-- In particular the original geodesic exponential cannot return
to its origin at any nonzero vector in the closed ball, once its true
local-homeomorphism hypotheses have been established. The positive
radius keeps the origin out of the collapsed boundary class. -/
theorem actualFinslerCollapseNoReturn {n : ℕ} (hn : 2≤n)
    (F : SphereMetric (Fin (n+1))) (hA : HasAtlas (ι:=Fin (n+1)) n)
    (x : Vec (Fin (n+1))) (hx : OnSphere x) {T : ℝ} (hT : 0<T)
    (ex : ActualFinslerRadiusBall F x T → RoundSphereType n)
    (hBoundary : ∀ v w, F.F x v.val=T → F.F x w.val=T → ex v=ex w)
    (hLocal : IsLocalHomeomorph (actualFinslerCollapseDescend F x T ex hBoundary)) :
    ∀ v : ActualFinslerRadiusBall F x T, v.val≠0 →
      ex v≠ex (actualFinslerBallOrigin F x hx hT) := by
  intro v hv he
  rcases actualFinslerCollapseEndpointFibres hn F hA x hx hT ex hBoundary hLocal
      v (actualFinslerBallOrigin F x hx hT) he with h|⟨_,h⟩
  · exact hv (congrArg Subtype.val h)
  · change F.F x 0=T at h
    rw [F.zero x hx] at h
    linarith

end ActualFinslerDisk
end
end HomogeneousRanders
