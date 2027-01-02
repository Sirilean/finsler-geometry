import HomogeneousRanders.Legendre

/-!
# Compactness and actual support maximizers

The Finsler norm in SphereMetric is smooth away from the zero tangent
vector. The proof of compactness uses a continuous tangent restriction
at zero, obtained from the upper bound on a compact round indicatrix.
The conclusion is an actual maximizer of the support of the unit ball.
-/
namespace HomogeneousRanders
set_option autoImplicit false
open scoped Topology
noncomputable section
open scoped BigOperators

def roundTangentSphere {ι : Type*} [Fintype ι] (x : Vec ι) : Set (Vec ι) :=
  {y | Tangent x y ∧ dot y y=1}

def tangentSpace {ι : Type*} [Fintype ι] (x : Vec ι) : Set (Vec ι) :=
  {y | Tangent x y}

def fUnitBall {ι : Type*} [Fintype ι] (F : SphereMetric ι)
    (x : Vec ι) : Set (Vec ι) :=
  {y | Tangent x y ∧ F.F x y≤1}

theorem fixedDotContinuous {ι : Type*} [Fintype ι] (x : Vec ι) :
    Continuous (fun y : Vec ι => dot x y) := by
  unfold dot
  fun_prop

theorem selfDotContinuous {ι : Type*} [Fintype ι] :
    Continuous (fun y : Vec ι => dot y y) := by
  unfold dot
  fun_prop

theorem roundLengthContinuous {ι : Type*} [Fintype ι] :
    Continuous (roundLength : Vec ι → ℝ) := by
  exact Real.continuous_sqrt.comp selfDotContinuous

theorem tangentSpaceClosed {ι : Type*} [Fintype ι] (x : Vec ι) :
    IsClosed (tangentSpace x) :=
  isClosed_eq (fixedDotContinuous x) continuous_const

theorem roundTangentSphereClosed {ι : Type*} [Fintype ι] (x : Vec ι) :
    IsClosed (roundTangentSphere x) :=
  (tangentSpaceClosed x).inter (isClosed_eq selfDotContinuous continuous_const)

/-- Finite-dimensional compactness via the explicit compact product cube. -/
theorem roundTangentSphereCompact {ι : Type*} [Fintype ι] (x : Vec ι) :
    IsCompact (roundTangentSphere x) := by
  let box : Set (Vec ι) := Set.pi Set.univ (fun _ => Set.Icc (-1:ℝ) 1)
  have hbox : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
  apply hbox.of_isClosed_subset (roundTangentSphereClosed x)
  intro y hy i hi
  have hu : roundLength y=1 := by
    rw [roundLength,hy.2]
    norm_num
  have h := componentAbsLeRoundLength y i
  rw [hu] at h
  exact abs_le.mp h

theorem roundTangentSphereNonempty {ι : Type*} [Fintype ι]
    (x y : Vec ι) (hy : Tangent x y) (hn : y≠0) :
    (roundTangentSphere x).Nonempty :=
  ⟨(roundLength y)⁻¹ • y,tangentScaled x y _ hy,normalizedRoundDirection y hn⟩

theorem projectionTangentIdentity {ι : Type*} [Fintype ι]
    (x y : Vec ι) (hx : OnSphere x) (hy : Tangent x y) :
    tangentProjection x y=y := by
  funext i
  unfold tangentProjection
  have h : dot x y=0 := hy
  rw [show dot x x=1 from hx,h]
  simp

theorem continuousOnRoundTangentSphere {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x : Vec ι) (hx : OnSphere x) :
    ContinuousOn (F.F x) (roundTangentSphere x) := by
  have hmaps : Set.MapsTo (fun y : Vec ι => (x,y))
      (roundTangentSphere x) slitAmbient := by
    intro y hy
    refine ⟨?_,?_⟩
    · change 0<dot x x
      rw [show dot x x=1 from hx]; norm_num
    · change tangentProjection x y≠0
      rw [projectionTangentIdentity x y hx hy.1]
      intro hz
      have h := hy.2
      rw [hz] at h
      simp [dot] at h
  simpa using F.smoothSlit.continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn hmaps

/-- Positive coercivity from the genuine compact round tangent sphere. -/
theorem supportSetsBounded {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x p : Vec ι) (hx : OnSphere x)
    (hp : Tangent x p) (hpn : p≠0) :
    ∀ q : Vec ι, BddAbove (supportSet F x q) := by
  obtain ⟨c,hc,hmin⟩ := positiveLowerFromCompact F x hx
    (roundTangentSphereCompact x) (roundTangentSphereNonempty x p hp hpn)
    (continuousOnRoundTangentSphere F x hx)
  intro q
  exact supportBoundedFromCoercive F x q c hc
    (fun y hy => tangentLowerBound F x y hx hy c hmin)

/-- Maximum of F on the round unit tangent sphere, supplying an upper
linear bound used only to prove continuity at the zero section. -/
theorem upperBoundOnTangent {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x p : Vec ι) (hx : OnSphere x)
    (hp : Tangent x p) (hpn : p≠0) :
    ∃ C : ℝ, 0<C ∧ ∀ y, Tangent x y → F.F x y≤C*roundLength y := by
  obtain ⟨z,hz,hmax⟩ := (roundTangentSphereCompact x).exists_isMaxOn
    (roundTangentSphereNonempty x p hp hpn) (continuousOnRoundTangentSphere F x hx)
  have hzn : z≠0 := by
    intro h0
    have h:=hz.2
    rw [h0] at h
    simp [dot] at h
  refine ⟨F.F x z,F.positive x z hx hz.1 hzn,?_⟩
  intro y hy
  by_cases h0 : y=0
  · subst y
    rw [F.zero x hx]
    simp [roundLength,dot]
  · let r:=roundLength y
    let w:=r⁻¹ • y
    have hr : 0<r := roundLengthPositive y h0
    have hwt : Tangent x w := tangentScaled x y r⁻¹ hy
    have hwu : dot w w=1 := normalizedRoundDirection y h0
    have hh : F.F x w≤F.F x z := hmax ⟨hwt,hwu⟩
    have hF := F.posHomogeneous x w r hx hwt hr
    rw [scaledNormalizedDirection y h0] at hF
    rw [hF]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hh hr.le

theorem normNonnegOnTangent {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x y : Vec ι) (hx : OnSphere x)
    (hy : Tangent x y) : 0≤F.F x y := by
  by_cases h : y=0
  · rw [h,F.zero x hx]
  · exact (F.positive x y hx hy h).le

/-- Continuity at zero in the true tangent fibre, using the exact
compact upper bound, not any extra global continuity hypothesis. -/
theorem continuousAtZeroInTangent {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x : Vec ι) (hx : OnSphere x)
    (C : ℝ) (hC : ∀ y, Tangent x y → F.F x y≤C*roundLength y) :
    ContinuousWithinAt (F.F x) (tangentSpace x) 0 := by
  have hcont : ContinuousAt (fun y : Vec ι => C*roundLength y) 0 :=
    (continuous_const.mul roundLengthContinuous).continuousAt
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hcont ε hε
  refine ⟨δ,hδ,?_⟩
  intro y hy hdist
  have hraw := hd hdist
  have h0 : C*roundLength (0 : Vec ι)=0 := by
    simp [roundLength,dot]
  rw [h0, Real.dist_eq] at hraw
  have hnonneg := normNonnegOnTangent F x y hx hy
  have hbound := hC y hy
  rw [F.zero x hx,Real.dist_eq,sub_zero,abs_of_nonneg hnonneg]
  rw [sub_zero] at hraw
  linarith [le_abs_self (C*roundLength y)]

theorem continuousOnTangent {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x p : Vec ι) (hx : OnSphere x)
    (hp : Tangent x p) (hpn : p≠0) :
    ContinuousOn (F.F x) (tangentSpace x) := by
  obtain ⟨C,_hC,hupper⟩ := upperBoundOnTangent F x p hx hp hpn
  intro y hy
  by_cases hz : y=0
  · subst y
    exact continuousAtZeroInTangent F x hx C hupper
  · have hmap : (x,y)∈slitAmbient := by
      refine ⟨?_,?_⟩
      · change 0<dot x x
        rw [show dot x x=1 from hx]; norm_num
      · change tangentProjection x y≠0
        rw [projectionTangentIdentity x y hx hy]
        exact hz
    have hOpen : IsOpen (slitAmbient : Set (Vec ι × Vec ι)) := by
      -- The nonzero projection set is open on dot x x>0.
      -- The local neighborhood proof avoids needing a global
      -- continuity statement for division at x=0.
      rw [isOpen_iff_mem_nhds]
      intro z hz'
      have hD : ContinuousAt (fun w : Vec ι × Vec ι => dot w.1 w.1) z := by
        exact selfDotContinuous.continuousAt.comp continuous_fst.continuousAt
      have hpos : ∀ᶠ w in 𝓝 z, 0<dot w.1 w.1 :=
        hD.eventually (lt_mem_nhds hz'.1)
      have hproj : ContinuousAt (fun w : Vec ι × Vec ι => tangentProjection w.1 w.2) z := by
        unfold tangentProjection dot
        fun_prop (disch := exact ne_of_gt hz'.1)
      have hnonzero : ∀ᶠ w in 𝓝 z, tangentProjection w.1 w.2≠0 :=
        hproj.eventually (eventually_ne_nhds hz'.2)
      exact hpos.and hnonzero
    have hlocal := F.smoothSlit.continuousOn.continuousAt (hOpen.mem_nhds hmap)
    exact (hlocal.comp (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt

/-- With an actual compact F-ball, its linear support maximum is
attained. This lemma is not a compactness assumption of the main theorem. -/
theorem supportMaxAttainedFromCompact {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x p : Vec ι) (hx : OnSphere x)
    (hc : IsCompact (fUnitBall F x))
    (hb : BddAbove (supportSet F x p)) :
    ∃ y, y∈fUnitBall F x ∧ dot p y=support F.F x p := by
  have hne : (fUnitBall F x).Nonempty := by
    refine ⟨0,?_,?_⟩
    · simp [Tangent,dot]
    · rw [F.zero x hx]; norm_num
  obtain ⟨y,hy,hmax⟩ := hc.exists_isMaxOn hne (fixedDotContinuous p).continuousOn
  refine ⟨y,hy,le_antisymm (pairingLeSupport F x p y hb hy.1 hy.2) ?_⟩
  change sSup (supportSet F x p)≤dot p y
  apply csSup_le (supportSetNonempty F x p hx)
  intro z hz
  rcases hz with ⟨v,hv,hFv,rfl⟩
  exact hmax ⟨hv,hFv⟩

end
end HomogeneousRanders
