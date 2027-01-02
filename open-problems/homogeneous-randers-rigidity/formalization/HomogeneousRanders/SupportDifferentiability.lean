import HomogeneousRanders.FibreChainRule

/-!
# Differentiability of the actual support via compact unique maximizers

The residual in the support increment is explicitly bounded by the
increment norm times the coordinate distance of the maximizing vectors.
No assumed inverse Legendre map or auxiliary smooth support is used.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators Topology
open Filter

def coordSize {ι : Type*} [Fintype ι] (u : Vec ι) : ℝ := ∑ i, |u i|

theorem coordSizeContinuous {ι : Type*} [Fintype ι] :
    Continuous (coordSize : Vec ι → ℝ) := by unfold coordSize; fun_prop

theorem coordSizeNonnegative {ι : Type*} [Fintype ι] (u : Vec ι) :
    0≤coordSize u := Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem dotSubLeft {ι : Type*} [Fintype ι] (a b z : Vec ι) :
    dot (a-b) z=dot a z-dot b z := by
  simp [dot,sub_mul,Finset.sum_sub_distrib]

theorem dotSubRight {ι : Type*} [Fintype ι] (p a b : Vec ι) :
    dot p (a-b)=dot p a-dot p b := by
  simp [dot,mul_sub,Finset.sum_sub_distrib]

theorem dotIncrementBound {ι : Type*} [Fintype ι] (a b : Vec ι) :
    |dot a b|≤‖a‖*coordSize b := by
  unfold dot coordSize
  calc
    |∑ i, a i*b i| ≤ ∑ i, |a i*b i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ‖a‖*|b i| := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right
        (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm a i)
        (abs_nonneg _)
    _ = _ := by rw [Finset.mul_sum]

def dotCLM {ι : Type*} [Fintype ι] (y : Vec ι) : Vec ι →L[ℝ] ℝ :=
  ∑ i, y i • ContinuousLinearMap.proj i

theorem dotCLM_apply {ι : Type*} [Fintype ι] (y u : Vec ι) :
    dotCLM y u=dot u y := by
  simp [dotCLM,dot,mul_comm]

/-- Selection of maximizers on a fixed compact set converges at every
point where the linear functional has a unique maximum. -/
theorem compactMaximizerTendsto {ι : Type*} [Fintype ι]
    (K : Set (Vec ι)) (hK : IsCompact K) (m : Vec ι → Vec ι)
    (p y : Vec ι) (hy : y∈K)
    (hm : ∀ q, m q∈K)
    (hmax : ∀ q z, z∈K → dot q z≤dot q (m q))
    (hpmax : dot p (m p)=dot p y)
    (huniq : ∀ z, z∈K → dot p z=dot p y → z=y) :
    Tendsto m (nhds p) (nhds y) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let A : Set (Vec ι) := K ∩ {z | ε≤dist z y}
  have hA : IsCompact A := hK.inter_right
    (isClosed_le continuous_const (continuous_id.dist continuous_const))
  by_cases hne : A.Nonempty
  · obtain ⟨z,hz,hzm⟩ := hA.exists_isMaxOn hne (fixedDotContinuous p).continuousOn
    have hlt : dot p z<dot p y := by
      have hle : dot p z≤dot p y := by rw [←hpmax]; exact hmax p z hz.1
      refine lt_of_le_of_ne hle ?_
      intro he
      have hzy := huniq z hz.1 he
      have hzε : ε≤dist z y := hz.2
      rw [hzy,dist_self] at hzε
      linarith
    have hCcont : Continuous (fun z : Vec ι => coordSize (z-y)) :=
      coordSizeContinuous.comp (continuous_id.sub continuous_const)
    obtain ⟨w,hw,hwm⟩ := hK.exists_isMaxOn ⟨y,hy⟩ hCcont.continuousOn
    let C := coordSize (w-y)+1
    have hC : 0<C := by unfold C; linarith [coordSizeNonnegative (w-y)]
    let δ := (dot p y-dot p z)/C
    have hδ : 0<δ := div_pos (sub_pos.mpr hlt) hC
    filter_upwards [Metric.ball_mem_nhds p hδ] with q hq
    by_contra! hbad
    have hqA : m q∈A := ⟨hm q,hbad⟩
    have hzq : dot p (m q)≤dot p z := hzm hqA
    have hgap : dot p y-dot p (m q)≤dot (q-p) (m q-y) := by
      rw [dotSubLeft,dotSubRight,dotSubRight]
      linarith [hmax q y hy]
    have hbound := dotIncrementBound (q-p) (m q-y)
    have hcoef : coordSize (m q-y)≤C := by
      have hmq : coordSize (m q-y) ≤ coordSize (w-y) := hwm (hm q)
      unfold C
      linarith
    have hsmall : ‖q-p‖<δ := by simpa [Metric.mem_ball,dist_eq_norm] using hq
    have hstrict : ‖q-p‖*C<dot p y-dot p z :=
      (lt_div_iff₀ hC).mp hsmall
    have hmult := mul_le_mul_of_nonneg_left hcoef (norm_nonneg (q-p))
    have hraw : dot (q-p) (m q-y)≤|dot (q-p) (m q-y)| := le_abs_self _
    linarith
  · filter_upwards with q
    by_contra! hbad
    exact hne ⟨m q,hm q,hbad⟩

/-- The old maximum uniqueness theorem and the normalization argument
also establish uniqueness among all points of the actual unit ball. -/
theorem actualMaximizerUnique (n : ℕ) (hn : 1<n)
    (F : SphereMetric (Fin (n+1))) (x p y z : Vec (Fin (n+1)))
    (hx : OnSphere x) (hp : Tangent x p) (hpn : p≠0)
    (hy : y∈fUnitBall F x) (hz : z∈fUnitBall F x)
    (hym : dot p y=support F.F x p) (hzm : dot p z=support F.F x p) :
    y=z := by
  have hb := supportSetsBounded F x p hx hp hpn p
  have hpos := supportPositiveAtTangent F x p hx hp hpn hb
  have hy1 := supportMaximizerUnit F x p y hx hy.1 hy.2 hpos hym hb
  have hz1 := supportMaximizerUnit F x p z hx hz.1 hz.2 hpos hzm hb
  exact supportMaxUniqueFromStrictConvex actualStrictConvexEnergy
    n hn F x p y z hx hp hpn hy.1 hz.1 hy1 hz1 hym hzm

theorem supportResidualBound {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x p q y z : Vec ι)
    (hy : y∈fUnitBall F x) (hz : z∈fUnitBall F x)
    (hp : dot p y=support F.F x p)
    (hq : dot q z=support F.F x q)
    (hb : ∀ u, BddAbove (supportSet F x u)) :
    |support F.F x q-support F.F x p-dot (q-p) y|
      ≤ ‖q-p‖*coordSize (z-y) := by
  have hminimum := pairingLeSupport F x q y (hb q) hy.1 hy.2
  have hmaximum := pairingLeSupport F x p z (hb p) hz.1 hz.2
  have hn : 0≤support F.F x q-support F.F x p-dot (q-p) y := by
    rw [dotSubLeft, hp]; linarith
  rw [abs_of_nonneg hn]
  calc
    _≤dot (q-p) (z-y) := by rw [dotSubLeft,dotSubLeft,dotSubRight,dotSubRight]; linarith
    _≤|dot (q-p) (z-y)| := le_abs_self _
    _≤_ := dotIncrementBound _ _

/-- Actual support differentiability, by the compact unique maximizer
and the residual estimate with a vanishing coefficient. -/
theorem actualSupportDifferentiability : SupportDifferentiableGoal := by
  intro n hn F x p hx hp hpn
  let K := fUnitBall F x
  have hK := fUnitBallCompact F x p hx hp hpn
  have hb := supportSetsBounded F x p hx hp hpn
  have he : ∀ q, ∃ z, z∈K ∧ dot q z=support F.F x q := fun q =>
    supportMaxAttainedFromCompact F x q hx hK (hb q)
  choose m hm hme using he
  let y := m p
  have ht := compactMaximizerTendsto K hK m p y (hm p) hm
    (fun q z hz => by rw [hme q]; exact pairingLeSupport F x q z (hb q) hz.1 hz.2)
    rfl (fun z hz hze => actualMaximizerUnique n hn F x p z y hx hp hpn hz (hm p)
      (hze.trans (hme p)) (hme p))
  have hcont : Continuous (fun z : Vec (Fin (n+1)) => coordSize (z-y)) :=
    coordSizeContinuous.comp (continuous_id.sub continuous_const)
  have hvanish : Tendsto (fun q => coordSize (m q-y)) (nhds p) (nhds 0) := by
    have h := hcont.continuousAt.tendsto.comp ht
    simpa [coordSize] using h
  have hd : HasFDerivAt (support F.F x) (dotCLM y) p := by
    rw [HasFDerivAt,hasFDerivAtFilter_iff_isLittleO,Asymptotics.isLittleO_iff]
    intro c hc
    have hsmall : ∀ᶠ q in nhds p, coordSize (m q-y)<c :=
      hvanish.eventually (gt_mem_nhds hc)
    filter_upwards [hsmall] with q hq
    have hr := supportResidualBound F x p q y (m q) (hm p) (hm q) (hme p) (hme q) hb
    rw [Real.norm_eq_abs,dotCLM_apply]
    exact hr.trans (by
      rw [mul_comm c]
      exact mul_le_mul_of_nonneg_left hq.le (norm_nonneg (q-p)))
  exact hd.differentiableAt

theorem actualDualVelocity : DualVelocityGoal :=
  dualVelocityGoalFromDifferentiability actualSupportDifferentiability

end
end HomogeneousRanders
