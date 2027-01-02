import HomogeneousRanders.ActualCollapsedBoundaryLocalHomeomorph
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-! Uniform first-order estimates for the true radial exponential
near the zero section. The metric may be nonreversible: the sign
of time is separate from its positive homogeneous F-gauge. The
error estimates are two integrations (via the mean value theorem)
of the actual acceleration and the actual acceleration difference.
This avoids incorrectly assuming smoothness of a Finsler spray at
the zero section. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set Function
open scoped ContDiff

section RadialEstimates
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Uniform bound on a differentiable curve increment. -/
theorem radialCurveIncrementBound (u d : ℝ→G) (a b C : ℝ) (hab : a≤b)
    (h : ∀ t∈Icc a b,HasDerivAt u (d t) t)
    (hC : ∀ t∈Icc a b,‖d t‖≤C) :
    ‖u b-u a‖≤C*(b-a) :=
  norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (h t ht).hasDerivWithinAt)
    (fun t ht => hC t ⟨ht.1,ht.2.le⟩) b ⟨hab,le_rfl⟩

/-- Gronwall gives the actual acceleration difference on a compact
positive time interval for two initial velocities. -/
theorem radialActualAccelerationDifference
    (A : G→G) (K : NNReal) (hK : LipschitzWith K A)
    (u v : ℝ→G) (T : ℝ)
    (hu : ∀ t∈Icc 0 T,HasDerivAt u (A (u t)) t)
    (hv : ∀ t∈Icc 0 T,HasDerivAt v (A (v t)) t)
    (t : ℝ) (ht : t∈Icc 0 T) :
    ‖A (u t)-A (v t)‖≤(K:ℝ)*Real.exp ((K:ℝ)*T)*‖u 0-v 0‖ := by
  have hcont : ContinuousOn (fun s => u s-v s) (Icc 0 T) :=
    fun s hs => ((hu s hs).sub (hv s hs)).continuousAt.continuousWithinAt
  have hder : ∀ s∈Ico 0 T,HasDerivWithinAt (fun r => u r-v r)
      (A (u s)-A (v s)) (Ici s) s :=
    fun s hs => ((hu s ⟨hs.1,hs.2.le⟩).sub (hv s ⟨hs.1,hs.2.le⟩)).hasDerivWithinAt
  have hbound : ∀ s∈Ico 0 T,‖A (u s)-A (v s)‖≤(K:ℝ)*‖u s-v s‖+0 := by
    intro s hs
    simpa [dist_eq_norm] using hK.dist_le_mul (u s) (v s)
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le hcont hder le_rfl hbound t ht
  rw [gronwallBound_ε0,sub_zero] at hg
  have he : Real.exp ((K:ℝ)*t)≤Real.exp ((K:ℝ)*T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 K.2)
  calc
    ‖A (u t)-A (v t)‖≤(K:ℝ)*‖u t-v t‖ := by
      simpa [dist_eq_norm] using hK.dist_le_mul (u t) (v t)
    _≤(K:ℝ)*(‖u 0-v 0‖*Real.exp ((K:ℝ)*t)) := mul_le_mul_of_nonneg_left hg K.2
    _≤(K:ℝ)*(‖u 0-v 0‖*Real.exp ((K:ℝ)*T)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (norm_nonneg _)) K.2
    _=(K:ℝ)*Real.exp ((K:ℝ)*T)*‖u 0-v 0‖ := by ring

/-- Scaled normalized difference: r*u=v, s*w=y. The small
denominator s is canceled before estimating the angular difference. -/
theorem radialScaledDirectionDifference
    (N : E→ℝ) (a M : ℝ) (ha : 0<a)
    (hlo : ∀ v,a*‖v‖≤N v)
    (hLip : ∀ v w,|N v-N w|≤M*‖v-w‖)
    (v w : E) (hr : 0<N v) (hs : 0<N w) :
    N w*‖(N v)⁻¹ • v-(N w)⁻¹ • w‖≤(1+M/a)*‖v-w‖ := by
  let u := (N v)⁻¹ • v
  let y := (N w)⁻¹ • w
  have hu : N v • u=v := by
    dsimp [u];rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  have hy : N w • y=w := by
    dsimp [y];rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
  have hub : ‖u‖≤a⁻¹ := by
    dsimp [u];rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    have h := hlo v
    rw [←one_div a]
    apply (le_div_iff₀ ha).mpr
    have hh : (N v)⁻¹*(a*‖v‖)≤1 := by
      calc
        (N v)⁻¹*(a*‖v‖)≤(N v)⁻¹*N v :=
          mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hr.le)
        _=1:=inv_mul_cancel₀ hr.ne'
    simpa [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using hh
  have hId : N w • (u-y)=(v-w)+(N w-N v) • u := by
    rw [smul_sub,sub_smul,hu,hy]
    abel
  change N w*‖u-y‖≤_
  rw [←abs_of_pos hs,←Real.norm_eq_abs,←norm_smul,hId]
  calc
    ‖(v-w)+(N w-N v) • u‖≤‖v-w‖+‖(N w-N v) • u‖:=norm_add_le _ _
    _≤‖v-w‖+|N w-N v| *a⁻¹ := by
      rw [norm_smul,Real.norm_eq_abs]
      exact add_le_add_left (mul_le_mul_of_nonneg_left hub (abs_nonneg _)) _
    _≤‖v-w‖+(M*‖v-w‖)*a⁻¹ := by
      rw [abs_sub_comm]
      exact add_le_add_left (mul_le_mul_of_nonneg_right (hLip v w) (inv_nonneg.mpr ha.le)) _
    _=(1+M/a)*‖v-w‖:=by ring

/-- The true signed trajectory error subtracts its exact initial
position and its exact initial linear velocity. -/
def radialTrajectoryError (P : E→L[ℝ] G) (p : G) (σ : ℝ)
    (position : E→ℝ→G) (u : E) (t : ℝ) : G :=
  position u t-p-t • (σ • P u)

theorem radialTrajectoryErrorDerivative
    (P : E→L[ℝ] G) (p : G) (σ : ℝ)
    (position velocity : E→ℝ→G) (u : E) (t : ℝ)
    (hPos : HasDerivAt (position u) (σ • velocity u t) t) :
    HasDerivAt (radialTrajectoryError P p σ position u)
      (σ • (velocity u t-P u)) t := by
  have hlinear : HasDerivAt (fun t : ℝ => t • (σ • P u)) (σ • P u) t := by
    simpa using (hasDerivAt_id t).smul_const (σ • P u)
  simpa [radialTrajectoryError,smul_sub] using (hPos.sub_const p).sub hlinear

/-- Two mean-value estimates bound the difference of errors at
the same time, using the actual acceleration difference. -/
theorem radialTrajectoryErrorAngularBound
    (P : E→L[ℝ] G) (p : G) (σ : ℝ) (hσ : |σ|=1)
    (position velocity acceleration : E→ℝ→G)
    (u w : E) (s K : ℝ) (hs : 0≤s) (hK : 0≤K)
    (h0 : position u 0=p) (h0' : position w 0=p)
    (hv0 : velocity u 0=P u) (hv0' : velocity w 0=P w)
    (hu : ∀ t∈Icc 0 s,HasDerivAt (position u) (σ • velocity u t) t)
    (hw : ∀ t∈Icc 0 s,HasDerivAt (position w) (σ • velocity w t) t)
    (hvu : ∀ t∈Icc 0 s,HasDerivAt (velocity u) (acceleration u t) t)
    (hvw : ∀ t∈Icc 0 s,HasDerivAt (velocity w) (acceleration w t) t)
    (ha : ∀ t∈Icc 0 s,‖acceleration u t-acceleration w t‖≤K*‖u-w‖) :
    ‖radialTrajectoryError P p σ position u s-radialTrajectoryError P p σ position w s‖
      ≤K*s^2*‖u-w‖ := by
  let g := fun t => velocity u t-velocity w t
  have hg (t : ℝ) (ht : t∈Icc 0 s) :
      ‖(velocity u t-P u)-(velocity w t-P w)‖≤K*‖u-w‖*s := by
    have h := radialCurveIncrementBound g (fun t => acceleration u t-acceleration w t)
      0 t (K*‖u-w‖) ht.1
      (fun r hr => (hvu r ⟨hr.1,hr.2.trans ht.2⟩).sub (hvw r ⟨hr.1,hr.2.trans ht.2⟩))
      (fun r hr => ha r ⟨hr.1,hr.2.trans ht.2⟩)
    have he : (velocity u t-P u)-(velocity w t-P w)=g t-g 0 := by
      dsimp [g];rw [hv0,hv0'];abel
    rw [he]
    rw [sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hK (norm_nonneg _)))
  let e := fun t => radialTrajectoryError P p σ position u t-radialTrajectoryError P p σ position w t
  have he0 : e 0=0 := by simp [e,radialTrajectoryError,h0,h0']
  have h := radialCurveIncrementBound e
    (fun t => σ • ((velocity u t-P u)-(velocity w t-P w))) 0 s (K*‖u-w‖*s) hs
    (fun t ht => by
      simpa [smul_sub] using
        (radialTrajectoryErrorDerivative P p σ position velocity u t (hu t ht)).sub
          (radialTrajectoryErrorDerivative P p σ position velocity w t (hw t ht)))
    (fun t ht => by rw [norm_smul,Real.norm_eq_abs,hσ,one_mul]; exact hg t ht)
  rw [he0,sub_zero,sub_zero] at h
  simpa [e,mul_assoc,mul_left_comm,mul_comm,pow_two] using h

/-- The same-direction time increment is controlled by the
acceleration bound and the remaining radial time. -/
theorem radialTrajectoryErrorTimeBound
    (P : E→L[ℝ] G) (p : G) (σ : ℝ) (hσ : |σ|=1)
    (position velocity acceleration : E→ℝ→G)
    (u : E) (r s B : ℝ) (hs : 0≤s) (hsr : s≤r) (hB : 0≤B)
    (hv0 : velocity u 0=P u)
    (hu : ∀ t∈Icc 0 r,HasDerivAt (position u) (σ • velocity u t) t)
    (hvu : ∀ t∈Icc 0 r,HasDerivAt (velocity u) (acceleration u t) t)
    (ha : ∀ t∈Icc 0 r,‖acceleration u t‖≤B) :
    ‖radialTrajectoryError P p σ position u r-radialTrajectoryError P p σ position u s‖
      ≤B*r*(r-s) := by
  have hv (t : ℝ) (ht : t∈Icc 0 r) : ‖velocity u t-P u‖≤B*r := by
    have h := radialCurveIncrementBound (velocity u) (acceleration u) 0 t B ht.1
      (fun x hx => hvu x ⟨hx.1,hx.2.trans ht.2⟩) (fun x hx => ha x ⟨hx.1,hx.2.trans ht.2⟩)
    rw [hv0,sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left ht.2 hB)
  exact radialCurveIncrementBound (radialTrajectoryError P p σ position u)
    (fun t => σ • (velocity u t-P u)) s r (B*r) hsr
    (fun t ht => radialTrajectoryErrorDerivative P p σ position velocity u t
      (hu t ⟨hs.trans ht.1,ht.2⟩))
    (fun t ht => by rw [norm_smul,Real.norm_eq_abs,hσ,one_mul]; exact hv t ⟨hs.trans ht.1,ht.2⟩)

/-- Actual radial error is strictly smaller than the linear part
uniformly on successively smaller gauge balls. All inputs are
bounds on actual velocity and acceleration, not an inverse
existence hypothesis. -/
theorem radialTrajectoryStrictEstimatePositive
    (N : E→ℝ) (a M : ℝ) (ha : 0<a) (hM : 0≤M)
    (hlo : ∀ v,a*‖v‖≤N v) (hLip : ∀ v w,|N v-N w|≤M*‖v-w‖)
    (hHom : ∀ v r,0<r → N (r • v)=r*N v)
    (P : E→L[ℝ] G) (p : G) (σ : ℝ) (hσ : |σ|=1)
    (position velocity acceleration : E→ℝ→G)
    (v w : E) (R B K : ℝ) (hR : 0≤R) (hB : 0≤B) (hK : 0≤K)
    (hr : 0<N v) (hs : 0<N w) (hsr : N w≤N v) (hrR : N v≤R)
    (h0 : ∀ u,position u 0=p) (hv0 : ∀ u,velocity u 0=P u)
    (hp : ∀ u,N u=1 → ∀ t∈Icc 0 R,HasDerivAt (position u) (σ • velocity u t) t)
    (hv : ∀ u,N u=1 → ∀ t∈Icc 0 R,HasDerivAt (velocity u) (acceleration u t) t)
    (hacc : ∀ u,N u=1 → ∀ t∈Icc 0 R,‖acceleration u t‖≤B)
    (haccd : ∀ u w,N u=1 → N w=1 → ∀ t∈Icc 0 R,‖acceleration u t-acceleration w t‖≤K*‖u-w‖) :
    ‖radialTrajectoryError P p σ position ((N v)⁻¹ • v) (N v)-
      radialTrajectoryError P p σ position ((N w)⁻¹ • w) (N w)‖
      ≤R*(B*M+K*(1+M/a))*‖v-w‖ := by
  let u := (N v)⁻¹ • v
  let y := (N w)⁻¹ • w
  let r := N v
  let s := N w
  let e := radialTrajectoryError P p σ position
  have hu1 : N u=1 := by dsimp [u];rw [hHom v _ (inv_pos.mpr hr),inv_mul_cancel₀ hr.ne']
  have hy1 : N y=1 := by dsimp [y];rw [hHom w _ (inv_pos.mpr hs),inv_mul_cancel₀ hs.ne']
  have ht := radialTrajectoryErrorTimeBound P p σ hσ position velocity acceleration u
    r s B hs.le hsr hB (hv0 u)
    (fun t ht => hp u hu1 t ⟨ht.1,ht.2.trans hrR⟩)
    (fun t ht => hv u hu1 t ⟨ht.1,ht.2.trans hrR⟩)
    (fun t ht => hacc u hu1 t ⟨ht.1,ht.2.trans hrR⟩)
  have hsrR : s≤R := hsr.trans hrR
  have hg := radialTrajectoryErrorAngularBound P p σ hσ position velocity acceleration
    u y s K hs.le hK (h0 u) (h0 y) (hv0 u) (hv0 y)
    (fun t ht => hp u hu1 t ⟨ht.1,ht.2.trans hsrR⟩)
    (fun t ht => hp y hy1 t ⟨ht.1,ht.2.trans hsrR⟩)
    (fun t ht => hv u hu1 t ⟨ht.1,ht.2.trans hsrR⟩)
    (fun t ht => hv y hy1 t ⟨ht.1,ht.2.trans hsrR⟩)
    (fun t ht => haccd u y hu1 hy1 t ⟨ht.1,ht.2.trans hsrR⟩)
  have hd := radialScaledDirectionDifference N a M ha hlo hLip v w hr hs
  have hrad : r-s≤M*‖v-w‖ := by
    exact (le_abs_self (r-s)).trans (hLip v w)
  have htime : B*r*(r-s)≤R*(B*M)*‖v-w‖ := by
    calc
      B*r*(r-s)≤B*R*(r-s):=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrR hB) (sub_nonneg.mpr hsr)
      _≤B*R*(M*‖v-w‖):=mul_le_mul_of_nonneg_left hrad (mul_nonneg hB hR)
      _=R*(B*M)*‖v-w‖:=by ring
  have hang : K*s^2*‖u-y‖≤R*(K*(1+M/a))*‖v-w‖ := by
    calc
      K*s^2*‖u-y‖=K*s*(s*‖u-y‖):=by ring
      _≤K*s*((1+M/a)*‖v-w‖):=mul_le_mul_of_nonneg_left hd (mul_nonneg hK hs.le)
      _≤K*R*((1+M/a)*‖v-w‖):=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsrR hK)
        (mul_nonneg (by positivity) (norm_nonneg _))
      _=R*(K*(1+M/a))*‖v-w‖:=by ring
  change ‖e u r-e y s‖≤_
  calc
    ‖e u r-e y s‖=‖(e u r-e u s)+(e u s-e y s)‖:=by congr 1;abel
    _≤‖e u r-e u s‖+‖e u s-e y s‖:=norm_add_le _ _
    _≤R*(B*M)*‖v-w‖+R*(K*(1+M/a))*‖v-w‖:=
      add_le_add (ht.trans htime) (hg.trans hang)
    _=R*(B*M+K*(1+M/a))*‖v-w‖:=by ring


/-- The positive-radius estimate extends to zero without differentiating
the slit dynamics there. The zero vector uses its initial position
alone, and the error is exactly zero. -/
theorem radialTrajectoryStrictEstimate
    (N : E→ℝ) (a M : ℝ) (ha : 0<a) (hM : 0≤M) (hzero : N 0=0)
    (hlo : ∀ v,a*‖v‖≤N v) (hLip : ∀ v w,|N v-N w|≤M*‖v-w‖)
    (hHom : ∀ v r,0<r → N (r • v)=r*N v)
    (P : E→L[ℝ] G) (p : G) (σ : ℝ) (hσ : |σ|=1)
    (position velocity acceleration : E→ℝ→G)
    (v w : E) (R B K : ℝ) (hR : 0≤R) (hB : 0≤B) (hK : 0≤K)
    (hrR : N v≤R) (hsR : N w≤R)
    (h0 : ∀ u,position u 0=p) (hv0 : ∀ u,velocity u 0=P u)
    (hp : ∀ u,N u=1 → ∀ t∈Icc 0 R,HasDerivAt (position u) (σ • velocity u t) t)
    (hv : ∀ u,N u=1 → ∀ t∈Icc 0 R,HasDerivAt (velocity u) (acceleration u t) t)
    (hacc : ∀ u,N u=1 → ∀ t∈Icc 0 R,‖acceleration u t‖≤B)
    (haccd : ∀ u w,N u=1 → N w=1 → ∀ t∈Icc 0 R,‖acceleration u t-acceleration w t‖≤K*‖u-w‖) :
    ‖radialTrajectoryError P p σ position ((N v)⁻¹ • v) (N v)-
      radialTrajectoryError P p σ position ((N w)⁻¹ • w) (N w)‖
      ≤R*(B*M+K*(1+M/a))*‖v-w‖ := by
  let e := fun u : E => radialTrajectoryError P p σ position ((N u)⁻¹ • u) (N u)
  have he0 : e 0=0 := by simp [e,radialTrajectoryError,hzero,h0]
  have hsingle (u : E) (hu : u≠0) (huR : N u≤R) : ‖e u‖≤R*(B*M+K*(1+M/a))*‖u‖ := by
    have hr : 0<N u := (mul_pos ha (norm_pos_iff.mpr hu)).trans_le (hlo u)
    let y := (N u)⁻¹ • u
    have hy1 : N y=1 := by dsimp [y];rw [hHom u _ (inv_pos.mpr hr),inv_mul_cancel₀ hr.ne']
    have hh := radialTrajectoryErrorTimeBound P p σ hσ position velocity acceleration y
      (N u) 0 B le_rfl hr.le hB (hv0 y)
      (fun t ht => hp y hy1 t ⟨ht.1,ht.2.trans huR⟩)
      (fun t ht => hv y hy1 t ⟨ht.1,ht.2.trans huR⟩)
      (fun t ht => hacc y hy1 t ⟨ht.1,ht.2.trans huR⟩)
    have hzero' : radialTrajectoryError P p σ position y 0=0 := by simp [radialTrajectoryError,h0]
    rw [hzero',sub_zero,sub_zero] at hh
    have huM : N u≤M*‖u‖ := by
      have h := hLip u 0
      rw [hzero,sub_zero,abs_of_pos hr,sub_zero] at h
      exact h
    change ‖radialTrajectoryError P p σ position y (N u)‖≤_
    calc
      _≤B*N u*N u:=hh
      _≤B*R*N u:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huR hB) hr.le
      _≤B*R*(M*‖u‖):=mul_le_mul_of_nonneg_left huM (mul_nonneg hB hR)
      _≤R*(B*M+K*(1+M/a))*‖u‖:=by
        have hpos : 0≤R*K*(1+M/a)*‖u‖ := by positivity
        nlinarith
  by_cases h1 : v=0
  · by_cases h2 : w=0
    · simp [h1,h2]
    · change ‖e v-e w‖≤_
      rw [h1,he0,zero_sub,norm_neg,zero_sub,norm_neg]
      exact hsingle w h2 hsR
  · by_cases h2 : w=0
    · change ‖e v-e w‖≤_
      rw [h2,he0,sub_zero,sub_zero]
      exact hsingle v h1 hrR
    · have hr : 0<N v := (mul_pos ha (norm_pos_iff.mpr h1)).trans_le (hlo v)
      have hs : 0<N w := (mul_pos ha (norm_pos_iff.mpr h2)).trans_le (hlo w)
      rcases le_total (N w) (N v) with h|h
      · exact radialTrajectoryStrictEstimatePositive N a M ha hM hlo hLip hHom
          P p σ hσ position velocity acceleration v w R B K hR hB hK hr hs h hrR
          h0 hv0 hp hv hacc haccd
      · rw [norm_sub_rev, norm_sub_rev v w]
        exact radialTrajectoryStrictEstimatePositive N a M ha hM hlo hLip hHom
          P p σ hσ position velocity acceleration w v R B K hR hB hK hs hr h hsR
          h0 hv0 hp hv hacc haccd

/-- Once a fixed tangent projection (left inverse of the inclusion)
has been applied, the signed actual endpoint has the identity as
its strict linear approximation. A small Lipschitz error is enough
for the inverse function theorem; no second derivative at zero is
required. -/
theorem radialTrajectoryApproximatesIdentity
    (N : E→ℝ) (a M : ℝ) (ha : 0<a) (hM : 0≤M) (hzero : N 0=0)
    (hlo : ∀ v,a*‖v‖≤N v) (hLip : ∀ v w,|N v-N w|≤M*‖v-w‖)
    (hHom : ∀ v r,0<r → N (r • v)=r*N v)
    (P : E→L[ℝ] G) (Q : G→L[ℝ] E) (hPQ : ∀ v,Q (P v)=v)
    (p : G) (σ : ℝ) (hσ : |σ|=1)
    (position velocity acceleration : E→ℝ→G)
    (R B K : ℝ) (hR : 0≤R) (hB : 0≤B) (hK : 0≤K)
    (c : NNReal) (hc : ‖Q‖*R*(B*M+K*(1+M/a))≤(c:ℝ))
    (h0 : ∀ u,position u 0=p) (hv0 : ∀ u,velocity u 0=P u)
    (hp : ∀ u,N u=1 → ∀ t∈Icc 0 R,HasDerivAt (position u) (σ • velocity u t) t)
    (hv : ∀ u,N u=1 → ∀ t∈Icc 0 R,HasDerivAt (velocity u) (acceleration u t) t)
    (hacc : ∀ u,N u=1 → ∀ t∈Icc 0 R,‖acceleration u t‖≤B)
    (haccd : ∀ u w,N u=1 → N w=1 → ∀ t∈Icc 0 R,‖acceleration u t-acceleration w t‖≤K*‖u-w‖) :
    ApproximatesLinearOn
      (fun v => σ • Q (position ((N v)⁻¹ • v) (N v)-p))
      (ContinuousLinearMap.id ℝ E) {v | N v<R} c := by
  let e := fun u : E => radialTrajectoryError P p σ position ((N u)⁻¹ • u) (N u)
  have hσ2 : σ*σ=1 := by
    rcases le_total 0 σ with h|h
    · rw [abs_of_nonneg h] at hσ; rw [hσ];norm_num
    · rw [abs_of_nonpos h] at hσ; nlinarith
  have hr (v : E) : N v • ((N v)⁻¹ • v)=v := by
    by_cases h : v=0
    · simp [h,hzero]
    · have hp : 0<N v := (mul_pos ha (norm_pos_iff.mpr h)).trans_le (hlo v)
      rw [smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
  have heq (v : E) :
      σ • Q (position ((N v)⁻¹ • v) (N v)-p)=v+σ • Q (e v) := by
    have he : position ((N v)⁻¹ • v) (N v)-p=e v+σ • P v := by
      dsimp [e,radialTrajectoryError]
      have hh : N v • (σ • P ((N v)⁻¹ • v))=σ • P v := by
        rw [smul_comm (N v) σ,←map_smul,hr]
      rw [hh];abel
    rw [he,map_add,map_smul,smul_add,smul_smul,hσ2,one_smul,hPQ,add_comm]
  intro v hvR w hwR
  have h := radialTrajectoryStrictEstimate N a M ha hM hzero hlo hLip hHom
    P p σ hσ position velocity acceleration v w R B K hR hB hK hvR.le hwR.le
    h0 hv0 hp hv hacc haccd
  change ‖e v-e w‖≤_ at h
  dsimp only
  rw [heq,heq]
  have hId : (v+σ • Q (e v))-(w+σ • Q (e w))-(ContinuousLinearMap.id ℝ E) (v-w)=
      σ • Q (e v-e w) := by simp only [ContinuousLinearMap.id_apply,map_sub,smul_sub];abel
  rw [hId,norm_smul,Real.norm_eq_abs,hσ,one_mul]
  calc
    ‖Q (e v-e w)‖≤‖Q‖*‖e v-e w‖:=Q.le_opNorm _
    _≤‖Q‖*(R*(B*M+K*(1+M/a))*‖v-w‖):=mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _=(‖Q‖*R*(B*M+K*(1+M/a)))*‖v-w‖:=by ring
    _≤(c:ℝ)*‖v-w‖:=mul_le_mul_of_nonneg_right hc (norm_nonneg _)

theorem radialApproximationOpenEmbedding [CompleteSpace E] (q : E→E)
    (U : Set E) (hU : IsOpen U) (c : NNReal)
    (h : ApproximatesLinearOn q (ContinuousLinearMap.id ℝ E) U c)
    (hc : Subsingleton E ∨ c<‖((ContinuousLinearEquiv.refl ℝ E).symm : E→L[ℝ]E)‖₊⁻¹) :
    IsOpenEmbedding (U.restrict q) := by
  let e := h.toOpenPartialHomeomorph q U (f':=ContinuousLinearEquiv.refl ℝ E) hc hU
  have he := e.isOpenEmbedding_restrict
  simpa [e] using he

end RadialEstimates

end
end HomogeneousRanders
