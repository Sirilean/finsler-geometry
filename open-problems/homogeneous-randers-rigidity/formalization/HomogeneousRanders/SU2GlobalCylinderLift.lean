import HomogeneousRanders.SU2GlobalAreaExceptional
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A continuous real longitude is obtained directly by integrating
the actual angular speed. This avoids choosing a globally discontinuous
arctangent or assuming a global cylinder flow. The angle projection is
proved by the two elementary rotation invariants. -/
namespace HomogeneousRanders
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Interval
noncomputable section

def hamiltonAngularSpeed (n v : Vec (Fin 3)) : ℝ :=
  (n 0*v 1-n 1*v 0)/(n 0^2+n 1^2)

theorem hamiltonNormalizedPlaneDerivative
    (x y : ℝ → ℝ) (t a b : ℝ) (hx : HasDerivAt x a t) (hy : HasDerivAt y b t)
    (h : 0<x t^2+y t^2) :
    let r := fun s => Real.sqrt (x s^2+y s^2)
    let ω := (x t*b-y t*a)/(x t^2+y t^2)
    HasDerivAt (fun s => x s/r s) (-ω*(y t/r t)) t ∧
      HasDerivAt (fun s => y s/r s) (ω*(x t/r t)) t := by
  let r := fun s => Real.sqrt (x s^2+y s^2)
  let ω := (x t*b-y t*a)/(x t^2+y t^2)
  have hr : 0<r t := Real.sqrt_pos.mpr h
  have hr2 : (r t)^2=x t^2+y t^2 := Real.sq_sqrt h.le
  have hrd := ((hx.pow 2).add (hy.pow 2)).sqrt h.ne'
  have hrd' : HasDerivAt r ((x t*a+y t*b)/r t) t := by
    convert hrd using 1
    simp only [Pi.add_apply,Pi.pow_apply]
    unfold r at hr ⊢
    field_simp [hr.ne']
    ring
  have hxd := hx.div hrd' hr.ne'
  have hyd := hy.div hrd' hr.ne'
  change HasDerivAt (fun s => x s/r s) (-ω*(y t/r t)) t ∧
    HasDerivAt (fun s => y s/r s) (ω*(x t/r t)) t
  constructor
  · convert hxd using 1
    dsimp [ω]
    rw [←hr2]
    field_simp [hr.ne']
    nlinarith [congrArg (fun z => a*z) hr2]
  · convert hyd using 1
    dsimp [ω]
    rw [←hr2]
    field_simp [hr.ne']
    nlinarith [congrArg (fun z => b*z) hr2]

theorem hamiltonRotationComparison
    (X Y θ ω : ℝ → ℝ) (a b : ℝ) (ha : a≤0) (hb : 0≤b)
    (hX : ∀ t∈Icc a b, HasDerivAt X (-ω t*Y t) t)
    (hY : ∀ t∈Icc a b, HasDerivAt Y (ω t*X t) t)
    (hθ : ∀ t∈Icc a b, HasDerivAt θ (ω t) t)
    (hX0 : X 0=Real.cos (θ 0)) (hY0 : Y 0=Real.sin (θ 0)) :
    ∀ t∈Icc a b, X t=Real.cos (θ t) ∧ Y t=Real.sin (θ t) := by
  let P := fun t => X t*Real.cos (θ t)+Y t*Real.sin (θ t)
  let Q := fun t => Y t*Real.cos (θ t)-X t*Real.sin (θ t)
  have hP : ∀ t∈Icc a b, HasDerivAt P 0 t := by
    intro t ht
    convert ((hX t ht).mul (hθ t ht).cos).add ((hY t ht).mul (hθ t ht).sin) using 1
    ring
  have hQ : ∀ t∈Icc a b, HasDerivAt Q 0 t := by
    intro t ht
    convert ((hY t ht).mul (hθ t ht).cos).sub ((hX t ht).mul (hθ t ht).sin) using 1
    ring
  have hP0 : P 0=1 := by
    simp only [P,hX0,hY0]
    nlinarith [Real.sin_sq_add_cos_sq (θ 0)]
  have hQ0 : Q 0=0 := by simp [Q,hX0,hY0,mul_comm]
  intro t ht
  have hp : P t=1 := by
    by_cases h : 0≤t
    · have he := zeroDerivativeOnInterval P 0 t h
        (fun s hs => hP s ⟨ha.trans hs.1,hs.2.trans ht.2⟩)
      exact he.symm.trans hP0
    · have he := zeroDerivativeOnInterval P t 0 (le_of_not_ge h)
        (fun s hs => hP s ⟨ht.1.trans hs.1,hs.2.trans hb⟩)
      exact he.trans hP0
  have hq : Q t=0 := by
    by_cases h : 0≤t
    · have he := zeroDerivativeOnInterval Q 0 t h
        (fun s hs => hQ s ⟨ha.trans hs.1,hs.2.trans ht.2⟩)
      exact he.symm.trans hQ0
    · have he := zeroDerivativeOnInterval Q t 0 (le_of_not_ge h)
        (fun s hs => hQ s ⟨ht.1.trans hs.1,hs.2.trans hb⟩)
      exact he.trans hQ0
  have htr := Real.sin_sq_add_cos_sq (θ t)
  have heX : X t=P t*Real.cos (θ t)-Q t*Real.sin (θ t) := by
    dsimp [P,Q]
    nlinarith [congrArg (fun z => X t*z) htr]
  have heY : Y t=P t*Real.sin (θ t)+Q t*Real.cos (θ t) := by
    dsimp [P,Q]
    nlinarith [congrArg (fun z => Y t*z) htr]
  exact ⟨by rw [heX,hp,hq,one_mul,zero_mul,sub_zero],
    by rw [heY,hp,hq,one_mul,zero_mul,add_zero]⟩

/-- A genuine curve staying off both poles on a compact time window
admits an unwrapped differentiable longitude, obtained by integration.
The coefficient is continuously clamped outside that window only to
give a total scalar integrand; no change occurs inside the window. -/
theorem hamiltonActualLongitudeLift
    (v w : ℝ → Vec (Fin 3)) (p : HamiltonPlane) (hp : p∈su2HamiltonCylinderStrip)
    (a b : ℝ) (ha : a<0) (hb : 0<b)
    (h0 : v 0=bodyDirection p.1 p.2)
    (hD : ∀ t∈Icc a b, HasDerivAt v (w t) t)
    (hw : ContinuousOn w (Icc a b))
    (hUnit : ∀ t∈Icc a b, dot (v t) (v t)=1)
    (hPole : ∀ t∈Icc a b, (v t 0)^2+(v t 1)^2>0) :
    ∃ θ : ℝ → ℝ, θ 0=p.1 ∧
      (∀ t∈Icc a b, θ t=p.1+∫ s in (0:ℝ)..t, hamiltonAngularSpeed (v s) (w s)) ∧
      (∀ t∈Icc a b, HasDerivAt θ (hamiltonAngularSpeed (v t) (w t)) t) ∧
      (∀ t∈Icc a b, bodyDirection (θ t) (v t 2)=v t) := by
  let x := fun t => v t 0
  let y := fun t => v t 1
  let z := fun t => v t 2
  let r := fun t => Real.sqrt (x t^2+y t^2)
  let X := fun t => x t/r t
  let Y := fun t => y t/r t
  let c := fun t : ℝ => max a (min b t)
  have hcc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  have hcI : ∀ t, c t∈Icc a b :=
    fun t => ⟨le_max_left _ _,max_le (ha.le.trans hb.le) (min_le_left _ _)⟩
  have hcid : ∀ t∈Icc a b, c t=t := fun t ht => by simp [c,min_eq_right ht.2,max_eq_right ht.1]
  let ω := fun t => hamiltonAngularSpeed (v t) (w t)
  have hvC : ContinuousOn v (Icc a b) :=
    fun t ht => (hD t ht).continuousAt.continuousWithinAt
  have hω : ContinuousOn ω (Icc a b) := by
    unfold ω hamiltonAngularSpeed
    apply ContinuousOn.div
    · exact (((continuous_apply (0:Fin 3)).comp_continuousOn hvC).mul
        ((continuous_apply (1:Fin 3)).comp_continuousOn hw)).sub
        (((continuous_apply (1:Fin 3)).comp_continuousOn hvC).mul
        ((continuous_apply (0:Fin 3)).comp_continuousOn hw))
    · exact (((continuous_apply (0:Fin 3)).comp_continuousOn hvC).pow 2).add
        (((continuous_apply (1:Fin 3)).comp_continuousOn hvC).pow 2)
    · exact fun t ht => (hPole t ht).ne'
  let ωE := ω ∘ c
  have hωE : Continuous ωE := by
    rw [←continuousOn_univ]
    exact hω.comp hcc.continuousOn (fun t _ => hcI t)
  let θ := fun t => p.1+∫ s in (0:ℝ)..t, ωE s
  have hθ0 : θ 0=p.1 := by simp [θ]
  have hθ : ∀ t∈Icc a b, HasDerivAt θ (ω t) t := by
    intro t ht
    have he := intervalIntegral.integral_hasDerivAt_right (hωE.intervalIntegrable 0 t)
      hωE.aestronglyMeasurable.stronglyMeasurableAtFilter hωE.continuousAt
    simpa [θ,ωE,hcid t ht] using he.const_add p.1
  have hdXY : ∀ t∈Icc a b,
      HasDerivAt X (-ω t*Y t) t ∧ HasDerivAt Y (ω t*X t) t := by
    intro t ht
    exact hamiltonNormalizedPlaneDerivative x y t (w t 0) (w t 1)
      ((hasDerivAt_pi.mp (hD t ht)) 0) ((hasDerivAt_pi.mp (hD t ht)) 1) (hPole t ht)
  have hr0 : r 0=Real.sqrt (1-p.2^2) := by
    have he : x 0^2+y 0^2=1-p.2^2 := by
      have h := hUnit 0 ⟨ha.le,hb.le⟩
      simp [dot,Fin.sum_univ_succ,h0,bodyDirection] at h
      change (v 0 0)^2+(v 0 1)^2=_
      simp [h0,bodyDirection] 
      nlinarith [Real.sq_sqrt (show 0≤1-p.2^2 by nlinarith [hp.1,hp.2]),
        congrArg (fun t => (Real.sqrt (1-p.2^2))^2*t) (Real.sin_sq_add_cos_sq p.1)]
    rw [show r 0=Real.sqrt (x 0^2+y 0^2) from rfl,he]
  have hrp : 0<Real.sqrt (1-p.2^2) := Real.sqrt_pos.mpr (by nlinarith [hp.1,hp.2])
  have hX0 : X 0=Real.cos (θ 0) := by
    change v 0 0/r 0=_
    rw [h0,hr0,hθ0]
    simp [bodyDirection,hrp.ne']
  have hY0 : Y 0=Real.sin (θ 0) := by
    change v 0 1/r 0=_
    rw [h0,hr0,hθ0]
    simp [bodyDirection,hrp.ne']
  have hXY := hamiltonRotationComparison X Y θ ω a b ha.le hb.le
    (fun t ht => (hdXY t ht).1) (fun t ht => (hdXY t ht).2) hθ hX0 hY0
  have hformula : ∀ t∈Icc a b, θ t=p.1+∫ s in (0:ℝ)..t, hamiltonAngularSpeed (v s) (w s) := by
    intro t ht
    dsimp [θ]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s∈Icc a b := by
      change min 0 t≤s ∧ s≤max 0 t at hs
      exact ⟨(le_min ha.le ht.1).trans hs.1,hs.2.trans (max_le hb.le ht.2)⟩
    simp [ωE,ω,hcid s hs']
  refine ⟨θ,hθ0,hformula,hθ,?_⟩
  intro t ht
  have hr : 0<r t := Real.sqrt_pos.mpr (hPole t ht)
  have hr' : r t=Real.sqrt (1-z t^2) := by
    have h := hUnit t ht
    simp [dot,Fin.sum_univ_succ] at h
    have he : x t^2+y t^2=1-z t^2 := by dsimp [x,y,z]; nlinarith
    simp [r,he]
  obtain ⟨hX,hY⟩ := hXY t ht
  have h1 : v t 0=(r t)*Real.cos (θ t) := by
    have h := (div_eq_iff hr.ne').mp hX
    simpa [x,mul_comm] using h
  have h2 : v t 1=(r t)*Real.sin (θ t) := by
    have h := (div_eq_iff hr.ne').mp hY
    simpa [y,mul_comm] using h
  funext i
  fin_cases i
  · simpa [bodyDirection,z,hr'] using h1.symm
  · simpa [bodyDirection,z,hr'] using h2.symm
  · simp [bodyDirection]


theorem hamiltonAngularSpeedCylinderField (F : SphereMetric (QIndex 1))
    (q : HamiltonPlane) (hq : q∈su2HamiltonCylinderStrip) :
    hamiltonAngularSpeed (bodyDirection q.1 q.2) (su2BodyField F (bodyDirection q.1 q.2))
        =(su2HamiltonCylinderField F q).1 ∧
      su2BodyField F (bodyDirection q.1 q.2) 2=(su2HamiltonCylinderField F q).2 := by
  let θ := q.1
  let z := q.2
  let r := Real.sqrt (1-z^2)
  let a := -2*su2CylinderDHeight F θ z
  let b := 2*su2CylinderDTheta F θ z
  have hr : 0<r := Real.sqrt_pos.mpr (by nlinarith [hq.1,hq.2])
  have he : su2BodyField F (bodyDirection θ z)=a • su2BodyTheta θ z+b • su2BodyHeight θ z :=
    su2CylinderActualHamiltonVector F θ z hq.1 hq.2
  constructor
  · change hamiltonAngularSpeed (bodyDirection θ z) (su2BodyField F (bodyDirection θ z))=a
    rw [he]
    simp [hamiltonAngularSpeed,bodyDirection,su2BodyTheta,su2BodyHeight,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul]
    change (r*Real.cos θ*(a*(r*Real.cos θ)+b*(-z/r*Real.sin θ))-
      r*Real.sin θ*(-(a*(r*Real.sin θ))+b*(-z/r*Real.cos θ)))/
      ((r*Real.cos θ)^2+(r*Real.sin θ)^2)=a
    have hden : (r*Real.cos θ)^2+(r*Real.sin θ)^2=r^2 := by
      nlinarith [congrArg (fun t=>r^2*t) (Real.sin_sq_add_cos_sq θ)]
    rw [hden]
    field_simp [hr.ne']
    nlinarith [congrArg (fun t=>a*r^3*t) (Real.sin_sq_add_cos_sq θ)]
  · change su2BodyField F (bodyDirection θ z) 2=b
    rw [he]
    simp [su2BodyTheta,su2BodyHeight,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

open Classical in
def su2ActualCylinderUnwrapped (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (q : HamiltonPlane) (t : ℝ) : HamiltonPlane :=
  if hq : q∈su2HamiltonCylinderStrip then
    let v := actualSU2BodyOrbit F hF hAtlas (su2HamiltonCylinderPoint q hq)
    (q.1+∫ s in (0:ℝ)..t, hamiltonAngularSpeed (v s) (su2BodyField F (v s)),v t 2)
  else q

theorem su2ActualCylinderUnwrappedZero (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (q : HamiltonPlane) (hq : q∈su2HamiltonCylinderStrip) :
    su2ActualCylinderUnwrapped F hF hAtlas q 0=q := by
  unfold su2ActualCylinderUnwrapped
  rw [dif_pos hq]
  have he := (actualSU2BodyOrbitSpec F hF hAtlas (su2HamiltonCylinderPoint q hq)).1
  simp only [intervalIntegral.integral_same,add_zero,he]
  rfl

/-- The unwrapped actual flow solves exactly the Hamiltonian equation on
every finite compact time interval contained in a pole-free window. -/
theorem su2ActualCylinderUnwrappedSpec (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (q : HamiltonPlane) (hq : q∈su2HamiltonCylinderStrip)
    (a b : ℝ) (ha : a<0) (hb : 0<b)
    (hPole : ∀ t∈Icc a b,
      let v := actualSU2BodyOrbit F hF hAtlas (su2HamiltonCylinderPoint q hq) t
      0<(v 0)^2+(v 1)^2) :
    ∀ t∈Ioo a b,
      let Q := su2ActualCylinderUnwrapped F hF hAtlas q
      Q t∈su2HamiltonCylinderStrip ∧
      HasDerivAt Q (su2HamiltonCylinderField F (Q t)) t ∧
      bodyDirection (Q t).1 (Q t).2=(actualSU2BodyFlow F hF hAtlas t
        (su2HamiltonCylinderPoint q hq)).val := by
  let n := su2HamiltonCylinderPoint q hq
  let v := actualSU2BodyOrbit F hF hAtlas n
  let w := fun t => su2BodyField F (v t)
  let Q := su2ActualCylinderUnwrapped F hF hAtlas q
  have hv := actualSU2BodyOrbitSpec F hF hAtlas n
  have hw : ContinuousOn w (Icc a b) := by
    intro t ht
    exact ((su2BodyFieldSmoothAtUnit F (v t) (hv.2.1 t)).continuousAt.comp
      (hv.2.2.1 t).continuousAt).continuousWithinAt
  obtain ⟨θ,hθ0,hform,hθ,hproj⟩ := hamiltonActualLongitudeLift v w q hq a b ha hb
    hv.1 (fun t _ => hv.2.2.1 t) hw (fun t _ => hv.2.1 t) hPole
  have hQ : ∀ t∈Icc a b, Q t=(θ t,v t 2) := by
    intro t ht
    change su2ActualCylinderUnwrapped F hF hAtlas q t=_
    simp only [su2ActualCylinderUnwrapped,dif_pos hq]
    rw [hform t ht]
  intro t ht
  have ht' : t∈Icc a b := ⟨ht.1.le,ht.2.le⟩
  have hstrip : Q t∈su2HamiltonCylinderStrip := by
    rw [hQ t ht']
    have hu := hv.2.1 t
    simp [dot,Fin.sum_univ_succ] at hu
    have hn := hPole t ht'
    change -1<v t 2 ∧ v t 2<1
    constructor <;> nlinarith
  have hsame : bodyDirection (Q t).1 (Q t).2=v t := by
    rw [hQ t ht']
    exact hproj t ht'
  have hspeed := hamiltonAngularSpeedCylinderField F (Q t) hstrip
  rw [hsame] at hspeed
  have hz : HasDerivAt (fun r => v r 2) (w t 2) t := (hasDerivAt_pi.mp (hv.2.2.1 t)) 2
  have hd := (hθ t ht').prodMk hz
  have he : (hamiltonAngularSpeed (v t) (w t),w t 2)=su2HamiltonCylinderField F (Q t) :=
    Prod.ext hspeed.1 hspeed.2
  rw [he] at hd
  have hEq : (fun r => (θ r,v r 2)) =ᶠ[nhds t] Q := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
    exact (hQ r hr).symm
  refine ⟨hstrip,hd.congr_of_eventuallyEq hEq.symm,?_⟩
  exact hsame


def su2ActualCylinderGoodWindow (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (T : ℝ) : Set HamiltonPlane :=
  {q | ∃ hq : q∈su2HamiltonCylinderStrip, ∀ t∈Icc (-1) (T+1),
    let v := actualSU2BodyOrbit F hF hAtlas (su2HamiltonCylinderPoint q hq) t
    0<(v 0)^2+(v 1)^2}

/-- Compact time and uniform Lipschitz dependence give one entire
open ball of initial points staying a positive distance from both
poles. This is a genuine property of the original flow. -/
theorem su2ActualCylinderGoodWindowUniform
    (F : SphereMetric (QIndex 1)) (hF : SpInvariant F)
    (hAtlas : HasAtlas (ι:=QIndex 1) 3) (T : ℝ) (hT : 0≤T)
    (p : HamiltonPlane) (hp : p∈su2ActualCylinderGoodWindow F hF hAtlas T) :
    ∃ r m : ℝ, 0<r ∧ r≤1 ∧ 0≤m ∧ m<1 ∧
      ∃ hU : Metric.ball p r⊆su2HamiltonCylinderStrip,
      ∀ q, ∀ hq : q∈Metric.ball p r, ∀ t∈Icc (-1) (T+1),
        |actualSU2BodyOrbit F hF hAtlas (su2HamiltonCylinderPoint q (hU hq)) t 2|≤m := by
  obtain ⟨hpS,hpP⟩ := hp
  let np := su2HamiltonCylinderPoint p hpS
  let v := actualSU2BodyOrbit F hF hAtlas np
  let h := fun t => |v t 2|
  have hv := actualSU2BodyOrbitSpec F hF hAtlas np
  have hC : ContinuousOn h (Icc (-1) (T+1)) := fun t _ =>
    (((hasDerivAt_pi.mp (hv.2.2.1 t)) 2).continuousAt.abs).continuousWithinAt
  have hN : (Icc (-1) (T+1)).Nonempty := ⟨0,by constructor <;> linarith⟩
  obtain ⟨t₀,ht₀,hm₀⟩ := isCompact_Icc.exists_isMaxOn hN hC
  let m₀ := h t₀
  have hm₀0 : 0≤m₀ := abs_nonneg _
  have hm₀lt : m₀<1 := by
    have hu := hv.2.1 t₀
    have hP := hpP t₀ ht₀
    simp [dot,Fin.sum_univ_succ] at hu
    change |v t₀ 2|<1
    apply abs_lt.mpr
    constructor <;> nlinarith
  let m := (m₀+1)/2
  have hm0 : 0≤m := by dsimp [m]; linarith
  have hmlt : m<1 := by dsimp [m]; linarith
  obtain ⟨K,hK⟩ := su2HamiltonBodyFieldLipschitzOnSphere F
  let C := Real.exp ((K:ℝ)*(T+1))
  have hCp : 0<C := Real.exp_pos _
  let δ := (m-m₀)/C
  have hδ : 0<δ := div_pos (by dsimp [m]; linarith) hCp
  let f := fun q : HamiltonPlane => bodyDirection q.1 q.2
  have hfp : ContinuousAt f p := (su2CylinderDirectionSmooth p.1 p.2 hpS.1 hpS.2).continuousAt
  obtain ⟨r₁,hr₁,hr₁'⟩ := Metric.continuousAt_iff.mp hfp δ hδ
  obtain ⟨r₂,hr₂,hr₂'⟩ := Metric.mem_nhds_iff.mp (su2HamiltonCylinderStripOpen.mem_nhds hpS)
  let r := min 1 (min r₁ r₂)
  have hr : 0<r := lt_min zero_lt_one (lt_min hr₁ hr₂)
  have hU : Metric.ball p r⊆su2HamiltonCylinderStrip := fun q hq =>
    hr₂' (Metric.mem_ball.mpr ((Metric.mem_ball.mp hq).trans_le
      ((min_le_right _ _).trans (min_le_right _ _))))
  refine ⟨r,m,hr,min_le_left _ _,hm0,hmlt,hU,?_⟩
  intro q hq t ht
  let nq := su2HamiltonCylinderPoint q (hU hq)
  have hqp : dist nq np<δ := by
    change dist (f q) (f p)<δ
    exact hr₁' ((Metric.mem_ball.mp hq).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have htAbs : |t|≤T+1 := abs_le.mpr ⟨by linarith [ht.1],ht.2⟩
  have hExp : Real.exp ((K:ℝ)*|t|)≤C :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htAbs K.2)
  have hd := su2ActualBodyFlowDistance F hF hAtlas K hK t nq np
  have hdist : dist (actualSU2BodyFlow F hF hAtlas t nq) (actualSU2BodyFlow F hF hAtlas t np)<m-m₀ := calc
    _ ≤ Real.exp ((K:ℝ)*|t|)*dist nq np := hd
    _ ≤ C*dist nq np := mul_le_mul_of_nonneg_right hExp dist_nonneg
    _ < C*δ := mul_lt_mul_of_pos_left hqp hCp
    _ = m-m₀ := by dsimp [δ]; field_simp
  have hz : |actualSU2BodyOrbit F hF hAtlas nq t 2-v t 2|<m-m₀ := by
    have hnorm := norm_le_pi_norm
      (actualSU2BodyOrbit F hF hAtlas nq t-v t) (2:Fin 3)
    have hdist' : ‖actualSU2BodyOrbit F hF hAtlas nq t-v t‖<m-m₀ := by
      simpa [actualSU2BodyFlow,v,dist_eq_norm] using hdist
    exact (by simpa [Pi.sub_apply,Real.norm_eq_abs] using hnorm :
      |actualSU2BodyOrbit F hF hAtlas nq t 2-v t 2|≤_).trans_lt hdist'
  change |actualSU2BodyOrbit F hF hAtlas nq t 2|≤m
  calc
    _ = |(actualSU2BodyOrbit F hF hAtlas nq t 2-v t 2)+v t 2| := by rw [sub_add_cancel]
    _ ≤ |actualSU2BodyOrbit F hF hAtlas nq t 2-v t 2|+|v t 2| := abs_add_le _ _
    _ ≤ m := by have hmax : |v t 2|≤m₀ := hm₀ ht; linarith

theorem su2ActualCylinderGoodWindowOpen
    (F : SphereMetric (QIndex 1)) (hF : SpInvariant F)
    (hAtlas : HasAtlas (ι:=QIndex 1) 3) (T : ℝ) (hT : 0≤T) :
    IsOpen (su2ActualCylinderGoodWindow F hF hAtlas T) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨r,m,hr,_,hm0,hmlt,hU,hb⟩ := su2ActualCylinderGoodWindowUniform F hF hAtlas T hT p hp
  apply mem_of_superset (Metric.ball_mem_nhds p hr)
  intro q hq
  refine ⟨hU hq,?_⟩
  intro t ht
  let v := actualSU2BodyOrbit F hF hAtlas (su2HamiltonCylinderPoint q (hU hq))
  have hUnit := (actualSU2BodyOrbitSpec F hF hAtlas (su2HamiltonCylinderPoint q (hU hq))).2.1 t
  have hz := hb q hq t ht
  simp [dot,Fin.sum_univ_succ] at hUnit
  change 0<(v t 0)^2+(v t 1)^2
  have hzz := abs_le.mp hz
  nlinarith [mul_nonneg (sub_nonneg.mpr hzz.2) (show 0≤m+v t 2 by linarith [hzz.1])]

theorem su2BodyUnitHorizontalOrPole (v : SU2BodySphere) :
    0<(v.val 0)^2+(v.val 1)^2 ∨ ∃ sign : Bool, v=su2HamiltonPole sign := by
  by_cases h : 0<(v.val 0)^2+(v.val 1)^2
  · exact Or.inl h
  · have hx : v.val 0=0 := by nlinarith [sq_nonneg (v.val 1)]
    have hy : v.val 1=0 := by nlinarith [sq_nonneg (v.val 0)]
    have hu := v.property
    simp [dot,Fin.sum_univ_succ,hx,hy] at hu
    have hz : v.val 2=1 ∨ v.val 2= -1 := by
      have h := sq_eq_sq_iff_eq_or_eq_neg.mp (show (v.val 2)^2=(1:ℝ)^2 by simpa [sq] using hu)
      exact h
    right
    rcases hz with hz|hz
    · refine ⟨true,Subtype.ext ?_⟩
      funext i
      fin_cases i <;> simp [su2HamiltonPole,hx,hy,hz]
    · refine ⟨false,Subtype.ext ?_⟩
      funext i
      fin_cases i <;> simp [su2HamiltonPole,hx,hy,hz]

theorem su2ActualCylinderGoodWindowConull
    (F : SphereMetric (QIndex 1)) (hF : SpInvariant F)
    (hAtlas : HasAtlas (ι:=QIndex 1) 3) (T : ℝ) :
    volume (su2HamiltonCylinderStrip \ su2ActualCylinderGoodWindow F hF hAtlas T)=0 := by
  have hsub : su2HamiltonCylinderStrip \ su2ActualCylinderGoodWindow F hF hAtlas T
      ⊆ su2ActualBodyPoleExceptional F hF hAtlas := by
    intro q hq
    have hbad := hq.2
    by_contra h
    apply hbad
    refine ⟨hq.1,?_⟩
    intro t ht
    rcases su2BodyUnitHorizontalOrPole
      (actualSU2BodyFlow F hF hAtlas t (su2HamiltonCylinderPoint q hq.1)) with hp|⟨sign,hpole⟩
    · exact hp
    · exact False.elim (h ⟨hq.1,sign,t,hpole⟩)
  exact le_antisymm ((measure_mono hsub).trans (le_of_eq (su2ActualBodyPoleExceptionalNull F hF hAtlas)))
    (zero_le _)


theorem su2HamiltonAngularSpeedBound (F : SphereMetric (QIndex 1))
    (m : ℝ) (hm0 : 0≤m) (hm : m<1) :
    ∃ M : ℝ, 0≤M ∧ ∀ v : SU2BodySphere, |v.val 2|≤m →
      |hamiltonAngularSpeed v.val (su2BodyField F v.val)|≤M := by
  let S := roundTangentSphere (0:Vec (Fin 3)) ∩ {v : Vec (Fin 3) | |v 2|≤m}
  have hclosed : IsClosed {v : Vec (Fin 3) | |v 2|≤m} :=
    isClosed_le ((continuous_apply (2:Fin 3)).abs) continuous_const
  have hc : IsCompact S := (roundTangentSphereCompact _).inter_right hclosed
  let ω := fun v : Vec (Fin 3) => hamiltonAngularSpeed v (su2BodyField F v)
  have hω : ContinuousOn (fun v => |ω v|) S := by
    intro v hv
    have hu := (su2BodySphereMember v).mp hv.1
    have hzz : -m≤v 2 ∧ v 2≤m := abs_le.mp hv.2
    have hden : 0<(v 0)^2+(v 1)^2 := by
      simp [dot,Fin.sum_univ_succ] at hu
      nlinarith [mul_nonneg (sub_nonneg.mpr hzz.2) (show 0≤m+v 2 by linarith [hzz.1])]
    have hf := (su2BodyFieldSmoothAtUnit F v ((su2BodySphereMember v).mp hv.1)).continuousAt
    have h₀ : ContinuousAt (fun z : Vec (Fin 3) => z 0) v := (continuous_apply _).continuousAt
    have h₁ : ContinuousAt (fun z : Vec (Fin 3) => z 1) v := (continuous_apply _).continuousAt
    have f₀ := (continuous_apply (0:Fin 3)).continuousAt.comp hf
    have f₁ := (continuous_apply (1:Fin 3)).continuousAt.comp hf
    have hcont : ContinuousAt ω v := by
      unfold ω hamiltonAngularSpeed
      exact ((h₀.mul f₁).sub (h₁.mul f₀)).div ((h₀.pow 2).add (h₁.pow 2)) hden.ne'
    exact hcont.abs.continuousWithinAt
  have hbdd : BddAbove ((fun v => |ω v|) '' S) := (hc.image_of_continuousOn hω).bddAbove
  obtain ⟨M,hM⟩ := hbdd
  refine ⟨max M 0,le_max_right _ _,?_⟩
  intro v hv
  exact (hM ⟨v.val,⟨(su2BodySphereMember v.val).mpr v.property,hv⟩,rfl⟩).trans (le_max_left _ _)

theorem su2ActualCylinderUnwrappedAreaAt (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (T : ℝ) (hT : 0≤T) (p : HamiltonPlane)
    (hp : p∈su2ActualCylinderGoodWindow F hF hAtlas T) :
    hamiltonPlaneAreaMapAt (fun q => su2ActualCylinderUnwrapped F hF hAtlas q T) p := by
  obtain ⟨r,m,hr,hr1,hm0,hm,hU,hbound⟩ :=
    su2ActualCylinderGoodWindowUniform F hF hAtlas T hT p hp
  obtain ⟨M,hM,hω⟩ := su2HamiltonAngularSpeedBound F m hm0 hm
  let B := |p.1|+1+M*T
  let S : Set HamiltonPlane := Icc (-B) B ×ˢ Icc (-m) m
  have hSB : S⊆su2HamiltonCylinderStrip := fun q hq =>
    ⟨by linarith [hq.2.1],by linarith [hq.2.2]⟩
  let Q := su2ActualCylinderUnwrapped F hF hAtlas
  have hPole : ∀ q, ∀ hq : q∈Metric.ball p r, ∀ t∈Icc (-1) (T+1),
      let v := actualSU2BodyOrbit F hF hAtlas (su2HamiltonCylinderPoint q (hU hq)) t
      0<(v 0)^2+(v 1)^2 := by
    intro q hq t ht
    let v := actualSU2BodyOrbit F hF hAtlas (su2HamiltonCylinderPoint q (hU hq))
    have hu := (actualSU2BodyOrbitSpec F hF hAtlas (su2HamiltonCylinderPoint q (hU hq))).2.1 t
    have hz := abs_le.mp (hbound q hq t ht)
    simp [dot,Fin.sum_univ_succ] at hu
    change 0<(v t 0)^2+(v t 1)^2
    nlinarith [mul_nonneg (sub_nonneg.mpr hz.2) (show 0≤m+v t 2 by linarith [hz.1])]
  have hODE : ∀ q∈Metric.ball p r, ∀ t∈Icc 0 T,
      HasDerivAt (Q q) (su2HamiltonCylinderField F (Q q t)) t := by
    intro q hq t ht
    have he := su2ActualCylinderUnwrappedSpec F hF hAtlas q (hU hq) (-1) (T+1)
      (by norm_num) (by linarith) (hPole q hq) t ⟨by linarith [ht.1],by linarith [ht.2]⟩
    exact he.2.1
  have hStay : ∀ q∈Metric.ball p r, ∀ t∈Icc 0 T, Q q t∈S := by
    intro q hq t ht
    let n := su2HamiltonCylinderPoint q (hU hq)
    let v := actualSU2BodyOrbit F hF hAtlas n
    have ht' : t∈Icc (-1) (T+1) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hz : |(Q q t).2|≤m := by
      simpa [Q,su2ActualCylinderUnwrapped,hU hq,n] using hbound q hq t ht'
    have hq1 : |q.1-p.1|≤1 := by
      have h := (Metric.mem_ball.mp hq).le.trans hr1
      rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq] at h
      exact (le_max_left _ _).trans h
    have hq2 : |q.1|≤|p.1|+1 := by
      calc
        _ = |(q.1-p.1)+p.1| := by rw [sub_add_cancel]
        _ ≤ |q.1-p.1|+|p.1| := abs_add_le _ _
        _ ≤ _ := by linarith
    have hI : |∫ s in (0:ℝ)..t, hamiltonAngularSpeed (v s) (su2BodyField F (v s))|≤M*t := by
      have he := intervalIntegral.norm_integral_le_of_norm_le_const
        (a:=0) (b:=t) (C:=M) (f:=fun s => hamiltonAngularSpeed (v s) (su2BodyField F (v s)))
        (fun s hs => by
          rw [uIoc_of_le ht.1] at hs
          have hs' : s∈Icc (-1) (T+1) := ⟨by linarith [hs.1],by linarith [hs.2,ht.2]⟩
          simpa [Real.norm_eq_abs] using hω (actualSU2BodyFlow F hF hAtlas s n) (hbound q hq s hs'))
      simpa [Real.norm_eq_abs,abs_of_nonneg ht.1] using he
    have hθ : |(Q q t).1|≤B := by
      change |(su2ActualCylinderUnwrapped F hF hAtlas q t).1|≤B
      rw [su2ActualCylinderUnwrapped,dif_pos (hU hq)]
      change |q.1+∫ s in (0:ℝ)..t, hamiltonAngularSpeed (v s) (su2BodyField F (v s))|≤B
      calc
        _ ≤ |q.1|+|∫ s in (0:ℝ)..t, hamiltonAngularSpeed (v s) (su2BodyField F (v s))| := abs_add_le _ _
        _ ≤ |p.1|+1+M*t := add_le_add hq2 hI
        _ ≤ B := add_le_add_left (mul_le_mul_of_nonneg_left ht.2 hM) _
    exact ⟨abs_le.mp hθ,abs_le.mp hz⟩
  obtain ⟨J,hdet,hJD,_,_,_⟩ := su2HamiltonCylinderAreaTime F S (Metric.ball p r)
    (isCompact_Icc.prod isCompact_Icc) ((convex_Icc _ _).prod (convex_Icc _ _)) hSB
    Metric.isOpen_ball Q T hT (fun q hq => su2ActualCylinderUnwrappedZero F hF hAtlas q (hU hq)) hODE hStay
  exact ⟨J p T,hJD p (Metric.mem_ball_self hr),hdet p (Metric.mem_ball_self hr) T ⟨hT,le_rfl⟩⟩

end
end HomogeneousRanders
