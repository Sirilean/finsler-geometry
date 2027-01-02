import HomogeneousRanders.ActualSU2LongitudeIncrementContinuous

/-! The time-π rotation fixes the longitude increment modulo
2π. Continuity on the connected actual nonpolar cylinder
removes the integer ambiguity by the intermediate value theorem.
This avoids any assumption of irrational rotation. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped Interval
open Filter Topology Set MeasureTheory

theorem su2SamePhaseShortInterval (a b : ℝ)
    (hc : Real.cos a=Real.cos b) (hs : Real.sin a=Real.sin b)
    (hlo : -(2*Real.pi)<a-b) (hhi : a-b<2*Real.pi) : a=b := by
  have h := Real.cos_sub a b
  rw [hc,hs] at h
  have he : Real.cos (a-b)=1 := by nlinarith [Real.sin_sq_add_cos_sq b]
  exact sub_eq_zero.mp ((Real.cos_eq_one_iff_of_lt_of_lt hlo hhi).mp he)

theorem continuousPhaseConstantOnConvex (S : Set (ℝ×ℝ)) (hS : Convex ℝ S)
    (d : ℝ×ℝ → ℝ) (hd : ContinuousOn d S) (b : ℝ)
    (hphase : ∀ p∈S, Real.cos (d p)=Real.cos b ∧ Real.sin (d p)=Real.sin b)
    (p q : ℝ×ℝ) (hp : p∈S) (hq : q∈S) : d p=d q := by
  have ordered : ∀ p q : ℝ×ℝ, p∈S → q∈S → d p<d q → False := by
    intro u v hu hv huv
    let a := min ((d v-d u)/2) Real.pi
    have ha : 0<a := lt_min (by linarith) Real.pi_pos
    have ha' : a≤Real.pi := min_le_right _ _
    have ha2 : a≤(d v-d u)/2 := min_le_left _ _
    let f := fun t : ℝ => d ((1-t) • u+t • v)
    have hmap : MapsTo (fun t : ℝ => (1-t) • u+t • v) (Icc (0:ℝ) 1) S := by
      intro t ht
      exact hS hu hv (by linarith [ht.2]) ht.1 (by ring)
    have hf : ContinuousOn f (Icc (0:ℝ) 1) := hd.comp (by fun_prop) hmap
    have hf0 : f 0=d u := by simp [f]
    have hf1 : f 1=d v := by simp [f]
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ)≤1) hf
      (show d u+a∈Icc (f 0) (f 1) from by rw [hf0,hf1];constructor <;> linarith)
    have h₁ := hphase _ (hmap ht)
    have h₂ := hphase u hu
    have hcos : Real.cos (f t)=Real.cos (d u) := h₁.1.trans h₂.1.symm
    have hsin : Real.sin (f t)=Real.sin (d u) := h₁.2.trans h₂.2.symm
    have hsame := su2SamePhaseShortInterval (f t) (d u) hcos hsin
      (by rw [he];linarith [Real.pi_pos]) (by rw [he];linarith [Real.pi_pos])
    linarith
  rcases lt_trichotomy (d p) (d q) with h|h|h
  · exact False.elim (ordered p q hp hq h)
  · exact h
  · exact False.elim (ordered q p hq hp h)

theorem actualSU2CriticalAxisIncrementPhase (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (a : Vec (QIndex 1))
    (hEnd : ∀ γ, UnitGeodesic 3 F γ → γ 0=baseX (by decide : 1≤1) →
      γ Real.pi=a ∧ ∀ t, 0<t → t≤Real.pi → γ t≠baseX (by decide : 1≤1))
    (e f n : Vec (Fin 3)) (he : dot e e=1) (hf : dot f f=1) (hn : dot n n=1)
    (hef : dot e f=0) (hne : dot n e=0) (hnf : dot n f=0)
    (hor : su2BodyCross e f=n)
    (hcrit : su2BodySphericalGrad F n=0) (hcrit' : su2BodySphericalGrad F (-n)=0)
    (p : ℝ×ℝ) (hp : p∈su2HamiltonCylinderStrip) :
    let b := su2RotatedBodyPoint e f n he hf hn hef hne hnf p hp
    let δ := su2RotatedLongitudeIncrement F hF hAtlas e f n b
    Real.cos δ=Real.cos (-2*Real.pi*bodySupport F n) ∧
      Real.sin δ=Real.sin (-2*Real.pi*bodySupport F n) := by
  let b := su2RotatedBodyPoint e f n he hf hn hef hne hnf p hp
  let R := su2FrameRotation e f n
  let I := su2FrameInverse e f n
  let v := (actualSU2BodyFlow F hF hAtlas Real.pi b).val
  let q := I v
  let D := su2RotatedLongitudeIncrement F hF hAtlas e f n b
  let c := -2*Real.pi*bodySupport F n
  have hR : ∀ x, I (R x)=x := su2FrameInverseLeft e f n he hf hn hef hne hnf
  have hLift := actualSU2CriticalAxisLongitudeLift F hF hAtlas e f n he hf hn hef hne hnf hor
    hcrit hcrit' p hp
  have hEnd' := actualSU2CriticalAxisEndpointRotation F hF hAtlas a hEnd e f n he hf hn
    hef hne hnf hor hcrit p.1 p.2 hp.1.le hp.2.le
  have hq : q=bodyDirection (p.1+c) p.2 := by
    unfold q v
    rw [show (actualSU2BodyFlow F hF hAtlas Real.pi b).val=R (bodyDirection (p.1+c) p.2) from by
      simpa [b,R,c,sub_eq_add_neg,neg_mul] using hEnd',hR]
  have hq2 : q 2=p.2 := by rw [hq];rfl
  have heq : bodyDirection (p.1+D) p.2=bodyDirection (p.1+c) p.2 := by
    change bodyDirection (p.1+D) p.2=_
    calc
      _ = bodyDirection (p.1+D) (q 2) := by rw [hq2]
      _ = q := hLift
      _ = _ := hq
  have hr : Real.sqrt (1-p.2^2)≠0 := ne_of_gt (Real.sqrt_pos.mpr (by nlinarith [hp.1,hp.2]))
  have hx := congrFun heq 0
  have hy := congrFun heq 1
  change Real.sqrt (1-p.2^2)*Real.cos (p.1+D)=Real.sqrt (1-p.2^2)*Real.cos (p.1+c) at hx
  change Real.sqrt (1-p.2^2)*Real.sin (p.1+D)=Real.sqrt (1-p.2^2)*Real.sin (p.1+c) at hy
  have hc := mul_left_cancel₀ hr hx
  have hs := mul_left_cancel₀ hr hy
  have he' : D=(p.1+D)-p.1 := by ring
  have hc' : c=(p.1+c)-p.1 := by ring
  change Real.cos D=Real.cos c ∧ Real.sin D=Real.sin c
  constructor
  · rw [he',hc',Real.cos_sub,Real.cos_sub,hc,hs]
  · rw [he',hc',Real.sin_sub,Real.sin_sub,hc,hs]

theorem actualSU2CriticalAxisIncrementConstant (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (a : Vec (QIndex 1))
    (hEnd : ∀ γ, UnitGeodesic 3 F γ → γ 0=baseX (by decide : 1≤1) →
      γ Real.pi=a ∧ ∀ t, 0<t → t≤Real.pi → γ t≠baseX (by decide : 1≤1))
    (e f n : Vec (Fin 3)) (he : dot e e=1) (hf : dot f f=1) (hn : dot n n=1)
    (hef : dot e f=0) (hne : dot n e=0) (hnf : dot n f=0)
    (hor : su2BodyCross e f=n)
    (hcrit : su2BodySphericalGrad F n=0) (hcrit' : su2BodySphericalGrad F (-n)=0) :
    ∃ δ : ℝ, ∀ p (hp : p∈su2HamiltonCylinderStrip),
      su2RotatedLongitudeIncrement F hF hAtlas e f n
        (su2RotatedBodyPoint e f n he hf hn hef hne hnf p hp)=δ := by
  let d := fun p => ∫ t in (0:ℝ)..Real.pi,
    su2CriticalAxisPlaneIntegrand F hF hAtlas e f n he hf hn hef hne hnf (t,p)
  have hd := actualSU2CriticalAxisIncrementContinuous F hF hAtlas e f n he hf hn hef hne hnf
    hor hcrit hcrit'
  have hEq : ∀ p (hp : p∈su2HamiltonCylinderStrip), d p=
    su2RotatedLongitudeIncrement F hF hAtlas e f n
        (su2RotatedBodyPoint e f n he hf hn hef hne hnf p hp) := by
    intro p hp
    simp [d,su2RotatedLongitudeIncrement,su2CriticalAxisPlaneIntegrand,hp]
  have hphase : ∀ p∈su2HamiltonCylinderStrip,
    Real.cos (d p)=Real.cos (-2*Real.pi*bodySupport F n) ∧
    Real.sin (d p)=Real.sin (-2*Real.pi*bodySupport F n) := by
    intro p hp
    rw [hEq p hp]
    exact actualSU2CriticalAxisIncrementPhase F hF hAtlas a hEnd e f n he hf hn hef hne hnf
      hor hcrit hcrit' p hp
  have hconvex : Convex ℝ su2HamiltonCylinderStrip := by
    rw [show su2HamiltonCylinderStrip = ((Set.univ : Set ℝ) ×ˢ Ioo (-1:ℝ) 1) by ext p; simp [su2HamiltonCylinderStrip] ]
    exact convex_univ.prod (convex_Ioo _ _)
  have hp0 : ((0:ℝ),0)∈su2HamiltonCylinderStrip := by norm_num [su2HamiltonCylinderStrip]
  refine ⟨d (0,0),?_⟩
  intro p hp
  rw [←hEq p hp]
  exact continuousPhaseConstantOnConvex _ hconvex d hd _ hphase p (0,0) hp hp0

end
end HomogeneousRanders
