import HomogeneousRanders.ActualSU2CriticalAxisRotation

/-! The true nonpolar trajectories admit a real longitude lift
on every compact time window. At time π the common geodesic
endpoint specifies the same rotation on every lifted trajectory.
The increment is obtained by integrating the actual meridian
partial, not by choosing an arbitrary winding number. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped Interval
open Filter Topology Set MeasureTheory

def su2RotatedBodyPoint (e f n : Vec (Fin 3))
    (he : dot e e=1) (hf : dot f f=1) (hn : dot n n=1)
    (hef : dot e f=0) (hne : dot n e=0) (hnf : dot n f=0)
    (p : ℝ×ℝ) (hp : p∈su2HamiltonCylinderStrip) : SU2BodySphere :=
  ⟨su2FrameRotation e f n (bodyDirection p.1 p.2),
    (su2FrameRotationPair e f n he hf hn hef hne hnf _ _).trans
      (su2BodyDirectionUnit p.1 p.2 hp.1 hp.2)⟩

theorem actualSU2CriticalAxisOrbitNonpolar (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (e f n : Vec (Fin 3)) (he : dot e e=1) (hf : dot f f=1) (hn : dot n n=1)
    (hef : dot e f=0) (hne : dot n e=0) (hnf : dot n f=0)
    (hor : su2BodyCross e f=n)
    (hcrit : su2BodySphericalGrad F n=0) (hcrit' : su2BodySphericalGrad F (-n)=0)
    (p : ℝ×ℝ) (hp : p∈su2HamiltonCylinderStrip) (t : ℝ) :
    let v := (actualSU2BodyFlow F hF hAtlas t (su2RotatedBodyPoint e f n he hf hn hef hne hnf p hp)).val
    let q := su2FrameInverse e f n v
    dot q q=1 ∧ -1<q 2 ∧ q 2<1 := by
  let b := su2RotatedBodyPoint e f n he hf hn hef hne hnf p hp
  let v := (actualSU2BodyFlow F hF hAtlas t b).val
  let I := su2FrameInverse e f n
  let R := su2FrameRotation e f n
  let q := I v
  let nPos : SU2BodySphere := ⟨n,hn⟩
  let nNeg : SU2BodySphere := ⟨-n,by simpa [dot] using hn⟩
  have hR : ∀ x, R (I x)=x :=
    su2FrameInverseRight e f n he hf hn hef hne hnf hor
  have hI : ∀ x, I (R x)=x := su2FrameInverseLeft e f n he hf hn hef hne hnf
  have hpair : ∀ a b, dot (R a) (R b)=dot a b :=
    su2FrameRotationPair e f n he hf hn hef hne hnf
  have hb0 : I b.val=bodyDirection p.1 p.2 := hI _
  have hnpos : I n=su2North := by rw [←su2FrameRotationNorth e f n,hI]
  have hnneg : I (-n)=su2South := by rw [←su2FrameRotationSouth e f n,hI]
  have hbplus : b≠nPos := by
    intro h
    have hh := congrArg (fun x : SU2BodySphere => I x.val 2) h
    change I b.val 2=I n 2 at hh
    rw [hb0,hnpos] at hh
    change p.2=1 at hh
    linarith [hp.2]
  have hbminus : b≠nNeg := by
    intro h
    have hh := congrArg (fun x : SU2BodySphere => I x.val 2) h
    change I b.val 2=I (-n) 2 at hh
    rw [hb0,hnneg] at hh
    change p.2= -1 at hh
    linarith [hp.1]
  have hva := actualSU2BodyFlowAvoidFixed F hF hAtlas nPos b hcrit hbplus t
  have hvb := actualSU2BodyFlowAvoidFixed F hF hAtlas nNeg b hcrit' hbminus t
  have hq : dot q q=1 := by rw [←hpair,hR];exact (actualSU2BodyFlow F hF hAtlas t b).property
  have hsq : q 0^2+q 1^2+q 2^2=1 := by simpa [dot,Fin.sum_univ_succ,pow_two,add_assoc] using hq
  have hlo : -1≤q 2 := by nlinarith [sq_nonneg (q 0),sq_nonneg (q 1)]
  have hhi : q 2≤1 := by nlinarith [sq_nonneg (q 0),sq_nonneg (q 1)]
  refine ⟨hq,lt_of_le_of_ne hlo ?_,lt_of_le_of_ne hhi ?_⟩
  · intro heq
    have hq0 : q 0=0 := by nlinarith [sq_nonneg (q 1)]
    have hq1 : q 1=0 := by nlinarith [sq_nonneg (q 0)]
    have hQ : q=su2South := by funext i;fin_cases i <;> simp [su2South,hq0,hq1];exact heq.symm
    apply hvb
    apply Subtype.ext
    change v= -n
    rw [←hR v,show I v=q from rfl,hQ,su2FrameRotationSouth]
  · intro heq
    have hq0 : q 0=0 := by nlinarith [sq_nonneg (q 1)]
    have hq1 : q 1=0 := by nlinarith [sq_nonneg (q 0)]
    have hQ : q=su2North := by funext i;fin_cases i <;> simp [su2North,hq0,hq1];exact heq
    apply hva
    apply Subtype.ext
    change v=n
    rw [←hR v,show I v=q from rfl,hQ,su2FrameRotationNorth]

def su2RotatedLongitudeIncrement (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (e f n : Vec (Fin 3)) (b : SU2BodySphere) : ℝ :=
  ∫ t in (0:ℝ)..Real.pi, -2*su2RotatedHeightRead F e f n
    (actualSU2BodyFlow F hF hAtlas t b).val

theorem actualSU2CriticalAxisLongitudeLift (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (e f n : Vec (Fin 3)) (he : dot e e=1) (hf : dot f f=1) (hn : dot n n=1)
    (hef : dot e f=0) (hne : dot n e=0) (hnf : dot n f=0)
    (hor : su2BodyCross e f=n)
    (hcrit : su2BodySphericalGrad F n=0) (hcrit' : su2BodySphericalGrad F (-n)=0)
    (p : ℝ×ℝ) (hp : p∈su2HamiltonCylinderStrip) :
    let b := su2RotatedBodyPoint e f n he hf hn hef hne hnf p hp
    let v := (actualSU2BodyFlow F hF hAtlas Real.pi b).val
    let q := su2FrameInverse e f n v
    bodyDirection (p.1+su2RotatedLongitudeIncrement F hF hAtlas e f n b) (q 2)=q := by
  let b := su2RotatedBodyPoint e f n he hf hn hef hne hnf p hp
  let I := (su2FrameInverse e f n).toContinuousLinearMap
  let v := fun t => (actualSU2BodyFlow F hF hAtlas t b).val
  let q := fun t => I (v t)
  let w := fun t => I (su2BodyField F (v t))
  have hq : ∀ t, dot (q t) (q t)=1 ∧ -1<q t 2 ∧ q t 2<1 :=
    actualSU2CriticalAxisOrbitNonpolar F hF hAtlas e f n he hf hn hef hne hnf hor hcrit hcrit' p hp
  have hq0 : q 0=bodyDirection p.1 p.2 := by
    unfold q v
    rw [actualSU2BodyFlowZero]
    exact su2FrameInverseLeft e f n he hf hn hef hne hnf _
  have hD : ∀ t, HasDerivAt q (w t) t :=
    fun t => I.hasFDerivAt.comp_hasDerivAt t ((actualSU2BodyOrbitSpec F hF hAtlas b).2.2.1 t)
  have hvC : Continuous v := continuous_iff_continuousAt.mpr
    (fun t => ((actualSU2BodyOrbitSpec F hF hAtlas b).2.2.1 t).continuousAt)
  have hwC : Continuous w := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact I.continuous.continuousAt.comp ((su2BodyFieldSmoothAtUnit F (v t)
      (actualSU2BodyFlow F hF hAtlas t b).property).continuousAt.comp hvC.continuousAt)
  have hqPole : ∀ t, (q t 0)^2+(q t 1)^2>0 := by
    intro t
    have h := (hq t).1
    simp [dot,Fin.sum_univ_succ] at h
    nlinarith [(hq t).2.1,(hq t).2.2]
  obtain ⟨θ,hθ0,hθI,hθD,hθrep⟩ := hamiltonActualLongitudeLift q w p hp (-1) (Real.pi+1)
    (by norm_num) (by positivity) hq0 (fun t ht => hD t) hwC.continuousOn
    (fun t ht => (hq t).1) (fun t ht => hqPole t)
  have hpi : Real.pi∈Icc (-1:ℝ) (Real.pi+1) := by constructor <;> linarith [Real.pi_pos]
  have hω : ∀ t, hamiltonAngularSpeed (q t) (w t)=
      -2*su2RotatedHeightRead F e f n (v t) := by
    intro t
    have hden : (q t 0)^2+(q t 1)^2=1-(q t 2)^2 := by
      have h := (hq t).1
      simp [dot,Fin.sum_univ_succ] at h
      linarith
    unfold hamiltonAngularSpeed
    rw [hden]
    exact su2ActualRotatedLongitudeRate F e f n (v t) he hf hn hef hne hnf hor
      (actualSU2BodyFlow F hF hAtlas t b).property (hq t).2.1 (hq t).2.2
  have hδ : θ Real.pi=p.1+su2RotatedLongitudeIncrement F hF hAtlas e f n b := by
    rw [hθI Real.pi hpi]
    simp_rw [hω]
    rfl
  dsimp only
  rw [←hδ]
  exact hθrep Real.pi hpi

end
end HomogeneousRanders
