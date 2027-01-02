import HomogeneousRanders.ActualSU2RotatedCoordinates

/-! Genuine critical-axis longitude rate expressed directly on
the actual body sphere, without a branch of argument. Inverse
rotation gives coordinates q=(x,y,z). For a nonpolar orbit
the usual angular-velocity quotient is exactly -2 h_z. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff BigOperators

def su2RotatedHeightVector (q : Vec (Fin 3)) : Vec (Fin 3) :=
  fun i => if i.val=0 then -q 2*q 0/(1-(q 2)^2)
    else if i.val=1 then -q 2*q 1/(1-(q 2)^2) else 1

def su2RotatedHeightRead (F : SphereMetric (QIndex 1)) (e f n v : Vec (Fin 3)) : ℝ :=
  dot (su2BodyGrad F v) (su2FrameRotation e f n
    (su2RotatedHeightVector (su2FrameInverse e f n v)))

def su2AngularRate (q dq : Vec (Fin 3)) : ℝ :=
  (q 0*dq 1-q 1*dq 0)/(1-(q 2)^2)

theorem su2RotatedHeightVectorCylinder (θ z : ℝ) (hz : -1<z) (hz' : z<1) :
    su2RotatedHeightVector (bodyDirection θ z)=su2BodyHeight θ z := by
  let r := Real.sqrt (1-z^2)
  have hr : 0<r := Real.sqrt_pos.mpr (by nlinarith)
  have hr2 : r^2=1-z^2 := Real.sq_sqrt (by nlinarith)
  funext i
  fin_cases i <;> simp [su2RotatedHeightVector,bodyDirection,su2BodyHeight]
  · rw [←hr2,Real.sqrt_sq hr.le];field_simp [ne_of_gt hr]
  · rw [←hr2,Real.sqrt_sq hr.le];field_simp [ne_of_gt hr]

theorem su2AngularRateCross (q g : Vec (Fin 3))
    (hq : dot q q=1) (hz : -1<q 2) (hz' : q 2<1) :
    su2AngularRate q ((2:ℝ) • su2BodyCross q g)= -2*dot g (su2RotatedHeightVector q) := by
  have hd : 1-(q 2)^2≠0 := by nlinarith
  have hn : q 0^2+q 1^2+q 2^2=1 := by simpa [dot,Fin.sum_univ_succ,pow_two,add_assoc] using hq
  unfold su2AngularRate
  simp [su2BodyCross,imagCoordinates,imag3,Q4.cross,Pi.smul_apply,smul_eq_mul,
    dot,su2RotatedHeightVector,Fin.sum_univ_succ]
  field_simp [hd]
  nlinarith [congrArg (fun z => g 2*z) hn]

theorem su2ActualRotatedLongitudeRate (F : SphereMetric (QIndex 1))
    (e f n v : Vec (Fin 3)) (he : dot e e=1) (hf : dot f f=1) (hn : dot n n=1)
    (hef : dot e f=0) (hne : dot n e=0) (hnf : dot n f=0)
    (hor : su2BodyCross e f=n) (hv : dot v v=1)
    (hz : -1<(su2FrameInverse e f n v) 2) (hz' : (su2FrameInverse e f n v) 2<1) :
    su2AngularRate (su2FrameInverse e f n v)
      (su2FrameInverse e f n (su2BodyField F v))=
      -2*su2RotatedHeightRead F e f n v := by
  let R := su2FrameRotation e f n
  let I := su2FrameInverse e f n
  let q := I v
  let g := I (su2BodyGrad F v)
  have hR : ∀ x, R (I x)=x :=
    su2FrameInverseRight e f n he hf hn hef hne hnf hor
  have hI : ∀ x, I (R x)=x := su2FrameInverseLeft e f n he hf hn hef hne hnf
  have hpair : ∀ a b, dot (R a) (R b)=dot a b :=
    su2FrameRotationPair e f n he hf hn hef hne hnf
  have hq : dot q q=1 := by rw [←hpair,hR];exact hv
  have hcross : su2BodyCross v (su2BodyGrad F v)=R (su2BodyCross q g) := by
    rw [←su2FrameRotationCross e f n he hf hef hor,hR,hR]
  have hs : su2BodyCross v (su2BodySphericalGrad F v)=su2BodyCross v (su2BodyGrad F v) := by
    unfold su2BodySphericalGrad
    rw [←one_smul ℝ (su2BodyGrad F v),su2BodyCrossSubSmul,one_smul,su2BodyCrossSelf,smul_zero,sub_zero,one_smul]
  unfold su2BodyField su2RotatedHeightRead
  rw [hs,hcross,map_smul,hI,su2AngularRateCross q g hq hz hz']
  rw [←hpair,hR]

theorem su2ActualRotatedHeightDerivative (F : SphereMetric (QIndex 1))
    (e f n : Vec (Fin 3)) (he : dot e e=1) (hf : dot f f=1) (hn : dot n n=1)
    (hef : dot e f=0) (hne : dot n e=0) (hnf : dot n f=0)
    (θ z : ℝ) (hz : -1<z) (hz' : z<1) :
    HasDerivAt (fun b => bodySupport F (su2FrameRotation e f n (bodyDirection θ b)))
      (dot (su2BodyGrad F (su2FrameRotation e f n (bodyDirection θ z)))
        (su2FrameRotation e f n (su2BodyHeight θ z))) z := by
  let R := (su2FrameRotation e f n).toContinuousLinearMap
  let v := R (bodyDirection θ z)
  have hv : dot v v=1 := by
    exact (su2FrameRotationPair e f n he hf hn hef hne hnf _ _).trans
      (su2BodyDirectionUnit θ z hz hz')
  have hd := R.hasFDerivAt.comp_hasDerivAt z (su2BodyHeightDerivative θ z hz hz')
  have hs := (actualSU2BodySupportSmooth F v hv).differentiableAt (by simp)
  have h := hs.hasFDerivAt.comp_hasDerivAt z hd
  rw [su2BodyGrad,roundGradientPairing]
  exact h

theorem su2ActualRotatedReadoutCoordinate (F : SphereMetric (QIndex 1))
    (e f n : Vec (Fin 3)) (he : dot e e=1) (hf : dot f f=1) (hn : dot n n=1)
    (hef : dot e f=0) (hne : dot n e=0) (hnf : dot n f=0)
    (θ z : ℝ) (hz : -1<z) (hz' : z<1) :
    su2RotatedHeightRead F e f n (su2FrameRotation e f n (bodyDirection θ z))=
      deriv (fun b => bodySupport F (su2FrameRotation e f n (bodyDirection θ b))) z := by
  unfold su2RotatedHeightRead
  rw [su2FrameInverseLeft e f n he hf hn hef hne hnf,
    su2RotatedHeightVectorCylinder θ z hz hz',
    (su2ActualRotatedHeightDerivative F e f n he hf hn hef hne hnf θ z hz hz').deriv]

end
end HomogeneousRanders
