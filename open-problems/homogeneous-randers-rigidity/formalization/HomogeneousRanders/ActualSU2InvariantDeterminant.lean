import HomogeneousRanders.ActualSU2TraceIntegralIdentity
import HomogeneousRanders.SU2OrientedBasis

/-! The actual transverse determinant is independent of the
oriented orthonormal tangent frame. The ambient principal-minor
formula is global and smooth, including both coordinate poles.
It connects the physical moving frame in the orbit estimate
to the determinant integrated over the sphere. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff BigOperators

def su2AmbientHessianEntry (F : SphereMetric (QIndex 1))
    (n : Vec (Fin 3)) (i j : Fin 3) : ℝ :=
  su2BodyHessian F n (localBasis i) (localBasis j)

def su2AmbientHessianTrace (F : SphereMetric (QIndex 1)) (n : Vec (Fin 3)) : ℝ :=
  su2AmbientHessianEntry F n 0 0+su2AmbientHessianEntry F n 1 1+
    su2AmbientHessianEntry F n 2 2

def su2AmbientHessianDet (F : SphereMetric (QIndex 1)) (n : Vec (Fin 3)) : ℝ :=
  let B := su2AmbientHessianEntry F n
  B 0 0*B 1 1-B 0 1*B 1 0+
    (B 0 0*B 2 2-B 0 2*B 2 0)+
    (B 1 1*B 2 2-B 1 2*B 2 1)

theorem su2OrientedFullFrameDecomposition (n e f u : Vec (Fin 3))
    (hn : dot n n=1) (he : dot e e=1) (hf : dot f f=1)
    (hef : dot e f=0) (hne : dot n e=0) (hnf : dot n f=0)
    (hor : su2BodyCross e f=n) :
    u=(dot n u) • n+(dot e u) • e+(dot f u) • f := by
  let p := u-(dot n u) • n
  have hp : dot n p=0 := by simp [p,dotSubRight,dotSmulRight,hn]
  have h := su2OrientedPlaneSpan n e f p hn he hf hef hor hp
  have hen : dot e n=0 := by rwa [dotSwapActual]
  have hfn : dot f n=0 := by rwa [dotSwapActual]
  have heq : dot e p=dot e u := by simp [p,dotSubRight,dotSmulRight,hen]
  have hfq : dot f p=dot f u := by simp [p,dotSubRight,dotSmulRight,hfn]
  rw [heq,hfq] at h
  change u-(dot n u) • n=_ at h
  rw [sub_eq_iff_eq_add] at h
  refine h.trans ?_
  abel

theorem su2HessianFrameExpansion (F : SphereMetric (QIndex 1)) (hF : SpInvariant F)
    (n e f u v : Vec (Fin 3))
    (hn : dot n n=1) (he : dot e e=1) (hf : dot f f=1)
    (hef : dot e f=0) (hne : dot n e=0) (hnf : dot n f=0)
    (hor : su2BodyCross e f=n) :
    su2BodyHessian F n u v=
      su2BodyHessian F n e e*dot e u*dot e v+
      su2BodyHessian F n e f*(dot e u*dot f v+dot f u*dot e v)+
      su2BodyHessian F n f f*dot f u*dot f v := by
  have hnne : n≠0 := by intro h; rw [h] at hn; simp [dot] at hn
  have hrad : ∀ a, su2BodyHessian F n n a=0 :=
    fun a => actualSU2BodyHessianRadial F hF n a hnne
  have hrad' : ∀ a, su2BodyHessian F n a n=0 := by
    intro a
    rw [actualSU2BodyHessianSymmetric F n a n hn,hrad]
  have hsym := actualSU2BodyHessianSymmetric F n f e hn
  conv_lhs =>
    rw [su2OrientedFullFrameDecomposition n e f u hn he hf hef hne hnf hor,
      su2OrientedFullFrameDecomposition n e f v hn he hf hef hne hnf hor]
  unfold su2BodyHessian at *
  simp [map_add,map_smul,smul_eq_mul,hrad,hrad',hsym]
  ring

theorem bodyBasisDotCoordinate (v : Vec (Fin 3)) (i : Fin 3) : dot v (localBasis i)=v i := by
  simp [dot,localBasis,mul_ite]

theorem su2AmbientEntryFrame (F : SphereMetric (QIndex 1)) (hF : SpInvariant F)
    (n e f : Vec (Fin 3))
    (hn : dot n n=1) (he : dot e e=1) (hf : dot f f=1)
    (hef : dot e f=0) (hne : dot n e=0) (hnf : dot n f=0)
    (hor : su2BodyCross e f=n) (i j : Fin 3) :
    su2AmbientHessianEntry F n i j=
      su2BodyHessian F n e e*e i*e j+
      su2BodyHessian F n e f*(e i*f j+f i*e j)+
      su2BodyHessian F n f f*f i*f j := by
  unfold su2AmbientHessianEntry
  rw [su2HessianFrameExpansion F hF n e f _ _ hn he hf hef hne hnf hor]
  simp only [bodyBasisDotCoordinate]

theorem su2AmbientTraceFrame (F : SphereMetric (QIndex 1)) (hF : SpInvariant F)
    (n e f : Vec (Fin 3))
    (hn : dot n n=1) (he : dot e e=1) (hf : dot f f=1)
    (hef : dot e f=0) (hne : dot n e=0) (hnf : dot n f=0)
    (hor : su2BodyCross e f=n) :
    su2AmbientHessianTrace F n=su2BodyHessian F n e e+su2BodyHessian F n f f := by
  unfold su2AmbientHessianTrace
  simp_rw [su2AmbientEntryFrame F hF n e f hn he hf hef hne hnf hor]
  have he' : ∑ i : Fin 3, e i*e i=1 := he
  have hf' : ∑ i : Fin 3, f i*f i=1 := hf
  have hef' : ∑ i : Fin 3, e i*f i=0 := hef
  norm_num [Fin.sum_univ_succ] at he' hf' hef'
  linear_combination su2BodyHessian F n e e * he' + su2BodyHessian F n f f * hf' + 2 * su2BodyHessian F n e f * hef'

theorem su2AmbientDetFrame (F : SphereMetric (QIndex 1)) (hF : SpInvariant F)
    (n e f : Vec (Fin 3))
    (hn : dot n n=1) (he : dot e e=1) (hf : dot f f=1)
    (hef : dot e f=0) (hne : dot n e=0) (hnf : dot n f=0)
    (hor : su2BodyCross e f=n) :
    su2AmbientHessianDet F n=
      su2BodyHessian F n e e*su2BodyHessian F n f f-(su2BodyHessian F n e f)^2 := by
  let a := su2BodyHessian F n e e
  let b := su2BodyHessian F n e f
  let c := su2BodyHessian F n f f
  have hnorm : (e 0*f 1-e 1*f 0)^2+(e 0*f 2-e 2*f 0)^2+
      (e 1*f 2-e 2*f 1)^2=1 := by
    have hh : dot (su2BodyCross e f) (su2BodyCross e f)=1 := by rwa [hor]
    simp [su2BodyCross,imagCoordinates,imag3,Q4.cross,dot,Fin.sum_univ_succ,pow_two] at hh ⊢
    nlinarith
  calc
    _ = (a*c-b^2)*((e 0*f 1-e 1*f 0)^2+(e 0*f 2-e 2*f 0)^2+
      (e 1*f 2-e 2*f 1)^2) := by
      unfold su2AmbientHessianDet
      simp_rw [su2AmbientEntryFrame F hF n e f hn he hf hef hne hnf hor]
      unfold a b c
      ring
    _ = _ := by rw [hnorm,mul_one]

theorem su2AmbientHessianDetContinuousOnSphere (F : SphereMetric (QIndex 1)) :
    ContinuousOn (su2AmbientHessianDet F) su2UnitBodySphere := by
  intro n hn
  have hs := actualSU2BodySupportSmooth F n hn
  have hB := ((hs.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).continuousAt
  have h : ∀ i j, ContinuousAt (fun n => su2AmbientHessianEntry F n i j) n := by
    intro i j
    exact (hB.clm_apply continuousAt_const).clm_apply continuousAt_const
  unfold su2AmbientHessianDet
  have h01 := ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))
  have h02 := ((h 0 0).mul (h 2 2)).sub ((h 0 2).mul (h 2 0))
  have h12 := ((h 1 1).mul (h 2 2)).sub ((h 1 2).mul (h 2 1))
  exact ((h01.add h02).add h12).continuousWithinAt

end
end HomogeneousRanders
