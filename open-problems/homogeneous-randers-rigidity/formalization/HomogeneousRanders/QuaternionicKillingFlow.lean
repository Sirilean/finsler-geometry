import HomogeneousRanders.MixedNormalInverse

/-!
# Actual three quaternionic isotropy Killing generators

The line turn with a(t)=cos t+xi sin t is an explicit unitary
one-parameter group. It gives genuine sphere isometries of the
original Sp-invariant metric. Differentiating the orbit at zero
produces X(z)=e xi(e*z), not a stipulated Killing field.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

def qUnitPhase (ξ : Q4) (t : ℝ) : Q4 :=
  Q4.add (Q4.realQ (Real.cos t)) (Q4.scale (Real.sin t) ξ)

theorem qUnitPhaseNorm (ξ : Q4) (hξ : Q4.Imaginary ξ)
    (hunit : Q4.sqNorm ξ=1) (t : ℝ) :
    Q4.sqNorm (qUnitPhase ξ t)=1 := by
  have hr : ξ.r=0 := hξ
  have hu : ξ.i*ξ.i+ξ.j*ξ.j+ξ.k*ξ.k=1 := by simpa [Q4.sqNorm,Q4.ip,hr] using hunit
  have ht := Real.sin_sq_add_cos_sq t
  unfold qUnitPhase Q4.realQ Q4.sqNorm Q4.ip Q4.add Q4.scale Q4.one
  simp only [hr,mul_zero,add_zero,zero_add,mul_one]
  nlinarith [congrArg (fun z => (Real.sin t)^2*z) hu]

theorem qUnitPhaseZero (ξ : Q4) : qUnitPhase ξ 0=Q4.one := by
  apply Q4.extCoordinates <;> simp [qUnitPhase,Q4.realQ,Q4.scale,Q4.add,Q4.one]

theorem qUnitPhaseGroup (ξ : Q4) (hξ : Q4.Imaginary ξ)
    (hunit : Q4.sqNorm ξ=1) (s t : ℝ) :
    qUnitPhase ξ (s+t)=Q4.mul (qUnitPhase ξ s) (qUnitPhase ξ t) := by
  have hr : ξ.r=0 := hξ
  have hu : ξ.i*ξ.i+ξ.j*ξ.j+ξ.k*ξ.k=1 := by simpa [Q4.sqNorm,Q4.ip,hr] using hunit
  apply Q4.extCoordinates <;>
    simp [qUnitPhase,Q4.realQ,Q4.add,Q4.scale,Q4.one,Q4.mul,hr,Real.sin_add,Real.cos_add]
  · nlinarith [congrArg (fun z => (Real.sin s*Real.sin t)*z) hu]
  · ring
  · ring
  · ring

theorem qLineTurnMoment {k : ℕ} (e z : QVec k) (a : Q4)
    (he : qHerm e e=Q4.one) :
    qHerm e (qLineTurn e a z)=Q4.mul a (qHerm e z) := by
  unfold qLineTurn
  rw [qHermAddRight,qPerpOrthogonal e z he,qHermRightScalar,he,Q4.oneMul,Q4.zeroAdd]

theorem qLineTurnPerp {k : ℕ} (e z : QVec k) (a : Q4)
    (he : qHerm e e=Q4.one) :
    qPerp e (qLineTurn e a z)=qPerp e z := by
  unfold qPerp at ⊢
  rw [qLineTurnMoment e z a he]
  change qVecSub (qVecAdd (qPerp e z) (qRight e (Q4.mul a (qHerm e z))))
    (qRight e (Q4.mul a (qHerm e z)))=qPerp e z
  funext i
  apply Q4.extCoordinates <;> simp [qVecAdd,qVecSub,Q4.add,Q4.sub,Q4.neg]

theorem qLineTurnGroup {k : ℕ} (e z : QVec k) (a b : Q4)
    (he : qHerm e e=Q4.one) :
    qLineTurn e a (qLineTurn e b z)=qLineTurn e (Q4.mul a b) z := by
  conv_lhs => rw [qLineTurn]
  conv_rhs => rw [qLineTurn]
  rw [qLineTurnPerp e z b he,qLineTurnMoment e z b he,Q4.mulAssoc]

theorem qLineTurnIdentity {k : ℕ} (e z : QVec k) :
    qLineTurn e Q4.one z=z := by
  unfold qLineTurn
  rw [Q4.oneMul,qLineDecompose]

/-- Actual linear sphere diffeomorphism represented by a quaternionic
unitary matrix, with its independent inverse. -/
def quaternionicSpDiffeomorphism {k : ℕ} (A : QMat k) (hA : IsSp A) :
    SphereDiffeomorphism (QIndex k) := by
  let L := spLinear A
  let E : Vec (QIndex k) ≃ₗ[ℝ] Vec (QIndex k) :=
    LinearEquiv.ofBijective L ⟨spActInjective A hA,spActionSurjective A hA⟩
  let C := E.toContinuousLinearEquiv
  exact {
    f := C
    inv := C.symm
    smoothF := C.toContinuousLinearMap.contDiff
    smoothInv := C.symm.toContinuousLinearMap.contDiff
    intoSphere := fun z hz => spActPreservesSphere A hA z hz
    invIntoSphere := by
      intro z hz
      change dot (C.symm z) (C.symm z)=1
      have hh := spActPreservesDot A hA (C.symm z) (C.symm z)
      change dot (C (C.symm z)) (C (C.symm z))=dot (C.symm z) (C.symm z) at hh
      rw [C.apply_symm_apply] at hh
      exact hh.symm.trans hz
    leftInverse := fun z _ => C.symm_apply_apply z
    rightInverse := fun z _ => C.apply_symm_apply z }

theorem quaternionicSpDiffeomorphismAction {k : ℕ}
    (A : QMat k) (hA : IsSp A) (z : Vec (QIndex k)) :
    (quaternionicSpDiffeomorphism A hA).f z=spAct A z := rfl

theorem quaternionicSpDiffeomorphismIsometry {k : ℕ}
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (A : QMat k) (hA : IsSp A) :
    MetricIsometry F (quaternionicSpDiffeomorphism A hA) := by
  intro z v hz hv
  let L := (spLinear A).toContinuousLinearMap
  change F.F (L z) (fderiv ℝ L z v)=F.F z v
  rw [L.fderiv]
  exact hF A hA z v hz hv

def qLinePhaseAct {k : ℕ} (e : QVec k) (ξ : Q4)
    (t : ℝ) (z : Vec (QIndex k)) : Vec (QIndex k) :=
  toReal (qLineTurn e (qUnitPhase ξ t) (fromReal z))

theorem qLinePhaseOrbitFormula {k : ℕ} (e : QVec k) (ξ : Q4)
    (z : Vec (QIndex k)) (t : ℝ) :
    qLinePhaseAct e ξ t z =
      toReal (qPerp e (fromReal z))+
      Real.cos t • toReal (qRight e (qHerm e (fromReal z)))+
      Real.sin t • toReal (qRight e (Q4.mul ξ (qHerm e (fromReal z)))) := by
  funext ij
  rcases ij with ⟨i,j⟩
  fin_cases j <;>
    simp [qLinePhaseAct,qLineTurn,qVecAdd,qRight,qUnitPhase,Q4.realQ,Q4.scale,
      Q4.one,Q4.add,Q4.mul,toReal] <;> ring

theorem qLinePhaseOrbitDerivative {k : ℕ} (e : QVec k) (ξ : Q4)
    (z : Vec (QIndex k)) :
    HasDerivAt (fun t : ℝ => qLinePhaseAct e ξ t z)
      (toReal (qRight e (Q4.mul ξ (qHerm e (fromReal z))))) 0 := by
  have h : (fun t : ℝ => qLinePhaseAct e ξ t z)=
      (fun t : ℝ => toReal (qPerp e (fromReal z))+
        Real.cos t • toReal (qRight e (qHerm e (fromReal z)))+
        Real.sin t • toReal (qRight e (Q4.mul ξ (qHerm e (fromReal z))))) :=
    funext (qLinePhaseOrbitFormula e ξ z)
  rw [h]
  have h1 := (Real.hasDerivAt_cos 0).smul_const (toReal (qRight e (qHerm e (fromReal z))))
  have h2 := (Real.hasDerivAt_sin 0).smul_const
    (toReal (qRight e (Q4.mul ξ (qHerm e (fromReal z)))))
  simpa using ((hasDerivAt_const (0:ℝ) (toReal (qPerp e (fromReal z)))).add h1).add h2

def actualQuaternionicKillingVariation {k : ℕ}
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (e : QVec k) (he : qHerm e e=Q4.one)
    (ξ : Q4) (hξ : Q4.Imaginary ξ) (hu : Q4.sqNorm ξ=1) :
    KillingVariation F := by
  let A := fun t => lineTurnMatrix e (qUnitPhase ξ t)
  have hA : ∀ t, IsSp (A t) := fun t => lineTurnMatrixIsSp e _ he (qUnitPhaseNorm ξ hξ hu t)
  let f := fun t => quaternionicSpDiffeomorphism (A t) (hA t)
  have hf : ∀ t z, (f t).f z=qLinePhaseAct e ξ t z := by
    intro t z
    rw [quaternionicSpDiffeomorphismAction]
    unfold spAct A qLinePhaseAct
    rw [lineTurnMatrixAction]
  refine {
    flow := f
    isometric := fun t => quaternionicSpDiffeomorphismIsometry F hF (A t) (hA t)
    initial := ?_
    groupLaw := ?_
    smoothOrbit := ?_ }
  · intro z hz
    rw [hf]
    unfold qLinePhaseAct
    rw [qUnitPhaseZero,qLineTurnIdentity,realQuaternionRoundTrip]
  · intro s t z hz
    rw [hf,hf,hf]
    unfold qLinePhaseAct
    rw [quaternionRealRoundTrip,qLineTurnGroup e _ _ _ he,qUnitPhaseGroup ξ hξ hu]
  · intro z hz
    have hf' : (fun t => (f t).f z)=(fun t => qLinePhaseAct e ξ t z) := funext (fun t => hf t z)
    rw [hf']
    have heq : (fun t : ℝ => qLinePhaseAct e ξ t z)=
        (fun t : ℝ => toReal (qPerp e (fromReal z))+
          Real.cos t • toReal (qRight e (qHerm e (fromReal z)))+
          Real.sin t • toReal (qRight e (Q4.mul ξ (qHerm e (fromReal z))))) :=
      funext (qLinePhaseOrbitFormula e ξ z)
    rw [heq]
    fun_prop

theorem actualQuaternionicKillingField {k : ℕ}
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (e : QVec k) (he : qHerm e e=Q4.one)
    (ξ : Q4) (hξ : Q4.Imaginary ξ) (hu : Q4.sqNorm ξ=1)
    (z : Vec (QIndex k)) :
    KillingField (actualQuaternionicKillingVariation F hF e he ξ hξ hu) z=
      toReal (qRight e (Q4.mul ξ (qHerm e (fromReal z)))) := by
  unfold KillingField
  have hEq : (fun t => ((actualQuaternionicKillingVariation F hF e he ξ hξ hu).flow t).f z)=
      (fun t => qLinePhaseAct e ξ t z) := by
    funext t
    change spAct (lineTurnMatrix e (qUnitPhase ξ t)) z=qLinePhaseAct e ξ t z
    unfold spAct qLinePhaseAct
    rw [lineTurnMatrixAction]
  rw [hEq]
  exact (qLinePhaseOrbitDerivative e ξ z).deriv

end
end HomogeneousRanders
