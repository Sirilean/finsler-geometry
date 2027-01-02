import HomogeneousRanders.EndpointLocalConst

/-!
# Actual round isometries by real reflections

The round group transitivity needed in the navigation converse is
constructive: reflect across the hyperplane normal to x-z. The
orthogonal action and preservation of the actual navigation support
are proved from the bilinear pairing. The Lie-group classification
of all transitive sphere actions is a separate obligation.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

def reflectRound {ι : Type*} [Fintype ι]
    (a z : Vec ι) : Vec ι :=
  z-(2*dot a z/dot a a) • a

theorem reflectRoundPreservesDot {ι : Type*} [Fintype ι]
    (a u v : Vec ι) (ha : a≠0) :
    dot (reflectRound a u) (reflectRound a v)=dot u v := by
  have haa := roundDotSelfPositive a ha
  unfold reflectRound
  rw [dotSubLeft,dotSubRight,dotSubRight,
    dotSmulRight,dotSmulLeft,dotSmulLeft,dotSmulRight,
    dotSwapActual u a]
  field_simp [ne_of_gt haa]
  ring

theorem reflectRoundInvolution {ι : Type*} [Fintype ι]
    (a u : Vec ι) (ha : a≠0) :
    reflectRound a (reflectRound a u)=u := by
  have haa := roundDotSelfPositive a ha
  have he : dot a (reflectRound a u)=-dot a u := by
    unfold reflectRound
    rw [dotSubRight,dotSmulRight]
    field_simp [ne_of_gt haa]
    ring
  unfold reflectRound at ⊢
  rw [show dot a (u-(2*dot a u/dot a a) • a)=-dot a u from he]
  funext i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem reflectRoundMapSpherePair {ι : Type*} [Fintype ι]
    (x z : Vec ι) (hx : OnSphere x) (hz : OnSphere z) (hne : x≠z) :
    reflectRound (x-z) x=z := by
  have hne' : x-z≠0 := sub_ne_zero.mpr hne
  have hpos := roundDotSelfPositive (x-z) hne'
  have he : 2*dot (x-z) x=dot (x-z) (x-z) := by
    rw [dotSubLeft,dotSubLeft,dotSubRight,dotSubRight,
      show dot x x=1 from hx,show dot z z=1 from hz,dotSwapActual z x]
    ring
  unfold reflectRound
  rw [he,div_self (ne_of_gt hpos),one_smul]
  abel

def roundReflectionLinear {ι : Type*} [Fintype ι] (a : Vec ι) :
    Vec ι →ₗ[ℝ] Vec ι where
  toFun := reflectRound a
  map_add' := by
    intro x y
    unfold reflectRound
    rw [dotAddRight]
    have h : 2*(dot a x+dot a y)/dot a a=
        2*dot a x/dot a a+2*dot a y/dot a a := by ring
    rw [h,add_smul]
    abel
  map_smul' := by
    intro r x
    unfold reflectRound
    rw [RingHom.id_apply,dotSmulRight,smul_sub,smul_smul]
    congr 1
    congr 1
    ring

theorem roundReflectionLinearApply {ι : Type*} [Fintype ι]
    (a x : Vec ι) : roundReflectionLinear a x=reflectRound a x := rfl

/-- Construct an actual sphere diffeomorphism from the reflection. -/
def roundReflectionDiffeomorphism {ι : Type*} [Fintype ι]
    (a : Vec ι) (ha : a≠0) : SphereDiffeomorphism ι where
  f := reflectRound a
  inv := reflectRound a
  smoothF := (roundReflectionLinear a).toContinuousLinearMap.contDiff
  smoothInv := (roundReflectionLinear a).toContinuousLinearMap.contDiff
  intoSphere := fun x hx => by
    change dot (reflectRound a x) (reflectRound a x)=1
    rw [reflectRoundPreservesDot a x x ha]
    exact hx
  invIntoSphere := fun x hx => by
    change dot (reflectRound a x) (reflectRound a x)=1
    rw [reflectRoundPreservesDot a x x ha]
    exact hx
  leftInverse := fun x _ => reflectRoundInvolution a x ha
  rightInverse := fun x _ => reflectRoundInvolution a x ha

theorem reflectionPreservesRoundLength {ι : Type*} [Fintype ι]
    (a y : Vec ι) (ha : a≠0) :
    roundLength (reflectRound a y)=roundLength y := by
  rw [roundLength,reflectRoundPreservesDot a y y ha]
  rfl

theorem roundNormReflectionIsometry {ι : Type*} [Fintype ι]
    (F : SphereMetric ι)
    (hF : ∀ x y, OnSphere x → Tangent x y → F.F x y=roundLength y)
    (a : Vec ι) (ha : a≠0) :
    MetricIsometry F (roundReflectionDiffeomorphism a ha) := by
  intro x y hx hy
  let R := (roundReflectionLinear a).toContinuousLinearMap
  have hd : fderiv ℝ (roundReflectionDiffeomorphism a ha).f x y=reflectRound a y := by
    change fderiv ℝ R x y=_
    rw [R.fderiv]
    rfl
  rw [hd]
  have hx' := (roundReflectionDiffeomorphism a ha).intoSphere x hx
  have hy' : Tangent ((roundReflectionDiffeomorphism a ha).f x) (reflectRound a y) := by
    change dot (reflectRound a x) (reflectRound a y)=0
    rw [reflectRoundPreservesDot a x y ha]
    exact hy
  rw [hF _ _ hx' hy',hF _ _ hx hy,reflectionPreservesRoundLength a y ha]

def sphereIdentityDiffeomorphism {ι : Type*} [Fintype ι] :
    SphereDiffeomorphism ι where
  f := id
  inv := id
  smoothF := contDiff_id
  smoothInv := contDiff_id
  intoSphere := fun _ h => h
  invIntoSphere := fun _ h => h
  leftInverse := fun _ _ => rfl
  rightInverse := fun _ _ => rfl

theorem sphereIdentityIsometry {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) : MetricIsometry F sphereIdentityDiffeomorphism := by
  intro x y hx hy
  change F.F x (fderiv ℝ id x y)=F.F x y
  rw [fderiv_id]
  rfl

theorem roundMetricHomogeneousActual {ι : Type*} [Fintype ι]
    (F : SphereMetric ι)
    (hF : ∀ x y, OnSphere x → Tangent x y → F.F x y=roundLength y) :
    Homogeneous F := by
  intro x z hx hz
  by_cases he : x=z
  · exact ⟨sphereIdentityDiffeomorphism,sphereIdentityIsometry F,he⟩
  · have hne := sub_ne_zero.mpr he
    exact ⟨roundReflectionDiffeomorphism (x-z) hne,
      roundNormReflectionIsometry F hF (x-z) hne,
      reflectRoundMapSpherePair x z hx hz he⟩

end
end HomogeneousRanders
