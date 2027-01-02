import HomogeneousRanders.RoundOrthogonalAction
import HomogeneousRanders.ActualUnitMomentum

/-! Constructive transitivity of the round orthogonal centralizer
of a constant-length skew wind. For a nonzero wind J=A/b is an
actual orthogonal complex structure. A scalar complex phase
makes the second vector have vanishing imaginary pairing with
the first; an explicit reflection in the complex line of their
difference then maps the first to the phase-adjusted second.
No abstract transitive-group classification or extra axiom is
used for this concrete navigation family. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators ContDiff
open Function Set

section ComplexReflection
variable {n : ℕ}

theorem complexStructureSkewPairing (J : Vec (Fin n)→ₗ[ℝ]Vec (Fin n))
    (hJ : ∀ u v,dot (J u) (J v)=dot u v) (hJ2 : ∀ u,J (J u)=-u)
    (u v : Vec (Fin n)) : dot (J u) v= -dot u (J v) := by
  have h := hJ u (J v)
  rw [hJ2] at h
  have he : dot (J u) (-v)= -dot (J u) v := by
    rw [←neg_one_smul ℝ v,dotSmulRight];ring
  rw [he] at h
  linarith

theorem complexStructureOrthogonalPair (J : Vec (Fin n)→ₗ[ℝ]Vec (Fin n))
    (hJ : ∀ u v,dot (J u) (J v)=dot u v) (hJ2 : ∀ u,J (J u)=-u)
    (u : Vec (Fin n)) : dot u (J u)=0 := by
  have h := complexStructureSkewPairing J hJ hJ2 u u
  rw [dotComm (J u) u] at h
  linarith

def complexScalarRotation (J : Vec (Fin n)→ₗ[ℝ]Vec (Fin n)) (c s : ℝ) :
    Vec (Fin n)→ₗ[ℝ]Vec (Fin n) :=
  c • LinearMap.id+s • J

theorem complexScalarRotationApply (J : Vec (Fin n)→ₗ[ℝ]Vec (Fin n)) (c s : ℝ)
    (u : Vec (Fin n)) : complexScalarRotation J c s u=c • u+s • J u := rfl

theorem complexScalarRotationCommute (J : Vec (Fin n)→ₗ[ℝ]Vec (Fin n)) (c s : ℝ)
    (u : Vec (Fin n)) : complexScalarRotation J c s (J u)=J (complexScalarRotation J c s u) := by
  rw [complexScalarRotationApply,complexScalarRotationApply,map_add,map_smul,map_smul]

theorem complexScalarRotationInverse (J : Vec (Fin n)→ₗ[ℝ]Vec (Fin n))
    (hJ2 : ∀ u,J (J u)=-u) (c s : ℝ) (hcs : c^2+s^2=1) (u : Vec (Fin n)) :
    complexScalarRotation J c s (complexScalarRotation J c (-s) u)=u := by
  rw [complexScalarRotationApply,complexScalarRotationApply,map_add,map_smul,map_smul,hJ2]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul]
  nlinarith [congrArg (fun r=>r*u i) hcs]

theorem complexScalarRotationDot (J : Vec (Fin n)→ₗ[ℝ]Vec (Fin n))
    (hJ : ∀ u v,dot (J u) (J v)=dot u v) (hJ2 : ∀ u,J (J u)=-u)
    (c s : ℝ) (hcs : c^2+s^2=1) (u v : Vec (Fin n)) :
    dot (complexScalarRotation J c s u) (complexScalarRotation J c s v)=dot u v := by
  rw [complexScalarRotationApply,complexScalarRotationApply,dotAddLeft,dotAddRight,dotAddRight,
    dotSmulLeft,dotSmulRight,dotSmulLeft,dotSmulRight,dotSmulLeft,dotSmulRight,
    dotSmulLeft,dotSmulRight,hJ,complexStructureSkewPairing J hJ hJ2]
  nlinarith [congrArg (fun r=>r*dot u v) hcs]

/-- Real reflection in both axes of a genuine complex line. -/
def complexLineReflection (J : Vec (Fin n)→ₗ[ℝ]Vec (Fin n)) (a : Vec (Fin n)) :
    Vec (Fin n)→ₗ[ℝ]Vec (Fin n) :=
  (roundReflectionLinear a).comp (roundReflectionLinear (J a))

theorem complexLineReflectionFormula (J : Vec (Fin n)→ₗ[ℝ]Vec (Fin n))
    (hJ : ∀ u v,dot (J u) (J v)=dot u v) (hJ2 : ∀ u,J (J u)=-u)
    (a v : Vec (Fin n)) :
    complexLineReflection J a v=
      v-(2*dot a v/dot a a) • a-(2*dot (J a) v/dot a a) • J a := by
  change reflectRound a (reflectRound (J a) v)=_
  unfold reflectRound
  rw [hJ,dotSubRight,dotSmulRight,complexStructureOrthogonalPair J hJ hJ2 a,mul_zero,sub_zero]
  abel

theorem complexLineReflectionCommutes (J : Vec (Fin n)→ₗ[ℝ]Vec (Fin n))
    (hJ : ∀ u v,dot (J u) (J v)=dot u v) (hJ2 : ∀ u,J (J u)=-u)
    (a v : Vec (Fin n)) : complexLineReflection J a (J v)=J (complexLineReflection J a v) := by
  rw [complexLineReflectionFormula J hJ hJ2,complexLineReflectionFormula J hJ hJ2,
    map_sub,map_sub,map_smul,map_smul,hJ,hJ2]
  have he : dot a (J v)=-dot (J a) v := by
    rw [complexStructureSkewPairing J hJ hJ2];ring
  rw [he]
  funext i
  simp only [Pi.sub_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul]
  by_cases h : dot a a=0
  · simp [h]
  · field_simp [h]; ring

theorem complexLineReflectionDot (J : Vec (Fin n)→ₗ[ℝ]Vec (Fin n))
    (hJ : ∀ u v,dot (J u) (J v)=dot u v)
    (a : Vec (Fin n)) (ha : a≠0) (u v : Vec (Fin n)) :
    dot (complexLineReflection J a u) (complexLineReflection J a v)=dot u v := by
  have hJa : J a≠0 := by
    intro h
    have h1 := hJ a a
    rw [h] at h1
    have h0 : dot (0:Vec (Fin n)) 0=0 := by simp [dot]
    rw [h0] at h1
    exact (roundDotSelfPositive a ha).ne' h1.symm
  change dot (reflectRound a (reflectRound (J a) u)) (reflectRound a (reflectRound (J a) v))=_
  rw [reflectRoundPreservesDot a _ _ ha,reflectRoundPreservesDot (J a) _ _ hJa]

theorem complexLineReflectionMapPair (J : Vec (Fin n)→ₗ[ℝ]Vec (Fin n))
    (hJ : ∀ u v,dot (J u) (J v)=dot u v) (hJ2 : ∀ u,J (J u)=-u)
    (x z : Vec (Fin n)) (hx : OnSphere x) (hz : OnSphere z)
    (hJxz : dot (J x) z=0) (hne : x≠z) :
    complexLineReflection J (x-z) x=z := by
  have h : dot (J (x-z)) x=0 := by
    rw [map_sub,dotSubLeft,dotComm (J x) x,complexStructureOrthogonalPair J hJ hJ2,
      complexStructureSkewPairing J hJ hJ2 z x,dotComm z (J x),hJxz]
    ring
  have hr : reflectRound (J (x-z)) x=x := by
    simp only [reflectRound,h];simp -- [reflectRound,h]
  change reflectRound (x-z) (reflectRound (J (x-z)) x)=z
  rw [hr,reflectRoundMapSpherePair x z hx hz hne]

/-- An orthogonal complex structure has a centralizer transitive
on the actual real unit sphere, with an explicit construction. -/
theorem complexOrthogonalCentralizerTransitive
    (J : Vec (Fin n)→ₗ[ℝ]Vec (Fin n))
    (hJ : ∀ u v,dot (J u) (J v)=dot u v) (hJ2 : ∀ u,J (J u)=-u)
    (x z : Vec (Fin n)) (hx : OnSphere x) (hz : OnSphere z) :
    ∃ R : Vec (Fin n)→ₗ[ℝ]Vec (Fin n),
      (∀ u v,dot (R u) (R v)=dot u v) ∧ (∀ u,R (J u)=J (R u)) ∧ R x=z := by
  let α := dot x z
  let β := dot (J x) z
  let r := Real.sqrt (α^2+β^2)
  have hr2 : r^2=α^2+β^2 := Real.sq_sqrt (by positivity)
  have hr : 0≤r := Real.sqrt_nonneg _
  have hphase : ∃ c s : ℝ,c^2+s^2=1 ∧
      dot (J x) (complexScalarRotation J c (-s) z)=0 := by
    by_cases h0 : r=0
    · have hb : β=0 := by rw [h0] at hr2;nlinarith
      refine ⟨1,0,by norm_num,?_⟩
      rw [complexScalarRotationApply]
      simpa [β] using hb
    · let c := α/r
      let s := β/r
      have hcs : c^2+s^2=1 := by dsimp [c,s];field_simp [h0];nlinarith
      refine ⟨c,s,hcs,?_⟩
      rw [complexScalarRotationApply,dotAddRight,dotSmulRight,dotSmulRight,hJ]
      change c*β+(-s)*α=0
      dsimp [c,s]
      field_simp [h0]; ring
  obtain ⟨c,s,hcs,hphase⟩ := hphase
  let w := complexScalarRotation J c (-s) z
  have hw : OnSphere w := by
    change dot w w=1
    rw [complexScalarRotationDot J hJ hJ2 c (-s) (by nlinarith : c^2+(-s)^2=1)]
    exact hz
  let S := complexScalarRotation J c s
  have hS (u v : Vec (Fin n)) : dot (S u) (S v)=dot u v :=
    complexScalarRotationDot J hJ hJ2 c s hcs u v
  have hSc (u : Vec (Fin n)) : S (J u)=J (S u) := complexScalarRotationCommute J c s u
  have hSw : S w=z := complexScalarRotationInverse J hJ2 c s hcs z
  by_cases hxw : x=w
  · exact ⟨S,hS,hSc,hxw ▸ hSw⟩
  · let R := complexLineReflection J (x-w)
    have hR (u v : Vec (Fin n)) : dot (R u) (R v)=dot u v :=
      complexLineReflectionDot J hJ (x-w) (sub_ne_zero.mpr hxw) u v
    have hRc (u : Vec (Fin n)) : R (J u)=J (R u) := complexLineReflectionCommutes J hJ hJ2 (x-w) u
    have hRw : R x=w := complexLineReflectionMapPair J hJ hJ2 x w hx hw hphase hxw
    refine ⟨S.comp R,?_,?_,?_⟩
    · intro u v;change dot (S (R u)) (S (R v))=dot u v;rw [hS,hR]
    · intro u;change S (R (J u))=J (S (R u));rw [hRc,hSc]
    · change S (R x)=z;rw [hRw,hSw]

end ComplexReflection

section MatrixWind
variable {n : ℕ}

def navigationWindLinear (A : Matrix (Fin n) (Fin n) ℝ) : Vec (Fin n)→ₗ[ℝ]Vec (Fin n) where
  toFun := ambientAct A
  map_add' := matrixActAddActual A
  map_smul' := by
    intro r u
    funext i
    simp only [RingHom.id_apply,ambientAct,Pi.smul_apply,smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro j _;ring

theorem navigationWindDotTranspose
    (A : Matrix (Fin n) (Fin n) ℝ) (u v : Vec (Fin n)) :
    dot (ambientAct A u) v=dot u (ambientAct A.transpose v) := by
  unfold dot ambientAct
  simp only [Finset.sum_mul,Finset.mul_sum,Matrix.transpose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  ring

theorem navigationWindSkewPairing (A : Matrix (Fin n) (Fin n) ℝ) (hA : Skew A)
    (u v : Vec (Fin n)) : dot (ambientAct A u) v= -dot u (ambientAct A v) := by
  rw [navigationWindDotTranspose,show A.transpose= -A from hA]
  have he : ambientAct (-A) v= -(ambientAct A v) := by
    funext i
    simp [ambientAct,Finset.sum_neg_distrib]
  rw [he,←neg_one_smul ℝ (ambientAct A v),dotSmulRight]
  ring

theorem navigationWindLengthPairing
    (A : Matrix (Fin n) (Fin n) ℝ) (b : ℝ) (hb : ConstantLength A b)
    (u v : Vec (Fin n)) :
    dot (ambientAct A u) (ambientAct A v)=b^2*dot u v := by
  rw [navigationWindDotTranspose]
  change dot u (matrixAct A.transpose (matrixAct A v))=_
  rw [←matrixActMulActual,show A.transpose*A=(b^2) • (1:Matrix (Fin n) (Fin n) ℝ) from hb,
    matrixActSmulActual,matrixActOne,dotSmulRight]

theorem navigationWindComplexStructure
    (A : Matrix (Fin n) (Fin n) ℝ) (b : ℝ) (hA : Skew A) (hb : ConstantLength A b)
    (hb0 : b≠0) :
    let J := b⁻¹ • navigationWindLinear A
    (∀ u v,dot (J u) (J v)=dot u v) ∧ (∀ u,J (J u)=-u) := by
  let J := b⁻¹ • navigationWindLinear A
  constructor
  · intro u v
    change dot (b⁻¹ • ambientAct A u) (b⁻¹ • ambientAct A v)=_
    rw [dotSmulLeft,dotSmulRight,navigationWindLengthPairing A b hb]
    field_simp [hb0]
  · intro u
    have hAA : A*A=-(b^2) • (1:Matrix (Fin n) (Fin n) ℝ) := by
      have h := hb
      change A.transpose*A=(b^2) • (1:Matrix (Fin n) (Fin n) ℝ) at h
      rw [show A.transpose= -A from hA,neg_mul] at h
      have h' := congrArg Neg.neg h
      simpa [neg_smul] using h'
    change b⁻¹ • (navigationWindLinear A (b⁻¹ • ambientAct A u))=-u
    rw [map_smul,smul_smul]
    change (b⁻¹*b⁻¹) • matrixAct A (matrixAct A u)=-u
    rw [←matrixActMulActual,hAA,matrixActSmulActual,matrixActOne,smul_smul]
    have hc : b⁻¹*b⁻¹*-(b^2) = -1 := by field_simp [hb0]
    rw [hc,neg_one_smul]

/-- For zero length the wind is literally zero; for nonzero length
the actual complex structure gives the desired centralizer. -/
theorem actualNavigationOrthogonalCentralizerTransitive
    (A : Matrix (Fin n) (Fin n) ℝ) (b : ℝ) (hA : Skew A) (hb : ConstantLength A b)
    (x z : Vec (Fin n)) (hx : OnSphere x) (hz : OnSphere z) :
    ∃ R : Vec (Fin n)→ₗ[ℝ]Vec (Fin n),
      (∀ u v,dot (R u) (R v)=dot u v) ∧
      (∀ u,R (ambientAct A u)=ambientAct A (R u)) ∧ R x=z := by
  by_cases hb0 : b=0
  · have hzero (u : Vec (Fin n)) : ambientAct A u=0 := by
      have h := navigationWindLengthPairing A b hb u u
      rw [hb0] at h
      simp only [zero_pow (by norm_num : 2≠0),zero_mul] at h
      by_contra hn
      exact (roundDotSelfPositive _ hn).ne' h
    by_cases h : x=z
    · exact ⟨LinearMap.id,by simp,by simp,h⟩
    · let R := roundReflectionLinear (x-z)
      exact ⟨R,(fun u v=>reflectRoundPreservesDot (x-z) u v (sub_ne_zero.mpr h)),
        (fun u=>by rw [hzero u,hzero (R u),map_zero]),reflectRoundMapSpherePair x z hx hz h⟩
  · let J := b⁻¹ • navigationWindLinear A
    obtain ⟨hJ,hJ2⟩ := navigationWindComplexStructure A b hA hb hb0
    obtain ⟨R,hR,hRc,hRx⟩ := complexOrthogonalCentralizerTransitive J hJ hJ2 x z hx hz
    refine ⟨R,hR,?_,hRx⟩
    intro u
    have h : ∀ y,ambientAct A y=b • J y := by
      intro y;change ambientAct A y=b • (b⁻¹ • ambientAct A y)
      rw [smul_smul,mul_inv_cancel₀ hb0,one_smul]
    rw [h u,h (R u),map_smul,hRc]

/-- Construct an actual sphere diffeomorphism from a dot-preserving
real linear map by its finite-dimensional inverse. -/
def navigationLinearDiffeomorphism
    (R : Vec (Fin n)→ₗ[ℝ]Vec (Fin n))
    (hR : ∀ u v,dot (R u) (R v)=dot u v) : SphereDiffeomorphism (Fin n) := by
  have hi : Injective R := by
    intro u v huv
    have h : R (u-v)=0 := by rw [map_sub,huv,sub_self]
    have h' := hR (u-v) (u-v)
    rw [h] at h'
    have h0 : dot (0:Vec (Fin n)) 0=0 := by simp [dot]
    rw [h0] at h'
    by_contra hne
    exact (roundDotSelfPositive (u-v) (sub_ne_zero.mpr hne)).ne' h'.symm
  let e := (LinearEquiv.ofBijective R ⟨hi,(LinearMap.injective_iff_surjective.mp hi)⟩).toContinuousLinearEquiv
  refine {
    f:=e,inv:=e.symm,smoothF:=e.contDiff,smoothInv:=e.symm.contDiff
    intoSphere:=?_,invIntoSphere:=?_,leftInverse:=fun _ _=>e.symm_apply_apply _
    rightInverse:=fun _ _=>e.apply_symm_apply _ }
  · intro u hu
    change dot (R u) (R u)=1
    rwa [hR]
  · intro u hu
    change dot (e.symm u) (e.symm u)=1
    rw [←hR (e.symm u) (e.symm u)]
    change dot (e (e.symm u)) (e (e.symm u))=1
    rwa [e.apply_symm_apply]


theorem navigationLinearDotInjective
    (R : Vec (Fin n)→ₗ[ℝ]Vec (Fin n))
    (hR : ∀ u v,dot (R u) (R v)=dot u v) : Injective R := by
  intro u v huv
  have h : R (u-v)=0 := by rw [map_sub,huv,sub_self]
  have h' := hR (u-v) (u-v)
  rw [h] at h'
  have h0 : dot (0:Vec (Fin n)) 0=0 := by simp [dot]
  rw [h0] at h'
  by_contra hne
  exact (roundDotSelfPositive (u-v) (sub_ne_zero.mpr hne)).ne' h'.symm

theorem actualNavigationSupportLinearInvariant
    (F : SphereMetric (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ)
    (hNav : NavigationSupport F.F A)
    (R : Vec (Fin n)→ₗ[ℝ]Vec (Fin n)) (hR : ∀ u v,dot (R u) (R v)=dot u v)
    (hRc : ∀ u,R (ambientAct A u)=ambientAct A (R u))
    (x p : Vec (Fin n)) (hx : OnSphere x) (hp : Tangent x p) :
    support F.F (R x) (R p)=support F.F x p := by
  have hx' : OnSphere (R x) := by change dot (R x) (R x)=1;rwa [hR]
  have hp' : Tangent (R x) (R p) := by change dot (R x) (R p)=0;rwa [hR]
  rw [hNav (R x) (R p) hx' hp',hNav x p hx hp]
  have hlen : roundLength (R p)=roundLength p := by unfold roundLength;rw [hR]
  rw [hlen,←hRc,hR]

/-- A genuine support identity forces the original primal norm
to be preserved: use the actual unit Legendre maximizers in both
directions, never assume the candidate metric was Randers. -/
theorem actualNavigationNormLinearInvariant
    (F : SphereMetric (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ)
    (hNav : NavigationSupport F.F A)
    (R : Vec (Fin n)→ₗ[ℝ]Vec (Fin n)) (hR : ∀ u v,dot (R u) (R v)=dot u v)
    (hRc : ∀ u,R (ambientAct A u)=ambientAct A (R u))
    (x y : Vec (Fin n)) (hx : OnSphere x) (hy : Tangent x y) :
    F.F (R x) (R y)=F.F x y := by
  have hi := navigationLinearDotInjective R hR
  have hs := LinearMap.injective_iff_surjective.mp hi
  have hx' : OnSphere (R x) := by change dot (R x) (R x)=1;rwa [hR]
  have hy' : Tangent (R x) (R y) := by change dot (R x) (R y)=0;rwa [hR]
  by_cases hzero : y=0
  · rw [hzero,map_zero,F.zero _ hx',F.zero _ hx]
  have hyne : R y≠0 := fun h=>hzero (hi (h.trans (map_zero R).symm))
  let r := F.F x y
  have hr : 0<r := F.positive x y hx hy hzero
  let u := r⁻¹ • y
  have hu : Tangent x u := tangentScaled x y _ hy
  have hu1 : F.F x u=1 := by dsimp [u,r];rw [F.posHomogeneous x y _ hx hy (inv_pos.mpr hr),inv_mul_cancel₀ hr.ne']
  let p := primalMomentum F x u
  obtain ⟨hp,hpH,hpu⟩ := actualUnitMomentumLegendre F x u hx hu hu1
  have hpn : p≠0 := actualUnitMomentumNonzero F x u hx hu hu1
  have hRp : R p≠0 := fun he=>hpn (hi (he.trans (map_zero R).symm))
  have hRpT : Tangent (R x) (R p) := by change dot (R x) (R p)=0;rwa [hR]
  have hRpH : support F.F (R x) (R p)=1 := by
    rw [actualNavigationSupportLinearInvariant F A hNav R hR hRc x p hx hp,hpH]
  have hpy : dot p y=r := by
    have he : r • u=y := by dsimp [u];rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
    rw [←he,dotSmulRight,hpu,mul_one]
  have hfirst := primalSupportPairingBound F (R x) (R p) (R y) hx' hRpT hRp hy'
  rw [hR,hpy,hRpH,one_mul] at hfirst
  let s := F.F (R x) (R y)
  have hs0 : 0<s := F.positive (R x) (R y) hx' hy' hyne
  let v := s⁻¹ • R y
  have hv : Tangent (R x) v := tangentScaled (R x) (R y) _ hy'
  have hv1 : F.F (R x) v=1 := by dsimp [v,s];rw [F.posHomogeneous _ _ _ hx' hy' (inv_pos.mpr hs0),inv_mul_cancel₀ hs0.ne']
  let q := primalMomentum F (R x) v
  obtain ⟨hq,hqH,hqv⟩ := actualUnitMomentumLegendre F (R x) v hx' hv hv1
  have hqn : q≠0 := actualUnitMomentumNonzero F (R x) v hx' hv hv1
  obtain ⟨w,hw⟩ := hs q
  have hwt : Tangent x w := by change dot x w=0;rw [←hR x w,hw];exact hq
  have hwn : w≠0 := by intro h;apply hqn;rw [←hw,h,map_zero]
  have hwH : support F.F x w=1 := by
    rw [←actualNavigationSupportLinearInvariant F A hNav R hR hRc x w hx hwt,hw,hqH]
  have hwy : dot w y=s := by
    have he : s • v=R y := by dsimp [v];rw [smul_smul,mul_inv_cancel₀ hs0.ne',one_smul]
    rw [←hR w y,hw,←he,dotSmulRight,hqv,mul_one]
  have hsecond := primalSupportPairingBound F x w y hx hwt hwn hy
  rw [hwy,hwH,one_mul] at hsecond
  exact le_antisymm hsecond hfirst

theorem actualNavigationLinearIsometry
    (F : SphereMetric (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ)
    (hNav : NavigationSupport F.F A)
    (R : Vec (Fin n)→ₗ[ℝ]Vec (Fin n)) (hR : ∀ u v,dot (R u) (R v)=dot u v)
    (hRc : ∀ u,R (ambientAct A u)=ambientAct A (R u)) :
    MetricIsometry F (navigationLinearDiffeomorphism R hR) := by
  intro x y hx hy
  have hD : fderiv ℝ (navigationLinearDiffeomorphism R hR).f x y=R y := by
    change fderiv ℝ R.toContinuousLinearMap x y=R y
    rw [ContinuousLinearMap.fderiv]
    rfl
  rw [hD]
  exact actualNavigationNormLinearInvariant F A hNav R hR hRc x y hx hy

/-- The homogeneous half of the original navigation converse is
now an actual theorem about the original Norm and every sphere
point, including both zero and nonzero wind. -/
theorem actualNavigationHomogeneous
    (F : SphereMetric (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ) (b : ℝ)
    (hA : Skew A) (hb : ConstantLength A b) (hNav : NavigationSupport F.F A) :
    Homogeneous F := by
  intro x z hx hz
  obtain ⟨R,hR,hRc,hxz⟩ := actualNavigationOrthogonalCentralizerTransitive A b hA hb x z hx hz
  exact ⟨navigationLinearDiffeomorphism R hR,
    actualNavigationLinearIsometry F A hNav R hR hRc,hxz⟩

end MatrixWind

end
end HomogeneousRanders
