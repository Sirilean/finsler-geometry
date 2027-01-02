import HomogeneousRanders.ActualNavigationCentralizer

/-! The support identity determines the actual primal Finsler
ball. The reverse inclusion uses the true Legendre momentum
of a positive-normalized original F-vector, not an assumed
separation axiom. Solving its translated round boundary
equation then gives the original Randers formula. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function

theorem actualRoundCauchySchwarz {ι : Type*} [Fintype ι] (u v : Vec ι) :
    dot u v≤roundLength u*roundLength v := by
  by_cases hu : u=0
  · simp [hu,dot,roundLength]
  by_cases hv : v=0
  · simp [hv,dot,roundLength]
  let r := roundLength u
  let s := roundLength v
  have hr : 0<r := roundLengthPositive u hu
  have hs : 0<s := roundLengthPositive v hv
  let U := r⁻¹ • u
  let V := s⁻¹ • v
  have hU : dot U U=1 := normalizedRoundDirection u hu
  have hV : dot V V=1 := normalizedRoundDirection v hv
  have h : dot U V≤1 := by
    have hh := roundDotSelfNonneg (U-V)
    rw [dotSubLeft,dotSubRight,dotSubRight,hU,hV,dotComm V U] at hh
    linarith
  have hUV : dot U V=r⁻¹*s⁻¹*dot u v := by dsimp [U,V];rw [dotSmulLeft,dotSmulRight];ring
  rw [hUV] at h
  have hmul := mul_le_mul_of_nonneg_left h (mul_nonneg hr.le hs.le)
  have he : (r*s)*(r⁻¹*s⁻¹*dot u v)=dot u v := by field_simp [hr.ne',hs.ne']
  rw [he,mul_one] at hmul
  exact hmul

theorem actualRoundCauchyAbs {ι : Type*} [Fintype ι] (u v : Vec ι) :
    |dot u v|≤roundLength u*roundLength v := by
  have h1 := actualRoundCauchySchwarz u v
  have h2 := actualRoundCauchySchwarz u (-v)
  have hlen : roundLength (-v)=roundLength v := by unfold roundLength;simp [dot]
  rw [hlen,←neg_one_smul ℝ v,dotSmulRight] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

theorem actualRoundLengthSquare {ι : Type*} [Fintype ι] (u : Vec ι) :
    (roundLength u)^2=dot u u := Real.sq_sqrt (roundDotSelfNonneg u)

theorem actualRoundLengthPositiveScale {ι : Type*} [Fintype ι] (u : Vec ι)
    (a : ℝ) (ha : 0≤a) : roundLength (a • u)=a*roundLength u := by
  unfold roundLength
  rw [dotSmulLeft,dotSmulRight]
  rw [show a*(a*dot u u)=a^2*dot u u by ring,Real.sqrt_mul (sq_nonneg a),
    Real.sqrt_sq_eq_abs,abs_of_nonneg ha]

/-- A genuine translated-ball support formula identifies exactly
the unit ball of the original metric on its actual tangent space. -/
theorem actualNavigationUnitBallIff {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x w : Vec ι) (hx : OnSphere x) (hw : Tangent x w)
    (H : ∀ p,Tangent x p→support F.F x p=roundLength p+dot p w)
    (y : Vec ι) (hy : Tangent x y) :
    F.F x y≤1 ↔ roundLength (y-w)≤1 := by
  constructor
  · intro hyF
    let p := y-w
    have hp : Tangent x p := by change dot x (y-w)=0;rw [dotSubRight,show dot x y=0 from hy,show dot x w=0 from hw,sub_zero]
    by_cases hzero : p=0
    · change roundLength p≤1;rw [hzero];simp [roundLength,dot]
    · have h := pairingLeSupport F x p y (supportSetsBounded F x p hx hp hzero p) hy hyF
      rw [H p hp] at h
      have hP : dot p p≤roundLength p := by
        have he : dot p p=dot p y-dot p w := by change dot p (y-w)=_;rw [dotSubRight]
        rw [he];linarith
      rw [←actualRoundLengthSquare] at hP
      change roundLength p≤1
      have hp' : 0<roundLength p := roundLengthPositive p hzero
      nlinarith
  · intro hball
    by_contra! hyF
    have hyne : y≠0 := by intro h;rw [h,F.zero x hx] at hyF;norm_num at hyF
    let r := F.F x y
    have hr : 0<r := lt_trans zero_lt_one hyF
    let z := r⁻¹ • y
    have hz : Tangent x z := tangentScaled x y _ hy
    have hz1 : F.F x z=1 := by dsimp [z,r];rw [F.posHomogeneous x y _ hx hy (inv_pos.mpr hr),inv_mul_cancel₀ hr.ne']
    let p := primalMomentum F x z
    obtain ⟨hp,hpH,hpz⟩ := actualUnitMomentumLegendre F x z hx hz hz1
    have he : r • z=y := by dsimp [z];rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
    have hpy : dot p y=r := by rw [←he,dotSmulRight,hpz,mul_one]
    have hCS := actualRoundCauchySchwarz p (y-w)
    rw [dotSubRight,hpy] at hCS
    have hh : roundLength p*roundLength (y-w)≤roundLength p :=
      mul_le_of_le_one_right (Real.sqrt_nonneg _) hball
    have hNav := H p hp
    rw [hpH] at hNav
    change 1<r at hyF
    linarith

/-- At a nonzero original y, positivity and homogeneity identify
the boundary radial direction. It lies on, not merely inside,
the translated round unit sphere. -/
theorem actualNavigationBoundaryEquation {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x w : Vec ι) (hx : OnSphere x) (hw : Tangent x w)
    (H : ∀ p,Tangent x p→support F.F x p=roundLength p+dot p w)
    (y : Vec ι) (hy : Tangent x y) (hyne : y≠0) :
    dot (y-F.F x y • w) (y-F.F x y • w)=(F.F x y)^2 := by
  let r := F.F x y
  have hr : 0<r := F.positive x y hx hy hyne
  let z := r⁻¹ • y
  have hz : Tangent x z := tangentScaled x y _ hy
  have hz1 : F.F x z=1 := by dsimp [z,r];rw [F.posHomogeneous _ _ _ hx hy (inv_pos.mpr hr),inv_mul_cancel₀ hr.ne']
  have hball := (actualNavigationUnitBallIff F x w hx hw H z hz).1 hz1.le
  let p := primalMomentum F x z
  obtain ⟨hp,hpH,hpz⟩ := actualUnitMomentumLegendre F x z hx hz hz1
  have hpn := actualUnitMomentumNonzero F x z hx hz hz1
  have hpp : 0<roundLength p := roundLengthPositive p hpn
  have hCS := actualRoundCauchySchwarz p (z-w)
  rw [dotSubRight,hpz] at hCS
  have hH := H p hp
  rw [hpH] at hH
  have h1 : 1≤roundLength (z-w) := by
    apply (le_of_mul_le_mul_left ?_ hpp)
    linarith
  have hEq : roundLength (z-w)=1 := le_antisymm hball h1
  have hnorm := actualRoundLengthSquare (z-w)
  rw [hEq] at hnorm
  have he : r • (z-w)=y-r • w := by
    rw [smul_sub];dsimp [z];rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  change dot (y-r • w) (y-r • w)=r^2
  rw [←he,dotSmulLeft,dotSmulRight]
  rw [←hnorm]
  ring

/-- The positive root of the original translated-ball equation
is the true Finsler norm. The strict wind bound excludes the
other root by the actual primal positivity. -/
theorem actualNavigationRandersNorm {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x w : Vec ι) (hx : OnSphere x) (hw : Tangent x w)
    (hwind : dot w w<1)
    (H : ∀ p,Tangent x p→support F.F x p=roundLength p+dot p w)
    (y : Vec ι) (hy : Tangent x y) :
    F.F x y=(Real.sqrt ((1-dot w w)*dot y y+(dot w y)^2)-dot w y)/(1-dot w w) := by
  let lam := 1-dot w w
  have hlam : 0<lam := sub_pos.mpr hwind
  by_cases hyne : y=0
  · rw [hyne,F.zero x hx]
    simp [dot]
  let r := F.F x y
  have hr : 0<r := F.positive x y hx hy hyne
  have hyy := roundDotSelfPositive y hyne
  have hQ := actualNavigationBoundaryEquation F x w hx hw H y hy hyne
  change dot (y-r • w) (y-r • w)=r^2 at hQ
  rw [dotSubLeft,dotSubRight,dotSubRight,dotSmulLeft,dotSmulRight,
    dotSmulLeft,dotSmulRight,dotComm y w] at hQ
  have hquad : lam*r^2+2*dot w y*r-dot y y=0 := by dsimp [lam];nlinarith
  have hdiscr : (lam*r+dot w y)^2=lam*dot y y+(dot w y)^2 := by
    nlinarith [congrArg (fun t=>lam*t) hquad]
  have hpos : 0<lam*r+dot w y := by
    by_contra! h
    have h' : lam*r^2+dot w y*r≤0 := by
      nlinarith [mul_nonpos_of_nonpos_of_nonneg h hr.le]
    have hwy : dot w y≤0 := by nlinarith [mul_pos hlam hr]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hwy hr.le]
  have hroot : Real.sqrt (lam*dot y y+(dot w y)^2)=lam*r+dot w y := by
    rw [←hdiscr,Real.sqrt_sq_eq_abs,abs_of_pos hpos]
  change r=(Real.sqrt (lam*dot y y+(dot w y)^2)-dot w y)/lam
  rw [hroot]
  apply (eq_div_iff hlam.ne').2
  ring

end
end HomogeneousRanders
