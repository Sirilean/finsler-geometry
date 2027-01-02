import HomogeneousRanders.ActualConstantJacobiNorm

/-! For constant flag curvature one, the actual mixed phase first
zero is exactly π by the intrinsic normal Jacobi norm formula.
This determines c=1 on every interior quaternionic momentum. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

theorem constantFlagToScalar {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (κ : ℝ) (hK : ConstantFlag n F κ) :
    ScalarFlag n F := ⟨hK.1,fun C q v hq hv => ⟨κ,hK.2 C q v hq hv⟩⟩

theorem actualNormalJacobiInitialPositive {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (γ J : ℝ → Vec ι)
    (hγ : UnitGeodesic n F γ) (hJ : NormalJacobi n F γ J)
    (hAtlas : HasAtlas (ι:=ι) n) (hJ0 : J 0=0) (hJd : deriv J 0≠0) :
    0<fibreHessian F.F (γ 0) (deriv γ 0) (deriv J 0) (deriv J 0) := by
  obtain ⟨C,q,hq,hX⟩ := hAtlas _ (hγ.2.1 0).1
  have ht : γ 0∈C.X '' C.U := ⟨q,hq,hX⟩
  let Q := fun t => C.Y (γ t)
  let j := fun t => fderiv ℝ C.Y (γ t) (J t)
  obtain ⟨hQ,_,hv,hvn⟩ := geodesicChartVelocity F C γ hγ 0 ht
  have hJtan : Tangent (γ 0) (deriv J 0) := by
    rw [←C.rightInverse (γ 0) ht,←chartJacobiInitialDerivativeLift F C γ J hγ hJ hJ0 ht]
    exact C.tangentImage (Q 0) hQ (deriv j 0)
  have hvne : deriv γ 0≠0 := by
    intro h
    have hu := (hγ.2.1 0).2.2
    rw [h,F.zero _ (hγ.2.1 0).1] at hu
    norm_num at hu
  exact F.strongConvex _ _ _ (hγ.2.1 0).1 (hγ.2.1 0).2.1 hvne hJtan hJd

theorem actualNormalJacobiZeroAtPi {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (γ J : ℝ → Vec ι)
    (hγ : UnitGeodesic n F γ) (hJ : NormalJacobi n F γ J)
    (hK : ConstantFlag n F 1) (hJ0 : J 0=0) :
    J Real.pi=0 := by
  have hnorm := actualConstantJacobiNormSinSquare F γ J hγ hJ hK hJ0 Real.pi
  rw [Real.sin_pi,zero_pow (by norm_num),zero_mul] at hnorm
  by_contra hne
  obtain ⟨hx,hy,hu⟩ := hγ.2.1 Real.pi
  have hyv : deriv γ Real.pi≠0 := by
    intro h
    rw [h,F.zero _ hx] at hu
    norm_num at hu
  exact (ne_of_gt (F.strongConvex _ _ _ hx hy hyv (hJ.2.1 Real.pi).1 hne)) hnorm

theorem actualNormalJacobiNoZeroBeforePi {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (γ J : ℝ → Vec ι)
    (hγ : UnitGeodesic n F γ) (hJ : NormalJacobi n F γ J)
    (hK : ConstantFlag n F 1) (hJ0 : J 0=0) (hJd : deriv J 0≠0)
    (t : ℝ) (ht : 0<t) (htπ : t<Real.pi) : J t≠0 := by
  intro hzero
  have hnorm := actualConstantJacobiNormSinSquare F γ J hγ hJ hK hJ0 t
  rw [hzero] at hnorm
  have hp := actualNormalJacobiInitialPositive F γ J hγ hJ hK.1 hJ0 hJd
  have hsin := Real.sin_pos_of_pos_of_lt_pi ht htπ
  have hpos := mul_pos (pow_pos hsin 2) hp
  exact (ne_of_gt hpos) (by simpa [fibreHessian] using hnorm.symm)

theorem actualConstantMixedSpeedOne {k : ℕ}
    (hk : 2≤k) (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (hK : ConstantFlag (4*k-1) F 1)
    (V : Vec (Fin 3)) (hV : dot V V<1) :
    phiC hk F V=1 := by
  let x := baseX (by omega : 1≤k)
  let e := baseE hk
  let v := imag3 V
  let n := mixedRepresentative hk v
  have hx : OnSphere x := quaternionicBaseXUnit _
  have hn1 : dot n n=1 := mixedRepresentativeUnit hk v (by rw [imag3Norm]; exact hV.le)
  have hnne : n≠0 := by intro h; rw [h] at hn1; simp [dot] at hn1
  have hv : Q4.Imaginary v := imag3Imaginary V
  have hvn : Q4.sqNorm v<1 := by rwa [imag3Norm]
  have hNv : qHerm (fromReal x) (fromReal n)=v := mixedRepresentativeMoment hk v
  have hn : Tangent x n := by
    change dot x n=0
    rw [←qHermRealPart,hNv]
    exact hv
  have hxe : qHerm (fromReal x) (fromReal e)=Q4.zero := qBasisOrthogonal hk
  have he : dot e e=1 := qBasisEUnit hk
  have hm : QuaternionicMixedParameters x n e v := ⟨hx,hn,hn1,hNv.symm,hv,hvn,hxe,he,rfl⟩
  obtain ⟨y,hyT,hy1,hmax⟩ := actualSupportMax F x n hx hn hnne
  have hds := (actualAmbientSupportSmooth F x n hx hn hnne).differentiableAt (by simp)
  have hy : DualVelocity F x n y := ⟨hyT,hy1,fun u hu =>
    (supportDifferentialAtActualMax F x n y hx hn hnne hyT hy1.le hmax hds u).trans (dotSwapActual u y)⟩
  obtain ⟨γ,hγ,hγ0,hγd⟩ := actualGlobalUnitGeodesic F hK.1 x y hx hyT hy1
  let ξ : Q4 := ⟨0,1,0,0⟩
  have hξ : Q4.Imaginary ξ := rfl
  have hξ1 : Q4.sqNorm ξ=1 := by norm_num [ξ,Q4.sqNorm,Q4.ip]
  let J := fun r => qIsotropyField (fromReal e) ξ (γ r)
  let c := phiC hk F (imagCoordinates v)
  obtain ⟨hc,hJ,hJ0,hJd,hzero,hnon⟩ := actualMixedIsotropyFirstZero hk F hF
    (constantFlagToScalar F 1 hK) γ x n e y v ξ hγ hm hy hγ0 hγd hξ hξ1
  have hπ := actualNormalJacobiZeroAtPi F γ J hγ hJ hK hJ0
  have hlt : 0<Real.pi/c := div_pos Real.pi_pos hc
  have heq : Real.pi/c=Real.pi := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hbefore|hafter
    · exact actualNormalJacobiNoZeroBeforePi F γ J hγ hJ hK hJ0 hJd _ hlt hbefore hzero
    · exact hnon Real.pi Real.pi_pos hafter hπ
  have hc1 : c=1 := unitCurvaturePhaseSpeed c hc heq
  have hVeq : imagCoordinates v=V := by
    funext i
    fin_cases i <;> simp [v,imag3,imagCoordinates]
  change phiC hk F (imagCoordinates v)=1 at hc1
  rwa [hVeq] at hc1

end
end HomogeneousRanders
