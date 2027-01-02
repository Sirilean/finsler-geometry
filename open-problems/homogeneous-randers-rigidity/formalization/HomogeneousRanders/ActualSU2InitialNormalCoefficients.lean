import HomogeneousRanders.ActualSU2FirstScalarZero

/-! The actual initial derivative of each true Killing–Jacobi
field belongs to the same original two-dimensional normal
plane. Convert actual tangent normality into orthogonality
to the true normalized primal covector and use the explicit
oriented round basis. This supplies actual matrix coefficients,
not coefficients chosen independently of the original fields. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

theorem actualNormalToRoundMomentum {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x y V : Vec ι) (hx : OnSphere x)
    (hy : Tangent x y) (hu : F.F x y=1) (hV : Tangent x V)
    (hn : fibreHessian F.F x y y V=0) :
    dot (roundUnitMomentum F x y) V=0 := by
  have hyn : y≠0 := by intro h;rw [h,F.zero _ hx] at hu;norm_num at hu
  unfold roundUnitMomentum
  rw [dotSmulLeft,primalMomentumPairing F x y V hx hV,
    ←energyHessianEulerActual F x y V hx hy hV hyn,hn,mul_zero]

theorem actualSU2NormalInitialSpan (F : SphereMetric (QIndex 1))
    (x y V : Vec (QIndex 1)) (hx : OnSphere x) (hy : Tangent x y)
    (hyu : F.F x y=1) (hV : Tangent x V) (hVn : fibreHessian F.F x y y V=0)
    (n u w : Vec (Fin 3)) (hn : dot n n=1) (hu : dot u u=1) (hw : dot w w=1)
    (huw : dot u w=0) (hor : su2BodyCross u w=n)
    (hN : roundUnitMomentum F x y=su2BodyRightLinear x n) :
    ∃ a b : ℝ, V=a • su2BodyRightLinear x u+b • su2BodyRightLinear x w := by
  obtain ⟨z,hz⟩ := su2RightLinearSurjectiveTangent x V hx hV
  have horth := actualNormalToRoundMomentum F x y V hx hy hyu hV hVn
  rw [hN,←hz,su2RightLinearPairing x hx n z] at horth
  have hzform := su2OrientedPlaneSpan n u w z hn hu hw huw hor horth
  refine ⟨dot u z,dot w z,?_⟩
  rw [←hz,congrArg (su2BodyRightLinear x) hzform,map_add,map_smul,map_smul]

theorem actualSU2InitialKillingDerivativeCoefficients (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (γ : ℝ → Vec (QIndex 1)) (hγ : UnitGeodesic 3 F γ)
    (hγ0 : γ 0=baseX (by decide : 1≤1))
    (n u w : Vec (Fin 3)) (hn : dot n n=1) (hu : dot u u=1) (hw : dot w w=1)
    (huw : dot u w=0) (hnu : dot n u=0) (hnw : dot n w=0)
    (hor : su2BodyCross u w=n)
    (hN0 : roundUnitMomentum F (γ 0) (deriv γ 0)=su2BodyRightLinear (γ 0) n) :
    let J := fun t => su2MovingKilling u (γ t)
    let K := fun t => su2MovingKilling w (γ t)
    let D := actualAmbientCovariant F γ J hγ hAtlas
    let E := actualAmbientCovariant F γ K hγ hAtlas
    ∃ a b c d : ℝ, D 0=a • J 0+c • K 0 ∧ E 0=b • J 0+d • K 0 := by
  let J := fun t => su2MovingKilling u (γ t)
  let K := fun t => su2MovingKilling w (γ t)
  let D := actualAmbientCovariant F γ J hγ hAtlas
  let E := actualAmbientCovariant F γ K hγ hAtlas
  have hJ : NormalJacobi 3 F γ J := actualSU2NormalKilling F hF hAtlas γ hγ hγ0 n u hu hnu hN0
  have hK : NormalJacobi 3 F γ K := actualSU2NormalKilling F hF hAtlas γ hγ hγ0 n w hw hnw hN0
  obtain ⟨hx,hy,hyu⟩ := hγ.2.1 0
  have hDt := actualAmbientCovariantTangent F γ J hγ hJ hAtlas 0
  have hEt := actualAmbientCovariantTangent F γ K hγ hK hAtlas 0
  have hDn := actualAmbientCovariantNormal F γ J hγ hJ hAtlas 0
  have hEn := actualAmbientCovariantNormal F γ K hγ hK hAtlas 0
  obtain ⟨a,c,hD⟩ := actualSU2NormalInitialSpan F (γ 0) (deriv γ 0) (D 0)
    hx hy hyu hDt hDn n u w hn hu hw huw hor hN0
  obtain ⟨b,d,hE⟩ := actualSU2NormalInitialSpan F (γ 0) (deriv γ 0) (E 0)
    hx hy hyu hEt hEn n u w hn hu hw huw hor hN0
  have hj : su2BodyRightLinear (γ 0) u=J 0 := by
    apply (Function.LeftInverse.injective putGetQ1)
    change getQ1 (rightAct (γ 0) (imag3 u))=getQ1 (qIsotropyField _ _ _)
    rw [getQ1RightAction,su2LeftKillingFieldActual,hγ0,getQ1Base,Q4.oneMul,Q4.mulOne]
  have hk : su2BodyRightLinear (γ 0) w=K 0 := by
    apply (Function.LeftInverse.injective putGetQ1)
    change getQ1 (rightAct (γ 0) (imag3 w))=getQ1 (qIsotropyField _ _ _)
    rw [getQ1RightAction,su2LeftKillingFieldActual,hγ0,getQ1Base,Q4.oneMul,Q4.mulOne]
  rw [hj,hk] at hD hE
  exact ⟨a,b,c,d,hD,hE⟩

end
end HomogeneousRanders
