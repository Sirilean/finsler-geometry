import HomogeneousRanders.ActualJacobiFourthJet
import HomogeneousRanders.ActualCommonFirstTimeGoal

/-! Every specified actual normal vector at a unit geodesic's
initial point is realized by a true normal Jacobi base variation.
The actual cross-chart curvature action on this field transports
its quadratic curvature value, without a scalar-flag assumption. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set

theorem actualNormalJacobiWithInitialValue {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hAtlas : HasAtlas (ι:=ι) n)
    (γ : ℝ→Vec ι) (hγ : UnitGeodesic n F γ) (w : Vec ι)
    (hw : Tangent (γ 0) w)
    (hN : fibreHessian F.F (γ 0) (deriv γ 0) (deriv γ 0) w=0) :
    ∃ J,NormalJacobi n F γ J ∧ J 0=w := by
  let P := actualUnitFlowFamily F hAtlas
  let z := (γ 0,deriv γ 0)
  have hz : z∈finslerUnitTangentLocus F := hγ.2.1 0
  obtain ⟨hc0,u,hu,hc,hK⟩ := actualBaseUnitCurveSpec F z.1 z.2 w hz.1 hz.2.1 hw hz.2.2
  let J := fun t=>(actualFamilyVariation P z u t).1
  obtain ⟨hJ,hJ0⟩ := actualNormalVariationFromUnitCurve P z u hz
    (actualBaseUnitCurve F z.1 z.2 w) hc0 hc hK (by rwa [hu]) (by rwa [hu])
  have he : (fun t=>(P.flow z t).1)=γ := funext (fun t=>congrArg Prod.fst
    (actualGeodesicIdentifiedWithUnitFlow F hAtlas P γ hγ t))
  rw [he] at hJ
  exact ⟨J,hJ,hJ0.trans hu⟩

theorem actualNormalCurvatureQuadraticChartInvariant {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hAtlas : HasAtlas (ι:=ι) n)
    (γ : ℝ→Vec ι) (hγ : UnitGeodesic n F γ)
    (C D : SphereChart ι n)
    (hC : γ 0∈C.X '' C.U) (hD : γ 0∈D.X '' D.U)
    (w : Vec ι) (hw : Tangent (γ 0) w)
    (hN : fibreHessian F.F (γ 0) (deriv γ 0) (deriv γ 0) w=0) :
    let q := fun t=>C.Y (γ t)
    let Q := fun t=>D.Y (γ t)
    let j := fderiv ℝ C.Y (γ 0) w
    let k := fderiv ℝ D.Y (γ 0) w
    bilinear (gMatrix (chartEnergy F C) (q 0) (deriv q 0))
      (matrixAct (curvatureMatrix (chartEnergy F C) (q 0) (deriv q 0)) j) j=
    bilinear (gMatrix (chartEnergy F D) (Q 0) (deriv Q 0))
      (matrixAct (curvatureMatrix (chartEnergy F D) (Q 0) (deriv Q 0)) k) k := by
  obtain ⟨J,hJ,hJ0⟩ := actualNormalJacobiWithInitialValue F hAtlas γ hγ w hw hN
  let q := fun t=>C.Y (γ t)
  let Q := fun t=>D.Y (γ t)
  let j := fderiv ℝ C.Y (γ 0) w
  let k := fderiv ℝ D.Y (γ 0) w
  let RC := curvatureMatrix (chartEnergy F C) (q 0) (deriv q 0)
  let RD := curvatureMatrix (chartEnergy F D) (Q 0) (deriv Q 0)
  have hR := actualCrossChartJacobiCurvatureAction F C D γ J hγ hJ 0 hC hD
  have hJt := actualCrossChartJacobiVector F C D γ J hJ 0 hC hD
  dsimp only at hR
  rw [hJ0] at hR hJt
  change matrixAct RD k=fderiv ℝ (sphereChartTransition C D) (q 0) (matrixAct RC j) at hR
  change fderiv ℝ (sphereChartTransition C D) (q 0) j=k at hJt
  obtain ⟨hq,_,_,hv⟩ := geodesicChartVelocity F C γ hγ 0 hC
  have hbase : C.X (q 0)=γ 0 := C.rightInverse _ hC
  have hD' : C.X (q 0)∈D.X '' D.U := by rwa [hbase]
  have h1 := actualChartPairAmbientRegistration F C γ hγ 0 hC (matrixAct RC j) j
  have h2 := actualChartPairAmbientRegistration F D γ hγ 0 hD (matrixAct RD k) k
  dsimp only at h1 h2
  have hlift : ∀ u,fderiv ℝ D.X (Q 0) (fderiv ℝ (sphereChartTransition C D) (q 0) u)=fderiv ℝ C.X (q 0) u := by
    intro u
    have h := actualChartTransitionTangentLift C D (q 0) u hq hD'
    change fderiv ℝ D.X (sphereChartTransition C D (q 0)) (fderiv ℝ (sphereChartTransition C D) (q 0) u)=_ at h
    rw [show sphereChartTransition C D (q 0)=Q 0 by unfold sphereChartTransition Q;rw [hbase]] at h
    exact h
  refine h1.trans (Eq.trans ?_ h2.symm)
  rw [hR,←hJt,hlift,hlift]


end
end HomogeneousRanders
