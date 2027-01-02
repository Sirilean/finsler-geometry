import HomogeneousRanders.ActualGlobalScalarCurvature

/-! The actual covariant derivative along a geodesic can be
represented in the common ambient vector space. Its definition
chooses an actual chart at each time, but the overlap identity
proves that the ambient value does not depend on that choice. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

def chartAmbientCovariant {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (γ J : ℝ → Vec ι) (t : ℝ) : Vec ι :=
  let q := fun r => C.Y (γ r)
  let j := fun r => fderiv ℝ C.Y (γ r) (J r)
  fderiv ℝ C.X (q t) (coordinateCovariantAt (chartEnergy F C) q (deriv q) j t)

theorem actualChartAmbientCovariantEq {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C D : SphereChart ι n) (γ J : ℝ → Vec ι)
    (hγ : UnitGeodesic n F γ) (hJ : NormalJacobi n F γ J)
    (t : ℝ) (hC : γ t∈C.X '' C.U) (hD : γ t∈D.X '' D.U) :
    chartAmbientCovariant F C γ J t=chartAmbientCovariant F D γ J t := by
  let q := fun r => C.Y (γ r)
  let Q := fun r => D.Y (γ r)
  let j := fun r => fderiv ℝ C.Y (γ r) (J r)
  let k := fun r => fderiv ℝ D.Y (γ r) (J r)
  have hqt : q t∈C.U := chartInverseInDomain C _ hC
  have hbase : C.X (q t)=γ t := C.rightInverse _ hC
  have hD' : C.X (q t)∈D.X '' D.U := by rwa [hbase]
  have hQ : sphereChartTransition C D (q t)=Q t := by
    unfold sphereChartTransition q Q
    rw [C.rightInverse _ hC]
  unfold chartAmbientCovariant
  dsimp only
  rw [actualChartCovariantYRegistration F C D γ J hγ hJ t hC hD]
  have he := actualChartTransitionTangentLift C D (q t)
    (coordinateCovariantAt (chartEnergy F C) q (deriv q) j t) hqt hD'
  dsimp only at he
  rw [hQ] at he
  exact he.symm

def actualAmbientCovariant {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (γ J : ℝ → Vec ι) (hγ : UnitGeodesic n F γ)
    (hAtlas : HasAtlas (ι:=ι) n) (t : ℝ) : Vec ι :=
  chartAmbientCovariant F (actualCurveChosenChart hAtlas γ (fun r => (hγ.2.1 r).1) t) γ J t

theorem actualAmbientCovariantRegistration {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (γ J : ℝ → Vec ι)
    (hγ : UnitGeodesic n F γ) (hJ : NormalJacobi n F γ J)
    (hAtlas : HasAtlas (ι:=ι) n) (t : ℝ) (ht : γ t∈C.X '' C.U) :
    actualAmbientCovariant F γ J hγ hAtlas t=chartAmbientCovariant F C γ J t := by
  unfold actualAmbientCovariant
  exact actualChartAmbientCovariantEq F _ C γ J hγ hJ t
    (actualCurveChosenChartMember hAtlas γ _ t) ht

theorem actualAmbientCovariantTangent {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (γ J : ℝ → Vec ι)
    (hγ : UnitGeodesic n F γ) (hJ : NormalJacobi n F γ J)
    (hAtlas : HasAtlas (ι:=ι) n) (t : ℝ) :
    Tangent (γ t) (actualAmbientCovariant F γ J hγ hAtlas t) := by
  let C := actualCurveChosenChart hAtlas γ (fun r => (hγ.2.1 r).1) t
  have ht := actualCurveChosenChartMember hAtlas γ (fun r => (hγ.2.1 r).1) t
  rw [actualAmbientCovariantRegistration F C γ J hγ hJ hAtlas t ht]
  unfold chartAmbientCovariant
  rw [←C.rightInverse _ ht]
  exact C.tangentImage _ (chartInverseInDomain C _ ht) _

end
end HomogeneousRanders
