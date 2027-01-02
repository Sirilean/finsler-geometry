import HomogeneousRanders.AbstractAtlasIsometrySpray
import HomogeneousRanders.AbstractAtlasGram

/-! Isometry preserves the actual Hessian pair, by differentiating
the original norm-energy equality twice in the true fibre. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)

theorem abstractIsometryGramTransition (ψ : AbstractAtlasIsometry A) (i j : I) (q v a b : Vec (Fin n))
    (hq : q∈(A.chart i).target) (hj : ψ.base ((A.chart i).symm q)∈(A.chart j).source) (hv : v≠0) :
    let T := abstractIsometryCoordinateMap A ψ.base i j
    let D := fderiv ℝ T q
    bilinear (gMatrix (abstractAtlasEnergy A j) (T q) (D v)) (D a) (D b)=
      bilinear (gMatrix (abstractAtlasEnergy A i) q v) a b := by
  let T := abstractIsometryCoordinateMap A ψ.base i j
  let D := fderiv ℝ T q
  let L := abstractAtlasEnergy A i
  let N := abstractAtlasEnergy A j
  have hQ : T q∈(A.chart j).target := (A.chart j).map_source hj
  have hD : Function.Injective D := abstractIsometryCoordinateDerivativeInjective A ψ i j q hq hj
  have hDv : D v≠0 := fun h=>hv (hD (by rw [h,map_zero]))
  have h1 := abstractAtlasMomentumVelocityDerivative A i q v a b hq hv
  have h2 := abstractAtlasMomentumVelocityDerivative A j (T q) (D v) (D a) (D b) hQ hDv
  have he : (fun s : ℝ=>localMomentum N (T q) (D v+s • D b) (D a))=ᶠ[nhds 0]
      (fun s=>localMomentum L q (v+s • b) a) := by
    let w := fun s : ℝ=>v+s • b
    have hw0 : w 0≠0 := by simpa [w] using hv
    have hwc : Continuous w := by unfold w;fun_prop
    filter_upwards [hwc.continuousAt.eventually_ne hw0] with s hs
    have hws : w s≠0 := hs
    have hDws : D (w s)≠0 := fun h=>hws (hD (by rw [h,map_zero]))
    have hL := ((abstractAtlasEnergySmooth A i q (w s) hq hws).comp (w s)
      (by fun_prop : ContDiffAt ℝ ∞ (fun z : Vec (Fin n)=>(q,z)) (w s))).differentiableAt (by simp)
    have hN := ((abstractAtlasEnergySmooth A j (T q) (D (w s)) hQ hDws).comp (D (w s))
      (by fun_prop : ContDiffAt ℝ ∞ (fun z : Vec (Fin n)=>(T q,z)) (D (w s)))).differentiableAt (by simp)
    have h := crossChartTangentLiftMomentum L N T q (w s) a hL hN
      (Eventually.of_forall (fun z=>abstractIsometryCoordinateEnergy A ψ i j q z hq hj))
    simpa [w,map_add,map_smul,D] using h.symm
  exact (h2.congr_of_eventuallyEq he.symm).unique h1

end
end HomogeneousRanders
