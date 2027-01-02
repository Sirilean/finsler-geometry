import HomogeneousRanders.AbstractNormalJacobiChart

/-! The fundamental tensor of a genuine general Finsler atlas
transforms by the actual chart derivative. This follows by
differentiating the true fibre momentum transformation, so the
global Gram function is independent of selected coordinates. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff BigOperators
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)

theorem abstractAtlasMomentumVelocityDerivative (i : I) (q v a b : Vec (Fin n))
    (hq : q∈(A.chart i).target) (hv : v≠0) :
    HasDerivAt (fun s : ℝ=>localMomentum (abstractAtlasEnergy A i) q (v+s • b) a)
      (bilinear (gMatrix (abstractAtlasEnergy A i) q v) a b) 0 := by
  have _baseHausdorff : T2Space M := inferInstance
  let L := abstractAtlasEnergy A i
  have hL := abstractAtlasEnergySmooth A i q v hq hv
  have hline := affineHasDerivAt v b 0
  have hD : ∀ k,HasDerivAt (fun s : ℝ=>dY L q (v+s • b) k)
      (∑ j,gMatrix L q v k j*b j) 0 := by
    intro k
    have hs := localSmoothPartialY L q v hL k
    have hmap : ContDiffAt ℝ ∞ (fun w : Vec (Fin n)=>(q,w)) v := by fun_prop
    have hd := ((hs.comp v hmap).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hline (by simp)
    rw [derivativeCoordinateExpansion] at hd
    simpa [gMatrix,mul_comm] using hd
  have he : (fun s : ℝ=>localMomentum L q (v+s • b) a)=
      (fun s=>∑ k,a k*dY L q (v+s • b) k) := by
    funext s;exact derivativeCoordinateExpansion _ _
  rw [he]
  have h := HasDerivAt.fun_sum (u:=Finset.univ) (fun k _=>(hD k).const_mul (a k))
  convert h using 1
  unfold bilinear
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem abstractAtlasGramTransition (i j : I) (q v a b : Vec (Fin n))
    (hq : q∈(A.chart i).target) (hj : (A.chart i).symm q∈(A.chart j).source) (hv : v≠0) :
    let T := abstractChartTransition A i j
    let D := fderiv ℝ T q
    bilinear (gMatrix (abstractAtlasEnergy A j) (T q) (D v)) (D a) (D b)=
      bilinear (gMatrix (abstractAtlasEnergy A i) q v) a b := by
  let T := abstractChartTransition A i j
  let D := fderiv ℝ T q
  let L := abstractAtlasEnergy A i
  let N := abstractAtlasEnergy A j
  have hQ : T q∈(A.chart j).target := abstractChartTransitionTarget A i j q hj
  have hD : Injective D := abstractChartTransitionDerivativeInjective A i j q hq hj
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
      (Eventually.of_forall (fun z=>abstractChartTransitionEnergy A i j q z hq hj))
    simpa [w,map_add,map_smul,D] using h.symm
  exact (h2.congr_of_eventuallyEq he.symm).unique h1

theorem abstractTangentCoordinateTransition (z : AbstractManifoldTangent A)
    (i j : I)
    (hi : abstractTangentBase A z∈(A.chart i).source)
    (hj : abstractTangentBase A z∈(A.chart j).source) :
    abstractTangentCoordinateVelocity A j z=
      fderiv ℝ (abstractChartTransition A i j) (A.chart i (abstractTangentBase A z))
        (abstractTangentCoordinateVelocity A i z) := by
  have _baseHausdorff : T2Space M := inferInstance
  let w := abstractTangentRepresentative A z
  have hw := abstractTangentRepresentativeEq A z
  rw [←hw] at hi hj
  change abstractLocalStateBase A w∈(A.chart i).source at hi
  change abstractLocalStateBase A w∈(A.chart j).source at hj
  have he : abstractChartTransition A w.1 i w.2.1.val=A.chart i (abstractTangentBase A z) := by
    rw [←hw];rfl
  unfold abstractTangentCoordinateVelocity
  rw [←he]
  exact (abstractChartTransitionDerivativeComp A w.1 i j w.2.1.val w.2.1.property hi hj w.2.2).symm

def abstractAtlasChartGram (i : I) (y : AbstractManifoldUnitState A)
    (u w : AbstractManifoldTangent A) : ℝ :=
  bilinear (gMatrix (abstractAtlasEnergy A i)
    (abstractStatePosition A i y) (abstractStateVelocity A i y))
    (abstractTangentCoordinateVelocity A i u) (abstractTangentCoordinateVelocity A i w)

theorem abstractAtlasChartGramIndependent (i j : I) (y : AbstractManifoldUnitState A)
    (u w : AbstractManifoldTangent A)
    (hu : abstractTangentBase A u=abstractUnitStateBase A y)
    (hw : abstractTangentBase A w=abstractUnitStateBase A y)
    (hi : abstractUnitStateBase A y∈(A.chart i).source)
    (hj : abstractUnitStateBase A y∈(A.chart j).source) :
    abstractAtlasChartGram A j y u w=abstractAtlasChartGram A i y u w := by
  have hQ : abstractStatePosition A i y∈(A.chart i).target := (A.chart i).map_source hi
  have hb : (A.chart i).symm (abstractStatePosition A i y)=abstractUnitStateBase A y :=
    (A.chart i).left_inv hi
  have hV := (abstractUnitStateSlit A i y hi).2
  unfold abstractAtlasChartGram
  have hpos : abstractStatePosition A j y=abstractChartTransition A i j (abstractStatePosition A i y) := by
    change A.chart j (abstractUnitStateBase A y)=A.chart j ((A.chart i).symm (abstractStatePosition A i y))
    rw [hb]
  have hvel := abstractTangentCoordinateTransition A y.val i j hi hj
  have hu' := abstractTangentCoordinateTransition A u i j (hu.symm ▸ hi) (hu.symm ▸ hj)
  have hw' := abstractTangentCoordinateTransition A w i j (hw.symm ▸ hi) (hw.symm ▸ hj)
  change abstractStateVelocity A j y=fderiv ℝ (abstractChartTransition A i j)
    (abstractStatePosition A i y) (abstractStateVelocity A i y) at hvel
  rw [hu] at hu'
  rw [hw] at hw'
  rw [hpos,hvel,hu',hw']
  exact abstractAtlasGramTransition A i j _ _ _ _ hQ (by rw [hb];exact hj) hV

def abstractAtlasGram (y : AbstractManifoldUnitState A)
    (u w : AbstractManifoldTangent A) : ℝ :=
  let i := Classical.choose (A.cover (abstractUnitStateBase A y))
  abstractAtlasChartGram A i y u w

theorem abstractAtlasGramInChart (i : I) (y : AbstractManifoldUnitState A)
    (u w : AbstractManifoldTangent A)
    (hu : abstractTangentBase A u=abstractUnitStateBase A y)
    (hw : abstractTangentBase A w=abstractUnitStateBase A y)
    (hi : abstractUnitStateBase A y∈(A.chart i).source) :
    abstractAtlasGram A y u w=abstractAtlasChartGram A i y u w :=
  abstractAtlasChartGramIndependent A i _ y u w hu hw hi
    (Classical.choose_spec (A.cover (abstractUnitStateBase A y)))

end
end HomogeneousRanders
