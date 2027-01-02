import HomogeneousRanders.AbstractAtlasIsometryTangent

/-! Genuine isometric transport of the general manifold canonical
spray, from the actual smooth coordinate norm-preservation identity.
The Euler--Lagrange cancellation is the same coordinate proof as
chart covariance, now for an actual atlas isometry. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff BigOperators
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)

theorem abstractIsometryCoordinateEnergy (D : AbstractAtlasIsometry A) (i j : I)
    (q w : Vec (Fin n)) (hq : q∈(A.chart i).target)
    (hj : D.base ((A.chart i).symm q)∈(A.chart j).source) :
    abstractAtlasEnergy A j (abstractIsometryCoordinateMap A D.base i j q)
      (fderiv ℝ (abstractIsometryCoordinateMap A D.base i j) q w)=abstractAtlasEnergy A i q w := by
  have _baseHausdorff : T2Space M := inferInstance
  unfold abstractAtlasEnergy abstractCoordinateEnergy
  rw [D.normPreserving i j q w hq hj]

theorem abstractAtlasIsometryPreservesSpray (D : AbstractAtlasIsometry A) (i j : I)
    (q w : ℝ→Vec (Fin n)) (t : ℝ)
    (hqt : q t∈(A.chart i).target) (hwt : w t≠0)
    (hjt : D.base ((A.chart i).symm (q t))∈(A.chart j).source)
    (hq : HasDerivAt q (w t) t)
    (hw : HasDerivAt w ((-2:ℝ) • spray (abstractAtlasEnergy A i) (q t) (w t)) t) :
    let a := abstractIsometryCoordinateMap A D.base i j
    let Q := fun r=>a (q r)
    let V := fun r=>fderiv ℝ a (q r) (w r)
    HasDerivAt Q (V t) t ∧
      HasDerivAt V ((-2:ℝ) • spray (abstractAtlasEnergy A j) (Q t) (V t)) t := by
  let a := abstractIsometryCoordinateMap A D.base i j
  let Q := fun r=>a (q r)
  let V := fun r=>fderiv ℝ a (q r) (w r)
  let L := abstractAtlasEnergy A i
  let N := abstractAtlasEnergy A j
  have hA := D.smoothF i j (q t) hqt hjt
  have hQt : Q t∈(A.chart j).target := (A.chart j).map_source hjt
  have hVt : V t≠0 := fun h=>hwt (abstractIsometryCoordinateDerivativeInjective A D i j (q t) hqt hjt
    (by simpa [V] using h))
  have hL := abstractAtlasEnergySmooth A i (q t) (w t) hqt hwt
  have hN := abstractAtlasEnergySmooth A j (Q t) (V t) hQt hVt
  have hQ : HasDerivAt Q (V t) t :=
    (hA.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hq
  have hV : DifferentiableAt ℝ V t :=
    (((hA.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).comp t hq.differentiableAt).clm_apply hw.differentiableAt
  let P := fun r=>localMomentum N (Q r) (V r)
  have hP : DifferentiableAt ℝ P t :=
    (localMomentumJointSmooth N (Q t) (V t) hN).differentiableAt (by simp) |>.comp (g:=fun z : Vec (Fin n) × Vec (Fin n) => localMomentum N z.1 z.2) t
      (hQ.differentiableAt.prodMk hV)
  have hEL : ∀ z,HasDerivAt (fun r=>localMomentum L (q r) (w r) z)
      (localBaseDerivative L (q t) (w t) z) t := by
    intro z
    have he : (fun r=>localMomentum L (q r) (w r) z)=
        (fun r=>∑ k,z k*dY L (q r) (w r) k) := by
      funext r
      exact derivativeCoordinateExpansion _ _
    rw [he,show localBaseDerivative L (q t) (w t) z=∑ k,z k*dX L (q t) (w t) k from
      derivativeCoordinateExpansion _ _]
    exact HasDerivAt.fun_sum (u:=Finset.univ) (fun k _=>
      (abstractAtlasEulerLagrange A i q w t hqt hwt hq hw k).const_mul (z k))
  have hoverlap : ∀ᶠ r in nhds t,q r∈(A.chart i).target ∧ D.base ((A.chart i).symm (q r))∈(A.chart j).source :=
    hq.continuousAt.tendsto.eventually (abstractIsometryCoordinateNear A D.base i j (q t) hqt hjt)
  have hPull : ∀ z,(fun r=>P r (fderiv ℝ a (q r) z))=ᶠ[nhds t]
      (fun r=>localMomentum L (q r) (w r) z) := by
    intro z
    filter_upwards [hoverlap,hw.continuousAt.eventually_ne hwt] with r hr hwr
    have hQr : Q r∈(A.chart j).target := (A.chart j).map_source hr.2
    have hVr : V r≠0 := fun h=>hwr (abstractIsometryCoordinateDerivativeInjective A D i j (q r) hr.1 hr.2
      (by simpa [V] using h))
    have hLi := ((abstractAtlasEnergySmooth A i (q r) (w r) hr.1 hwr).comp (w r)
      (by fun_prop : ContDiffAt ℝ ∞ (fun y : Vec (Fin n)=>(q r,y)) (w r))).differentiableAt (by simp)
    have hNj := ((abstractAtlasEnergySmooth A j (Q r) (V r) hQr hVr).comp (V r)
      (by fun_prop : ContDiffAt ℝ ∞ (fun y : Vec (Fin n)=>(Q r,y)) (V r))).differentiableAt (by simp)
    exact (crossChartTangentLiftMomentum L N a (q r) (w r) z hLi hNj
      (Eventually.of_forall (fun y=>abstractIsometryCoordinateEnergy A D i j (q r) y hr.1 hr.2))).symm
  have hBase : ∀ z,localBaseDerivative L (q t) (w t) z=
      localBaseDerivative N (Q t) (V t) (fderiv ℝ a (q t) z)+
        P t (((fderiv ℝ (fderiv ℝ a) (q t)) z) (w t)) := by
    intro z
    have hinv : (fun y=>N (a y) (fderiv ℝ a y (w t)))=ᶠ[nhds (q t)](fun y=>L y (w t)) := by
      filter_upwards [abstractIsometryCoordinateNear A D.base i j (q t) hqt hjt] with y hy
      exact abstractIsometryCoordinateEnergy A D i j y (w t) hy.1 hy.2
    have hmap : ContDiffAt ℝ ∞ (fun y : Vec (Fin n)=>(y,w t)) (q t) := by fun_prop
    exact crossChartTangentLiftBase L N a (q t) (w t) z hA
      ((hL.comp (g:=Function.uncurry L) (q t) hmap).differentiableAt (by simp))
      (hN.differentiableAt (by simp)) hinv
  have hsur : Surjective (fderiv ℝ a (q t)) :=
    (LinearMap.injective_iff_surjective).mp (abstractIsometryCoordinateDerivativeInjective A D i j (q t) hqt hjt)
  have hDp := crossChartELTransformCancellation L N a q w t hA hq P (deriv P t)
    hP.hasDerivAt rfl hEL hPull hBase hsur
  have hpd := hP.hasDerivAt
  rw [hDp] at hpd
  have hSpray := abstractAtlasEulerLagrangeImpliesSpray A j Q V t hQt hVt hQ hV.hasDerivAt hpd
  exact ⟨hQ,by simpa [hSpray] using hV.hasDerivAt⟩

end
end HomogeneousRanders
