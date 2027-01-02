import HomogeneousRanders.AbstractCanonicalSpray

/-! Actual chart covariance of the general Finsler canonical spray.
The change of charts is the derivative-compatible transition of
the actual atlas. The Euler--Lagrange cancellation proves the
transformed spray, without adding covariance as a metric field. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff BigOperators
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)

theorem abstractChartTransitionDerivativeInjective (i j : I) (q : Vec (Fin n))
    (hq : q∈(A.chart i).target) (hj : (A.chart i).symm q∈(A.chart j).source) :
    Injective (fderiv ℝ (abstractChartTransition A i j) q) := by
  intro v w he
  have h1 := abstractChartTransitionDerivativeComp A i j i q hq hj
    ((A.chart i).map_target hq) v
  have h2 := abstractChartTransitionDerivativeComp A i j i q hq hj
    ((A.chart i).map_target hq) w
  rw [abstractChartTransitionSelfDerivative A i q hq] at h1 h2
  simp only [ContinuousLinearMap.id_apply] at h1 h2
  rw [←h1,←h2,he]

theorem abstractChartTransitionEnergy (i j : I) (q w : Vec (Fin n))
    (hq : q∈(A.chart i).target) (hj : (A.chart i).symm q∈(A.chart j).source) :
    abstractAtlasEnergy A j (abstractChartTransition A i j q)
      (fderiv ℝ (abstractChartTransition A i j) q w)=abstractAtlasEnergy A i q w := by
  unfold abstractAtlasEnergy abstractCoordinateEnergy
  exact congrArg (fun r : ℝ => r^2 / 2) (A.normTransition i j q w hq hj)

theorem abstractChartTransitionNear (i j : I) (q : Vec (Fin n))
    (hq : q∈(A.chart i).target) (hj : (A.chart i).symm q∈(A.chart j).source) :
    ∀ᶠ r in nhds q,r∈(A.chart i).target ∧ (A.chart i).symm r∈(A.chart j).source := by
  have hi := ((A.chart i).continuousOn_invFun q hq).continuousAt
    ((A.chart i).open_target.mem_nhds hq)
  filter_upwards [(A.chart i).open_target.mem_nhds hq,
    hi.eventually ((A.chart j).open_source.mem_nhds hj)] with r hr hs
  exact ⟨hr,hs⟩

theorem abstractCrossChartPreservesSpray (i j : I)
    (q w : ℝ→Vec (Fin n)) (t : ℝ)
    (hqt : q t∈(A.chart i).target) (hwt : w t≠0)
    (hjt : (A.chart i).symm (q t)∈(A.chart j).source)
    (hq : HasDerivAt q (w t) t)
    (hw : HasDerivAt w ((-2:ℝ) • spray (abstractAtlasEnergy A i) (q t) (w t)) t) :
    let a := abstractChartTransition A i j
    let Q := fun r=>a (q r)
    let V := fun r=>fderiv ℝ a (q r) (w r)
    HasDerivAt Q (V t) t ∧
      HasDerivAt V ((-2:ℝ) • spray (abstractAtlasEnergy A j) (Q t) (V t)) t := by
  let a := abstractChartTransition A i j
  let Q := fun r=>a (q r)
  let V := fun r=>fderiv ℝ a (q r) (w r)
  let L := abstractAtlasEnergy A i
  let N := abstractAtlasEnergy A j
  have hA := A.transitionSmooth i j (q t) hqt hjt
  have hQt : Q t∈(A.chart j).target := abstractChartTransitionTarget A i j (q t) hjt
  have hVt : V t≠0 := fun h=>hwt (abstractChartTransitionDerivativeInjective A i j (q t) hqt hjt
    (by simpa [V] using h))
  have hL := abstractAtlasEnergySmooth A i (q t) (w t) hqt hwt
  have hN := abstractAtlasEnergySmooth A j (Q t) (V t) hQt hVt
  have hQ : HasDerivAt Q (V t) t :=
    (hA.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hq
  have hV : DifferentiableAt ℝ V t :=
    ((hA.fderiv_right (m := ∞) (by simp) |>.differentiableAt (by simp)).comp t hq.differentiableAt).clm_apply hw.differentiableAt
  let P := fun r=>localMomentum N (Q r) (V r)
  have hP : DifferentiableAt ℝ P t :=
    (localMomentumJointSmooth N (Q t) (V t) hN).differentiableAt (by simp) |>.comp (f := fun r => (Q r,V r)) (g := fun z => localMomentum N z.1 z.2) t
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
  have hoverlap : ∀ᶠ r in nhds t,q r∈(A.chart i).target ∧ (A.chart i).symm (q r)∈(A.chart j).source :=
    hq.continuousAt.tendsto.eventually (abstractChartTransitionNear A i j (q t) hqt hjt)
  have hPull : ∀ z,(fun r=>P r (fderiv ℝ a (q r) z))=ᶠ[nhds t]
      (fun r=>localMomentum L (q r) (w r) z) := by
    intro z
    filter_upwards [hoverlap,hw.continuousAt.eventually_ne hwt] with r hr hwr
    have hQr : Q r∈(A.chart j).target := abstractChartTransitionTarget A i j (q r) hr.2
    have hVr : V r≠0 := fun h=>hwr (abstractChartTransitionDerivativeInjective A i j (q r) hr.1 hr.2
      (by simpa [V] using h))
    have hLi := ((abstractAtlasEnergySmooth A i (q r) (w r) hr.1 hwr).comp (w r)
      (by fun_prop : ContDiffAt ℝ ∞ (fun y : Vec (Fin n)=>(q r,y)) (w r))).differentiableAt (by simp)
    have hNj := ((abstractAtlasEnergySmooth A j (Q r) (V r) hQr hVr).comp (V r)
      (by fun_prop : ContDiffAt ℝ ∞ (fun y : Vec (Fin n)=>(Q r,y)) (V r))).differentiableAt (by simp)
    exact (crossChartTangentLiftMomentum L N a (q r) (w r) z hLi hNj
      (Eventually.of_forall (fun y=>abstractChartTransitionEnergy A i j (q r) y hr.1 hr.2))).symm
  have hBase : ∀ z,localBaseDerivative L (q t) (w t) z=
      localBaseDerivative N (Q t) (V t) (fderiv ℝ a (q t) z)+
        P t (((fderiv ℝ (fderiv ℝ a) (q t)) z) (w t)) := by
    intro z
    have hinv : (fun y=>N (a y) (fderiv ℝ a y (w t)))=ᶠ[nhds (q t)](fun y=>L y (w t)) := by
      filter_upwards [abstractChartTransitionNear A i j (q t) hqt hjt] with y hy
      exact abstractChartTransitionEnergy A i j y (w t) hy.1 hy.2
    have hmap : ContDiffAt ℝ ∞ (fun y : Vec (Fin n)=>(y,w t)) (q t) := by fun_prop
    exact crossChartTangentLiftBase L N a (q t) (w t) z hA
      ((hL.comp (g:=Function.uncurry L) (q t) hmap).differentiableAt (by simp))
      (hN.differentiableAt (by simp)) hinv
  have hsur : Surjective (fderiv ℝ a (q t)) :=
    (LinearMap.injective_iff_surjective).mp (abstractChartTransitionDerivativeInjective A i j (q t) hqt hjt)
  have hDp := crossChartELTransformCancellation L N a q w t hA hq P (deriv P t)
    hP.hasDerivAt rfl hEL hPull hBase hsur
  have hpd := hP.hasDerivAt
  rw [hDp] at hpd
  have hSpray := abstractAtlasEulerLagrangeImpliesSpray A j Q V t hQt hVt hQ hV.hasDerivAt hpd
  exact ⟨hQ,by simpa [hSpray] using hV.hasDerivAt⟩

end
end HomogeneousRanders
