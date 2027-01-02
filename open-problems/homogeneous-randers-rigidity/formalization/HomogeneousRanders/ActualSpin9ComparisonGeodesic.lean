import HomogeneousRanders.ActualSpin9SupportExtrema
import HomogeneousRanders.ActualRoundMetric
import HomogeneousRanders.ActualHomogeneousScalarNormalization
import HomogeneousRanders.ActualGlobalUnitGeodesicProof

/-! A genuine geodesic of a pointwise bounding Finsler metric is also
a geodesic of the bounded metric when both unit energies agree along
the curve. The equality of first derivatives follows from an actual
local extremum, and the invertible fibre Hessian gives its spray. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff BigOperators
open Set Filter Topology

theorem spin9_local_extremum_derivative {f:ℝ→ℝ} {a:ℝ}
    (hd:HasDerivAt f a 0)
    (h:(∀ᶠ t in nhds (0:ℝ),f t≤f 0)∨(∀ᶠ t in nhds (0:ℝ),f 0≤f t)):
    a=0:=by
  rcases h with hm|hm
  · exact (show IsLocalMax f 0 from hm).hasDerivAt_eq_zero hd
  · exact (show IsLocalMin f 0 from hm).hasDerivAt_eq_zero hd

theorem spin9_chart_energy_comparison {ι:Type*} [Fintype ι] {d:ℕ}
    (F G:SphereMetric ι) (C:SphereChart ι d)
    (h:(∀ x y,OnSphere x→Tangent x y→F.F x y≤G.F x y)∨
       (∀ x y,OnSphere x→Tangent x y→G.F x y≤F.F x y))
    (q v:Vec (Fin d)) (hq:q∈C.U) (hv:v≠0)
    (he:chartEnergy F C q v=chartEnergy G C q v):
    ∀ i,dX (chartEnergy F C) q v i=dX (chartEnergy G C) q v i ∧
      dY (chartEnergy F C) q v i=dY (chartEnergy G C) q v i:=by
  let L:=chartEnergy F C
  let M:=chartEnergy G C
  have hnon (H:SphereMetric ι) (p w:Vec (Fin d)) (hp:p∈C.U):0≤H.F (C.X p) ((fderiv ℝ C.X p) w):=by
    by_cases h0:w=0
    · subst w;rw [map_zero,H.zero _ (C.sphereImage p hp)]
    · exact (H.positive _ _ (C.sphereImage p hp) (C.tangentImage p hp w) (chartTangentNonzero C p w hp h0)).le
  have hc:(∀ p∈C.U,∀ w,L p w≤M p w)∨(∀ p∈C.U,∀ w,M p w≤L p w):=by
    rcases h with h|h
    · left;intro p hp w
      have H:=h _ _ (C.sphereImage p hp) (C.tangentImage p hp w)
      unfold L M chartEnergy energy
      nlinarith [hnon F p w hp,hnon G p w hp]
    · right;intro p hp w
      have H:=h _ _ (C.sphereImage p hp) (C.tangentImage p hp w)
      unfold L M chartEnergy energy
      nlinarith [hnon F p w hp,hnon G p w hp]
  intro i
  let b:=localBasis i
  let X:=fun t:ℝ=>q+t • b
  let Y:=fun t:ℝ=>v+t • b
  have hX0:X 0=q:=by simp [X]
  have hY0:Y 0=v:=by simp [Y]
  have hXd:=affineHasDerivAt q b 0
  have hYd:=affineHasDerivAt v b 0
  have hLs:=actualChartEnergyJointSmooth F C q v hq hv
  have hMs:=actualChartEnergyJointSmooth G C q v hq hv
  have hLX:DifferentiableAt ℝ (fun p=>L p v) q:=
    (hLs.comp (g:=Function.uncurry (chartEnergy F C)) q (by fun_prop : ContDiffAt ℝ ∞ (fun p : Vec (Fin d) => (p,v)) q)).differentiableAt (by simp)
  have hMX:DifferentiableAt ℝ (fun p=>M p v) q:=
    (hMs.comp (g:=Function.uncurry (chartEnergy G C)) q (by fun_prop : ContDiffAt ℝ ∞ (fun p : Vec (Fin d) => (p,v)) q)).differentiableAt (by simp)
  have hLY:DifferentiableAt ℝ (L q) v:=(chartEnergySmoothAtVelocity F C q v hq hv).differentiableAt (by simp)
  have hMY:DifferentiableAt ℝ (M q) v:=(chartEnergySmoothAtVelocity G C q v hq hv).differentiableAt (by simp)
  have hx1:HasDerivAt (fun t=>L (X t) v-M (X t) v) (dX L q v i-dX M q v i) 0:=by
    exact (hLX.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hXd hX0.symm).sub
      (hMX.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hXd hX0.symm)
  have hy1:HasDerivAt (fun t=>L q (Y t)-M q (Y t)) (dY L q v i-dY M q v i) 0:=by
    exact (hLY.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hYd hY0.symm).sub
      (hMY.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hYd hY0.symm)
  have hnear:∀ᶠ t in nhds (0:ℝ),X t∈C.U:=by
    apply (show ContinuousAt X 0 by fun_prop).eventually
    rw [hX0];exact C.openU.mem_nhds hq
  change L q v = M q v at he
  have hEqX:dX L q v i-dX M q v i=0:=by
    apply spin9_local_extremum_derivative hx1
    rcases hc with h|h
    · left;filter_upwards [hnear] with t ht
      rw [hX0,he];linarith [h (X t) ht v]
    · right;filter_upwards [hnear] with t ht
      rw [hX0,he];linarith [h (X t) ht v]
  have hEqY:dY L q v i-dY M q v i=0:=by
    apply spin9_local_extremum_derivative hy1
    rcases hc with h|h
    · left;exact Eventually.of_forall fun t=>by rw [hY0,he];linarith [h q hq (Y t)]
    · right;exact Eventually.of_forall fun t=>by rw [hY0,he];linarith [h q hq (Y t)]
  exact ⟨sub_eq_zero.mp hEqX,sub_eq_zero.mp hEqY⟩

theorem spin9_chart_EL_converse {ι:Type*} [Fintype ι] {d:ℕ}
    (F:SphereMetric ι) (C:SphereChart ι d) (q:ℝ→Vec (Fin d)) (t:ℝ)
    (hq:q t∈C.U) (hv:deriv q t≠0)
    (hqd:HasDerivAt q (deriv q t) t)
    (hvd:HasDerivAt (deriv q) (deriv (deriv q) t) t)
    (hEL:∀ i,HasDerivAt (fun s=>dY (chartEnergy F C) (q s) (deriv q s) i)
      (dX (chartEnergy F C) (q t) (deriv q t) i) t):
    deriv (deriv q) t=(-2:ℝ) • spray (chartEnergy F C) (q t) (deriv q t):=by
  let L:=chartEnergy F C
  let A:=gMatrix L (q t) (deriv q t)
  have hd: A.det≠0:=actualChartMatrixDet F C (q t) (deriv q t) hq hv
  have hEq:matrixAct A (deriv (deriv q) t)=matrixAct A ((-2:ℝ) • spray L (q t) (deriv q t)):=by
    rw [sprayForceIdentity L _ _ hd]
    funext i
    have h:=chartMomentumEntryDerivative L q (deriv q) t i hqd hvd (actualChartEnergyJointSmooth F C _ _ hq hv)
    have E:=h.unique (hEL i)
    change (∑ j,mixedXY L (q t) (deriv q t) i j*deriv q t j)+matrixAct A (deriv (deriv q) t) i= _ at E
    change matrixAct A (deriv (deriv q) t) i= -elForce L (q t) (deriv q t) i
    unfold elForce;linarith
  have H:=congrArg (matrixAct A⁻¹) hEq
  rw [←matrixActMulActual,←matrixActMulActual,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),matrixActOne,matrixActOne] at H
  exact H

theorem spin9_bounding_metric_geodesic {ι:Type*} [Fintype ι] {d:ℕ}
    (F G:SphereMetric ι)
    (h:(∀ x y,OnSphere x→Tangent x y→F.F x y≤G.F x y)∨
       (∀ x y,OnSphere x→Tangent x y→G.F x y≤F.F x y))
    (γ:ℝ→Vec ι) (hG:UnitGeodesic d G γ)
    (hUnit:∀ t,F.F (γ t) (deriv γ t)=1):
    UnitGeodesic d F γ:=by
  refine ⟨hG.1,fun t=>⟨(hG.2.1 t).1,(hG.2.1 t).2.1,hUnit t⟩,?_⟩
  intro C t ht
  let q:=fun r=>C.Y (γ r)
  obtain ⟨hq,hs,hv,hvn⟩:=geodesicChartVelocity G C γ hG t ht
  have hqd:= (hs.differentiableAt (by simp)).hasDerivAt
  have hvd:= (show ContDiffAt ℝ ∞ (deriv q) t from (hs.fderiv_right (m:=∞) (by simp)).clm_apply (contDiffAt_const (c:=(1:ℝ)))).differentiableAt (by simp) |>.hasDerivAt
  have hEL:=actualChartEulerLagrange G C q t hq hvn hqd hvd (hG.2.2 C t ht)
  obtain ⟨V,hV,himg⟩:=C.relativelyOpen
  have htV:γ t∈V:=by rw [himg] at ht;exact ht.1
  have hnear:∀ᶠ r in nhds t,γ r∈C.X '' C.U:=by
    filter_upwards [hG.1.continuous.continuousAt.eventually (hV.mem_nhds htV)] with r hr
    rw [himg];exact ⟨hr,(hG.2.1 r).1⟩
  have hP:∀ r,γ r∈C.X '' C.U→∀ i,
      dX (chartEnergy F C) (q r) (deriv q r) i=dX (chartEnergy G C) (q r) (deriv q r) i ∧
      dY (chartEnergy F C) (q r) (deriv q r) i=dY (chartEnergy G C) (q r) (deriv q r) i:=by
    intro r hr
    obtain ⟨hqr,_,hvr,hvn⟩:=geodesicChartVelocity G C γ hG r hr
    apply spin9_chart_energy_comparison F G C h _ _ hqr hvn
    unfold chartEnergy energy
    rw [C.rightInverse _ hr,hvr,hUnit r,(hG.2.1 r).2.2]
  apply spin9_chart_EL_converse F C q t hq hvn hqd hvd
  intro i
  rw [(hP t ht i).1]
  apply (hEL i).congr_of_eventuallyEq
  filter_upwards [hnear] with r hr
  exact (hP r hr i).2

end
end HomogeneousRanders
