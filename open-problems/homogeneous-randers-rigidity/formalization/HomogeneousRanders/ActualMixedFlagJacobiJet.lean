import HomogeneousRanders.ActualMixedGramQuotient

/-! Read one tested original mixed flag directly in the chart
provided by MixedFlagValue. Dual velocity uniqueness and actual
chart tangent injectivity identify the exact initial geodesic
velocity and isotropy derivative. The ambient Jacobi norm then
has its actual fourth jet with the tested flag curvature. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology Set

theorem eventuallyEqDerivNear {f g : ℝ→ℝ} {t : ℝ} (h : f=ᶠ[nhds t] g) :
    deriv f=ᶠ[nhds t] deriv g := by
  filter_upwards [h.eventuallyEq_nhds] with r hr
  exact hr.deriv_eq

theorem actualMixedTestedFlagJet {k : ℕ} (hk : 2≤k)
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (hAtlas : HasAtlas (ι:=QIndex k) (4*k-1))
    (x p e y : Vec (QIndex k)) (v ξ : Q4) (K : ℝ)
    (γ : ℝ→Vec (QIndex k)) (hγ : UnitGeodesic (4*k-1) F γ)
    (hm : QuaternionicMixedParameters x p e v) (hy : DualVelocity F x p y)
    (hγ0 : γ 0=x) (hγd : deriv γ 0=y)
    (hTest : MixedFlagValue F x p e ξ K) :
    let J := fun t=>qIsotropyField (fromReal e) ξ (γ t)
    let M := fun t=>fibreHessian F.F (γ t) (deriv γ t) (J t) (J t)
    let c := phiC hk F (momentCoordinates x p)
    let H := support F.F x p
    let g := c*(1-Q4.sqNorm v)/H
    ContDiffAt ℝ ∞ M 0 ∧ M 0=0 ∧ deriv M 0=0 ∧
      deriv (deriv M) 0=2*g ∧ deriv (deriv (deriv M)) 0=0 ∧
      deriv (deriv (deriv (deriv M))) 0= -8*K*g := by
  obtain ⟨hx,hp,hpp,hvp,hvi,hvn,hxe,he,hdecomp⟩ := hm
  obtain ⟨hξ,hξ1,y',hy',C,q₀,v₀,u₀,hq₀,hX,hv₀,hu₀,huN,hflag⟩ := hTest
  have hyy := dualVelocityUnique F x p y' y hy' hy
  rw [hyy] at hv₀
  have ht : γ 0∈C.X '' C.U := by rw [hγ0];exact ⟨q₀,hq₀,hX⟩
  let q := fun t=>C.Y (γ t)
  let V := deriv q
  let J := fun t=>qIsotropyField (fromReal e) ξ (γ t)
  let j := fun t=>fderiv ℝ C.Y (γ t) (J t)
  let L := chartEnergy F C
  let G := fun t=>gMatrix L (q t) (V t)
  let R := fun t=>curvatureMatrix L (q t) (V t)
  let m := fun t=>bilinear (G t) (j t) (j t)
  let M := fun t=>fibreHessian F.F (γ t) (deriv γ t) (J t) (J t)
  let c := phiC hk F (momentCoordinates x p)
  let H := support F.F x p
  let μ := c*Real.sqrt (1-Q4.sqNorm v)
  let g := c*(1-Q4.sqNorm v)/H
  have hq : q 0=q₀ := by unfold q;rw [hγ0,←hX,C.leftInverse q₀ hq₀]
  have hvel := (geodesicChartVelocity F C γ hγ 0 ht).2.2.1
  change fderiv ℝ C.X (q 0) (V 0)=deriv γ 0 at hvel
  rw [hq,hγd] at hvel
  have hV : V 0=v₀ := chartTangentInjective C q₀ hq₀ (hvel.trans hv₀.symm)
  have hee : qHerm (fromReal e) (fromReal e)=Q4.one := qHermUnitFromSphere e he
  have hzero : qHerm (fromReal e) (fromReal (γ 0))=Q4.zero := by rw [hγ0,←qHermConj,hxe,Q4.conjZero]
  have hJ := actualNormalJacobiIsotropy F hF _ hAtlas (fromReal e) hee ξ hξ γ hγ hzero
  have hJ0 : J 0=0 := qIsotropyVanishing (fromReal e) (γ 0) ξ hzero
  have hJd : deriv J 0=qIsotropyField (fromReal e) ξ y := by
    have hd := (hγ.1.differentiable (by simp) 0).hasDerivAt
    rw [hγd] at hd
    exact (actualIsotropyFieldDerivative (fromReal e) ξ γ y hd).deriv
  have hv : dot (momentCoordinates x p) (momentCoordinates x p)<1 := by
    unfold momentCoordinates
    rw [←hvp,imagCoordinatesNorm v hvi]
    exact hvn
  have hμ := actualMixedHorizontalVelocity hk F hF x p e y v hx hp hpp hee hxe hy hv hdecomp
  have hJd' : deriv J 0=μ • rightAct e ξ :=
    hJd.trans (qIsotropyFieldRealMoment e y ξ μ hμ)
  have hjd : deriv j 0=μ • u₀ := by
    have h := chartJacobiInitialDerivativeLift F C γ J hγ hJ hJ0 ht
    change fderiv ℝ C.X (q 0) (deriv j 0)=deriv J 0 at h
    rw [hq,hJd',←hu₀,←map_smul] at h
    exact chartTangentInjective C q₀ hq₀ h
  have hnorm : bilinear (G 0) (deriv j 0) (deriv j 0)=g := by
    have h := actualChartPairAmbientRegistration F C γ hγ 0 ht (deriv j 0) (deriv j 0)
    have hl := chartJacobiInitialDerivativeLift F C γ J hγ hJ hJ0 ht
    change bilinear (G 0) (deriv j 0) (deriv j 0)=_ at h
    rw [hl,hγ0,hγd,hJd] at h
    have hi := actualMixedInitialKillingGram hk F hF x p e y v hx hp hpp hxe hee hy hv hvn hdecomp ξ ξ hξ hξ
    change H*fibreHessian F.F x y (qIsotropyField (fromReal e) ξ y)
      (qIsotropyField (fromReal e) ξ y)=c*(1-Q4.sqNorm v)*Q4.ip ξ ξ at hi
    have hpn : p≠0 := by intro he;rw [he] at hpp;simp [dot] at hpp
    have hH : 0<H := supportPositiveAtTangent F x p hx hp hpn (supportSetsBounded F x p hx hp hpn p)
    rw [←Q4.sqNorm,hξ1,mul_one] at hi
    unfold g
    exact h.trans ((eq_div_iff hH.ne').mpr (by simpa [mul_comm] using hi))
  have hcurv : bilinear (G 0) (matrixAct (R 0) (deriv j 0)) (deriv j 0)=K*g := by
    rw [←hnorm,hjd]
    change bilinear (gMatrix L (q 0) (V 0)) (matrixAct (curvatureMatrix L (q 0) (V 0)) (μ • u₀)) (μ • u₀)=K * bilinear (gMatrix L (q 0) (V 0)) (μ • u₀) (μ • u₀)
    rw [hq,hV,matrixActSmulVector,bilinearSmulFirst,bilinearSmulSecondActual,
      bilinearSmulFirst,bilinearSmulSecondActual,hflag]
    ring
  obtain ⟨m0,m1,m2,m3⟩ := actualChartJacobiNormInitialDerivatives F C γ J hγ hJ hJ0 ht
  have m4 := actualChartJacobiNormFourthAtZero F C γ J hγ hJ hJ0 ht
  obtain ⟨W,hWo,himage⟩ := C.relativelyOpen
  have hW : γ 0∈W := by rw [himage] at ht;exact ht.1
  have hnear : ∀ᶠ t in nhds 0,γ t∈C.X '' C.U := by
    filter_upwards [hγ.1.continuous.continuousAt.eventually (hWo.mem_nhds hW)] with t ht
    rw [himage];exact ⟨ht,(hγ.2.1 t).1⟩
  have heq : m=ᶠ[nhds 0] M := by
    filter_upwards [hnear] with t ht
    have h := actualChartPairAmbientRegistration F C γ hγ t ht (j t) (j t)
    have hl : fderiv ℝ C.X (C.Y (γ t)) (j t) = J t := chartJacobiLiftActual F C γ J hJ t ht
    dsimp only at h
    rw [hl] at h
    exact h
  have he1 := eventuallyEqDerivNear heq
  have he2 := eventuallyEqDerivNear he1
  have he3 := eventuallyEqDerivNear he2
  have he4 := eventuallyEqDerivNear he3
  obtain ⟨hqt,hqs,_,hvt⟩ := geodesicChartVelocity F C γ hγ 0 ht
  have hvs : ContDiffAt ℝ ∞ V 0 := (hqs.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  have hGs : ∀ i l,ContDiffAt ℝ ∞ (fun t=>G t i l) 0 :=
    fun i l=>by
      have h := (localGMatrixEntriesSmooth L (q 0) (V 0)
        (actualChartEnergyJointSmooth F C (q 0) (V 0) hqt hvt) i l).comp 0 (f := fun r => (q r, V r)) (hqs.prodMk hvs)
      exact h
  have hjs := actualChartJacobiSmooth F C γ J hγ hJ 0 ht
  have hms : ContDiffAt ℝ ∞ m 0 := by
    unfold m bilinear
    exact ContDiffAt.sum (s := Finset.univ) (fun i hi=>ContDiffAt.sum (s := Finset.univ) (fun l hl=>
      ((hGs i l).mul ((contDiffAt_pi.mp hjs) i)).mul ((contDiffAt_pi.mp hjs) l)))
  refine ⟨hms.congr_of_eventuallyEq heq.symm,?_,?_,?_,?_,?_⟩
  · exact heq.eq_of_nhds.symm.trans m0
  · exact he1.eq_of_nhds.symm.trans m1
  · rw [←he2.eq_of_nhds,m2,hnorm]
  · exact he3.eq_of_nhds.symm.trans m3
  · rw [←he4.eq_of_nhds,m4,hcurv]
    ring

end
end HomogeneousRanders
