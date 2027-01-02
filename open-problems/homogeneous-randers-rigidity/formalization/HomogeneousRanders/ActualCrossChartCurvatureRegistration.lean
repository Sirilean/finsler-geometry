import HomogeneousRanders.ActualCrossChartJacobiCurvature

/-! Iterate the actual overlap connection on the actual Jacobi
field derivative. The original chart curvature acting on the
same actual Jacobi field therefore transforms exactly. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

theorem actualCrossChartSecondCovariantRegistration {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C D : SphereChart ι n)
    (γ J : ℝ → Vec ι) (hγ : UnitGeodesic n F γ) (hJ : NormalJacobi n F γ J)
    (t : ℝ) (hC : γ t∈C.X '' C.U) (hD : γ t∈D.X '' D.U) :
    let q := fun r => C.Y (γ r)
    let Q := fun r => D.Y (γ r)
    let j := fun r => fderiv ℝ C.Y (γ r) (J r)
    let k := fun r => fderiv ℝ D.Y (γ r) (J r)
    let L := chartEnergy F C
    let M := chartEnergy F D
    let jD := fun r => coordinateCovariantAt L q (deriv q) j r
    let kD := fun r => coordinateCovariantAt M Q (deriv Q) k r
    coordinateCovariantAt M Q (deriv Q) kD t=
      fderiv ℝ (sphereChartTransition C D) (q t) (coordinateCovariantAt L q (deriv q) jD t) := by
  let q := fun r => C.Y (γ r)
  let Q := fun r => D.Y (γ r)
  let j := fun r => fderiv ℝ C.Y (γ r) (J r)
  let k := fun r => fderiv ℝ D.Y (γ r) (J r)
  let L := chartEnergy F C
  let M := chartEnergy F D
  let a := sphereChartTransition C D
  let jD := fun r => coordinateCovariantAt L q (deriv q) j r
  let kD := fun r => coordinateCovariantAt M Q (deriv Q) k r
  obtain ⟨hqt,hqs,_,hvt⟩ := geodesicChartVelocity F C γ hγ t hC
  have hbase : C.X (q t)=γ t := C.rightInverse _ hC
  have hD' : C.X (q t)∈D.X '' D.U := by rwa [hbase]
  have hjD := (actualCoordinateCovariantJacobiRate F C γ J hγ hJ t hC).differentiableAt
  have h := actualCrossChartCovariantAt F C D q (deriv q) jD t hqt hvt hD'
    (hqs.differentiableAt (by simp)).hasDerivAt hjD
  obtain ⟨U,hU,hCU⟩ := C.relativelyOpen
  obtain ⟨V,hV,hDV⟩ := D.relativelyOpen
  have hUt : γ t∈U := by rw [hCU] at hC;exact hC.1
  have hVt : γ t∈V := by rw [hDV] at hD;exact hD.1
  have hnear : ∀ᶠ r in nhds t, γ r∈C.X '' C.U ∧ γ r∈D.X '' D.U := by
    filter_upwards [hγ.1.continuous.continuousAt.eventually (hU.mem_nhds hUt),
      hγ.1.continuous.continuousAt.eventually (hV.mem_nhds hVt)] with r hrU hrV
    rw [hCU,hDV]
    exact ⟨⟨hrU,(hγ.2.1 r).1⟩,⟨hrV,(hγ.2.1 r).1⟩⟩
  have hQ : (fun r => a (q r))=ᶠ[nhds t] Q := by
    filter_upwards [hnear] with r hr
    change D.Y (C.X (C.Y (γ r)))=D.Y (γ r)
    rw [C.rightInverse _ hr.1]
  have hqD : fderiv ℝ a (q t) (deriv q t)=deriv Q t := by
    have hA := actualChartTransitionSmooth C D (q t) hqt hD'
    have hd := ((hA.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      (hqs.differentiableAt (by simp)).hasDerivAt).congr_of_eventuallyEq hQ.symm
    exact hd.deriv.symm
  have hjD' : (fun r => fderiv ℝ a (q r) (jD r))=ᶠ[nhds t] kD := by
    filter_upwards [hnear] with r hr
    exact (actualChartCovariantYRegistration F C D γ J hγ hJ r hr.1 hr.2).symm
  refine Eq.trans ?_ h
  exact (covariantAtCongrEventually (chartEnergy F D) (fun r => a (q r)) (fun r => fderiv ℝ a (q r) (deriv q r)) _ Q (deriv Q) kD t hQ.eq_of_nhds hqD hjD').symm

theorem actualCrossChartJacobiCurvatureAction {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C D : SphereChart ι n)
    (γ J : ℝ → Vec ι) (hγ : UnitGeodesic n F γ) (hJ : NormalJacobi n F γ J)
    (t : ℝ) (hC : γ t∈C.X '' C.U) (hD : γ t∈D.X '' D.U) :
    let q := fun r => C.Y (γ r)
    let Q := fun r => D.Y (γ r)
    let j := fun r => fderiv ℝ C.Y (γ r) (J r)
    let k := fun r => fderiv ℝ D.Y (γ r) (J r)
    matrixAct (curvatureMatrix (chartEnergy F D) (Q t) (deriv Q t)) (k t)=
      fderiv ℝ (sphereChartTransition C D) (q t)
        (matrixAct (curvatureMatrix (chartEnergy F C) (q t) (deriv q t)) (j t)) := by
  have h := actualCrossChartSecondCovariantRegistration F C D γ J hγ hJ t hC hD
  dsimp only at h
  rw [actualCoordinateJacobiSecondCovariant F D γ J hγ hJ t hD,
    actualCoordinateJacobiSecondCovariant F C γ J hγ hJ t hC,map_neg] at h
  exact neg_injective h

theorem actualCrossChartJacobiVector {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C D : SphereChart ι n)
    (γ J : ℝ → Vec ι) (hJ : NormalJacobi n F γ J)
    (t : ℝ) (hC : γ t∈C.X '' C.U) (hD : γ t∈D.X '' D.U) :
    fderiv ℝ (sphereChartTransition C D) (C.Y (γ t)) (fderiv ℝ C.Y (γ t) (J t))=
      fderiv ℝ D.Y (γ t) (J t) := by
  let q := C.Y (γ t)
  have hq : q∈C.U := chartInverseInDomain C _ hC
  have hbase : C.X q=γ t := C.rightInverse _ hC
  have hX := (C.smoothX.contDiffAt (C.openU.mem_nhds hq)).differentiableAt (by simp)
  have hY := (D.smoothY.contDiffAt (D.YdomainOpen.mem_nhds (D.imageInYdomain hD))).differentiableAt (by simp)
  rw [←hbase] at hY
  have ha := (hY.hasFDerivAt.comp q hX.hasFDerivAt).fderiv
  change fderiv ℝ (sphereChartTransition C D) q (fderiv ℝ C.Y (γ t) (J t))=_
  rw [show fderiv ℝ (sphereChartTransition C D) q=
    (fderiv ℝ D.Y (C.X q)).comp (fderiv ℝ C.X q) from ha]
  change fderiv ℝ D.Y (C.X q) (fderiv ℝ C.X q (fderiv ℝ C.Y (γ t) (J t)))=_
  rw [hbase,chartJacobiLiftActual F C γ J hJ t hC]

theorem actualScalarCurvatureChartIndependentOnField {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C D : SphereChart ι n)
    (γ J : ℝ → Vec ι) (hγ : UnitGeodesic n F γ) (hJ : NormalJacobi n F γ J)
    (t : ℝ) (hC : γ t∈C.X '' C.U) (hD : γ t∈D.X '' D.U)
    (hJt : J t≠0)
    (κ «λ» : ℝ)
    (hκ : matrixAct (curvatureMatrix (chartEnergy F C) (C.Y (γ t))
        (deriv (fun r => C.Y (γ r)) t)) (fderiv ℝ C.Y (γ t) (J t))=
      κ • fderiv ℝ C.Y (γ t) (J t))
    («hλ» : matrixAct (curvatureMatrix (chartEnergy F D) (D.Y (γ t))
        (deriv (fun r => D.Y (γ r)) t)) (fderiv ℝ D.Y (γ t) (J t))=
      «λ» • fderiv ℝ D.Y (γ t) (J t)) : κ=«λ» := by
  have he := actualCrossChartJacobiCurvatureAction F C D γ J hγ hJ t hC hD
  dsimp only at he
  rw [hκ,«hλ»,map_smul,actualCrossChartJacobiVector F C D γ J hJ t hC hD] at he
  have hn : fderiv ℝ D.Y (γ t) (J t)≠0 := by
    intro hz
    have h := chartJacobiLiftActual F D γ J hJ t hD
    dsimp only at h
    rw [hz,map_zero] at h
    exact hJt h.symm
  have hz : (κ-«λ») • fderiv ℝ D.Y (γ t) (J t)=0 := by
    rw [sub_smul,he,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hn)

end
end HomogeneousRanders
