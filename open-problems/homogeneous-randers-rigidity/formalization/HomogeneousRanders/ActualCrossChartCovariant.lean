import HomogeneousRanders.ActualCrossChartConnection
import HomogeneousRanders.ActualCovariantJacobiDerivative
import HomogeneousRanders.ActualAmbientJacobiGram

/-! True covariant derivatives transform by the actual overlap
differential. This is proved for arbitrary differentiable
coordinate vector curves, so it can be iterated on the
covariant derivative of a true Jacobi field. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

def coordinateCovariantAt {n : ℕ} (L : LocalL n)
    (q v j : ℝ → Vec (Fin n)) (t : ℝ) : Vec (Fin n) :=
  deriv j t+fderiv ℝ (spray L (q t)) (v t) (j t)

theorem actualCrossChartCovariantAt {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C D : SphereChart ι n)
    (q v j : ℝ → Vec (Fin n)) (t : ℝ)
    (hqt : q t∈C.U) (hvt : v t≠0) (ht : C.X (q t)∈D.X '' D.U)
    (hq : HasDerivAt q (v t) t) (hj : DifferentiableAt ℝ j t) :
    let a := sphereChartTransition C D
    let Q := fun r => a (q r)
    let V := fun r => fderiv ℝ a (q r) (v r)
    let J := fun r => fderiv ℝ a (q r) (j r)
    coordinateCovariantAt (chartEnergy F D) Q V J t=
      fderiv ℝ a (q t) (coordinateCovariantAt (chartEnergy F C) q v j t) := by
  let a := sphereChartTransition C D
  let A := fderiv ℝ a (q t)
  let H := fderiv ℝ (fderiv ℝ a) (q t)
  let L := chartEnergy F C
  let M := chartEnergy F D
  have ha := actualChartTransitionSmooth C D (q t) hqt ht
  have hd := (ha.fderiv_right (m := (⊤ : ℕ∞)) (by simp) |>.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hq
  have hJ := hd.clm_apply hj.hasDerivAt
  have hconn := actualCrossChartConnectionPointwise F C D (q t) (v t) (j t) hqt hvt ht
  change deriv (fun r => fderiv ℝ a (q r) (j r)) t+
    fderiv ℝ (spray M (a (q t))) (A (v t)) (A (j t))=
    A (deriv j t+fderiv ℝ (spray L (q t)) (v t) (j t))
  change HasDerivAt (fun r => fderiv ℝ a (q r) (j r)) (H (v t) (j t) + A (deriv j t)) t at hJ
  rw [hJ.deriv,map_add]
  change (H (v t) (j t)+A (deriv j t))+
    fderiv ℝ (spray M (a (q t))) (A (v t)) (A (j t))=_
  have he : fderiv ℝ (spray M (a (q t))) (A (v t)) (A (j t))+
    H (v t) (j t)=A (fderiv ℝ (spray L (q t)) (v t) (j t)) := hconn
  rw [←he]
  abel

theorem covariantAtCongrEventually {n : ℕ} (L : LocalL n)
    (q v j Q V J : ℝ → Vec (Fin n)) (t : ℝ)
    (hq : q t=Q t) (hv : v t=V t) (hj : j=ᶠ[nhds t] J) :
    coordinateCovariantAt L q v j t=coordinateCovariantAt L Q V J t := by
  unfold coordinateCovariantAt
  rw [hq,hv,hj.eq_of_nhds,hj.deriv_eq]

theorem actualChartCovariantYRegistration {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C D : SphereChart ι n)
    (γ J : ℝ → Vec ι) (hγ : UnitGeodesic n F γ) (hJ : NormalJacobi n F γ J)
    (t : ℝ) (hC : γ t∈C.X '' C.U) (hD : γ t∈D.X '' D.U) :
    let q := fun r => C.Y (γ r)
    let Q := fun r => D.Y (γ r)
    let j := fun r => fderiv ℝ C.Y (γ r) (J r)
    let k := fun r => fderiv ℝ D.Y (γ r) (J r)
    coordinateCovariantAt (chartEnergy F D) Q (deriv Q) k t=
      fderiv ℝ (sphereChartTransition C D) (q t)
        (coordinateCovariantAt (chartEnergy F C) q (deriv q) j t) := by
  let q := fun r => C.Y (γ r)
  let Q := fun r => D.Y (γ r)
  let j := fun r => fderiv ℝ C.Y (γ r) (J r)
  let k := fun r => fderiv ℝ D.Y (γ r) (J r)
  let a := sphereChartTransition C D
  obtain ⟨hqt,hqs,hvel,hvt⟩ := geodesicChartVelocity F C γ hγ t hC
  have hbase : C.X (q t)=γ t := C.rightInverse _ hC
  have hD' : C.X (q t)∈D.X '' D.U := by rwa [hbase]
  have hj := (actualChartJacobiSmooth F C γ J hγ hJ t hC).differentiableAt (by simp)
  have h := actualCrossChartCovariantAt F C D q (deriv q) j t hqt hvt hD'
    (hqs.differentiableAt (by simp)).hasDerivAt hj
  have hre : ∀ᶠ r in nhds t, γ r∈C.X '' C.U ∧ γ r∈D.X '' D.U := by
    obtain ⟨U,hU,hCU⟩ := C.relativelyOpen
    obtain ⟨V,hV,hDV⟩ := D.relativelyOpen
    have hUt : γ t∈U := by rw [hCU] at hC; exact hC.1
    have hVt : γ t∈V := by rw [hDV] at hD; exact hD.1
    filter_upwards [hγ.1.continuous.continuousAt.eventually (hU.mem_nhds hUt),
      hγ.1.continuous.continuousAt.eventually (hV.mem_nhds hVt)] with r hrU hrV
    rw [hCU,hDV]
    exact ⟨⟨hrU,(hγ.2.1 r).1⟩,⟨hrV,(hγ.2.1 r).1⟩⟩
  have hQ : (fun r => a (q r))=ᶠ[nhds t] Q := by
    filter_upwards [hre] with r hr
    change D.Y (C.X (C.Y (γ r)))=D.Y (γ r)
    rw [C.rightInverse _ hr.1]
  have hqD : fderiv ℝ a (q t) (deriv q t)=deriv Q t := by
    have hA := actualChartTransitionSmooth C D (q t) hqt hD'
    have hd := ((hA.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      (hqs.differentiableAt (by simp)).hasDerivAt).congr_of_eventuallyEq hQ.symm
    exact hd.deriv.symm
  have hjD : (fun r => fderiv ℝ a (q r) (j r))=ᶠ[nhds t] k := by
    filter_upwards [hre] with r hr
    have hqr : q r∈C.U := chartInverseInDomain C _ hr.1
    have hb : C.X (q r)=γ r := C.rightInverse _ hr.1
    have hY := (D.smoothY.contDiffAt (D.YdomainOpen.mem_nhds (D.imageInYdomain hr.2))).differentiableAt (by simp)
    rw [←hb] at hY
    have hX := (C.smoothX.contDiffAt (C.openU.mem_nhds hqr)).differentiableAt (by simp)
    have ha := (hY.hasFDerivAt.comp (q r) hX.hasFDerivAt).fderiv
    change fderiv ℝ (sphereChartTransition C D) (q r) (j r)=_
    rw [show fderiv ℝ (sphereChartTransition C D) (q r)=
      (fderiv ℝ D.Y (C.X (q r))).comp (fderiv ℝ C.X (q r)) from ha]
    change fderiv ℝ D.Y (C.X (q r)) (fderiv ℝ C.X (q r) (j r))=_
    rw [hb,chartJacobiLiftActual F C γ J hJ r hr.1]
  refine Eq.trans ?_ h
  exact (covariantAtCongrEventually (chartEnergy F D) (fun r => a (q r)) (fun r => fderiv ℝ a (q r) (deriv q r)) _ Q (deriv Q) k t hQ.eq_of_nhds hqD hjD).symm

end
end HomogeneousRanders
