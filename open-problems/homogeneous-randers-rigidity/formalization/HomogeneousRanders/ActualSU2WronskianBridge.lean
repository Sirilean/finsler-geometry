import HomogeneousRanders.ActualSU2PositiveGram

/-! Register the genuine chart Wronskian to the original ambient
metric pairings of the actual two Killing fields and their
actual covariant derivatives, then substitute the previously
proved normalized spatial bracket evaluation. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff BigOperators
open Filter Topology

theorem actualChartKillingDerivativeAlong {k n : ℕ}
    (C : SphereChart (QIndex k) n) (F : SphereMetric (QIndex k))
    (e : QVec k) (ξ : Q4) (γ : ℝ → Vec (QIndex k)) (hγ : UnitGeodesic n F γ)
    (t : ℝ) (ht : γ t∈C.X '' C.U) :
    let q := fun r => C.Y (γ r)
    let j := fun r => fderiv ℝ C.Y (γ r) (qIsotropyField e ξ (γ r))
    j t=chartPhaseGenerator C e ξ (q t) ∧
    deriv j t=fderiv ℝ (chartPhaseGenerator C e ξ) (q t) (deriv q t) := by
  let q := fun r => C.Y (γ r)
  let j := fun r => fderiv ℝ C.Y (γ r) (qIsotropyField e ξ (γ r))
  obtain ⟨hqt,hqs,_,_⟩ := geodesicChartVelocity F C γ hγ t ht
  have hd := ((chartPhaseGeneratorSmooth C e ξ (q t) hqt).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    (hqs.differentiableAt (by simp)).hasDerivAt
  obtain ⟨U,hU,hCU⟩ := C.relativelyOpen
  have hUt : γ t∈U := by rw [hCU] at ht;exact ht.1
  have he : (fun r => chartPhaseGenerator C e ξ (q r))=ᶠ[nhds t] j := by
    filter_upwards [hγ.1.continuous.continuousAt.eventually (hU.mem_nhds hUt)] with r hr
    have hr' : γ r∈C.X '' C.U := by rw [hCU];exact ⟨hr,(hγ.2.1 r).1⟩
    have hqr : q r∈C.U := chartInverseInDomain C _ hr'
    unfold chartPhaseGenerator
    rw [chartKillingPhaseDerivative C e ξ (q r) hqr,C.rightInverse _ hr']
  exact ⟨he.eq_of_nhds.symm,(hd.congr_of_eventuallyEq he.symm).deriv⟩

theorem actualSU2KillingWronskianAmbient (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (γ : ℝ → Vec (QIndex 1)) (hγ : UnitGeodesic 3 F γ)
    (hγ0 : γ 0=baseX (by decide : 1≤1))
    (n u w : Vec (Fin 3)) (hn : dot n n=1) (hu : dot u u=1) (hw : dot w w=1)
    (hnu : dot n u=0) (hnw : dot n w=0) (hor : su2BodyCross u w=n)
    (hN0 : roundUnitMomentum F (γ 0) (deriv γ 0)=su2BodyRightLinear (γ 0) n) :
    let J := fun t => su2MovingKilling u (γ t)
    let K := fun t => su2MovingKilling w (γ t)
    let D := actualAmbientCovariant F γ J hγ hAtlas
    let E := actualAmbientCovariant F γ K hγ hAtlas
    ∀ t, actualJacobiMetricPair F γ D K t-actualJacobiMetricPair F γ J E t=
      -2/bodySupport F n := by
  let e := fromReal (baseX (by decide : 1≤1))
  let ξ := imag3 u
  let η := imag3 w
  let J := fun t => su2MovingKilling u (γ t)
  let K := fun t => su2MovingKilling w (γ t)
  let D := actualAmbientCovariant F γ J hγ hAtlas
  let E := actualAmbientCovariant F γ K hγ hAtlas
  have he : qHerm e e=Q4.one := qHermUnitFromSphere _ (quaternionicBaseXUnit _)
  have hξ : Q4.Imaginary ξ := imag3Imaginary u
  have hη : Q4.Imaginary η := imag3Imaginary w
  have hξ1 : Q4.sqNorm ξ=1 := (imag3Norm u).trans hu
  have hη1 : Q4.sqNorm η=1 := (imag3Norm w).trans hw
  have hJ : NormalJacobi 3 F γ J := actualSU2NormalKilling F hF hAtlas γ hγ hγ0 n u hu hnu hN0
  have hK : NormalJacobi 3 F γ K := actualSU2NormalKilling F hF hAtlas γ hγ hγ0 n w hw hnw hN0
  dsimp only
  intro t
  let C := actualCurveChosenChart hAtlas γ (fun r => (hγ.2.1 r).1) t
  have ht := actualCurveChosenChartMember hAtlas γ (fun r => (hγ.2.1 r).1) t
  let q := fun r => C.Y (γ r)
  let v := deriv q
  let j := fun r => fderiv ℝ C.Y (γ r) (J r)
  let k := fun r => fderiv ℝ C.Y (γ r) (K r)
  let L := chartEnergy F C
  let G := gMatrix L (q t) (v t)
  let N := sprayVerticalMatrix L (q t) (v t)
  let d := coordinateCovariantAt L q v j t
  let e' := coordinateCovariantAt L q v k t
  obtain ⟨hqt,hqs,hvel,hvt⟩ := geodesicChartVelocity F C γ hγ t ht
  have hq : HasDerivAt q (v t) t := (hqs.differentiableAt (by simp)).hasDerivAt
  have hv : HasDerivAt v ((-2:ℝ) • spray L (q t) (v t)) t := by
    have hd : ContDiffAt ℝ ∞ v t := (hqs.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
    have hvv : deriv v t = (-2:ℝ) • spray L (q t) (v t) := hγ.2.2 C t ht
    rw [←hvv]
    exact (hd.differentiableAt (by simp)).hasDerivAt
  obtain ⟨hj,hjd⟩ := actualChartKillingDerivativeAlong C F e ξ γ hγ t ht
  obtain ⟨hk,hkd⟩ := actualChartKillingDerivativeAlong C F e η γ hγ t ht
  change j t=chartPhaseGenerator C e ξ (q t) at hj
  change k t=chartPhaseGenerator C e η (q t) at hk
  change deriv j t=fderiv ℝ (chartPhaseGenerator C e ξ) (q t) (v t) at hjd
  change deriv k t=fderiv ℝ (chartPhaseGenerator C e η) (q t) (v t) at hkd
  have hd : d=deriv j t+matrixAct N (j t) := by
    unfold d coordinateCovariantAt
    rw [actualSprayVerticalMatrixAction F C (q t) (v t) (j t) hqt hvt]
  have he0 : e'=deriv k t+matrixAct N (k t) := by
    unfold e' coordinateCovariantAt
    rw [actualSprayVerticalMatrixAction F C (q t) (v t) (k t) hqt hvt]
  have hW := actualChartKillingWronskian F hF C e he ξ η hξ hξ1 hη hη1 q v t hqt hvt hq hv
  dsimp only at hW
  rw [←hj,←hk,←hjd,←hkd] at hW
  change bilinear G (deriv j t+matrixAct N (j t)) (k t) - bilinear G (j t) (deriv k t+matrixAct N (k t)) = _ at hW
  rw [←hd,←he0] at hW
  have hD := actualAmbientCovariantRegistration F C γ J hγ hJ hAtlas t ht
  have hE := actualAmbientCovariantRegistration F C γ K hγ hK hAtlas t ht
  change D t=fderiv ℝ C.X (q t) d at hD
  change E t=fderiv ℝ C.X (q t) e' at hE
  have hDK := actualChartPairAmbientRegistration F C γ hγ t ht d (k t)
  have hJE := actualChartPairAmbientRegistration F C γ hγ t ht (j t) e'
  have hLK : fderiv ℝ C.X (q t) (k t)=K t := chartJacobiLiftActual F C γ K hK t ht
  have hLJ : fderiv ℝ C.X (q t) (j t)=J t := chartJacobiLiftActual F C γ J hJ t ht
  change bilinear G d (k t)=fibreHessian F.F (γ t) (deriv γ t) (fderiv ℝ C.X (q t) d) (fderiv ℝ C.X (q t) (k t)) at hDK
  change bilinear G (j t) e'=fibreHessian F.F (γ t) (deriv γ t) (fderiv ℝ C.X (q t) (j t)) (fderiv ℝ C.X (q t) e') at hJE
  rw [←hD,hLK] at hDK
  rw [hLJ,←hE] at hJE
  change bilinear G d (k t)=actualJacobiMetricPair F γ D K t at hDK
  change bilinear G (j t) e'=actualJacobiMetricPair F γ J E t at hJE
  rw [hDK,hJE] at hW
  let B := localKillingBracket (chartPhaseGenerator C e ξ) (chartPhaseGenerator C e η) (q t)
  have hbase : C.X (q t)=γ t := C.rightInverse _ ht
  have hB := actualChartBracketPushforward C e he ξ η hξ hξ1 hη hη1 (q t) hqt
  rw [hbase] at hB
  have hBt : Tangent (γ t) (fderiv ℝ C.X (q t) B) := by
    rw [←hbase]
    exact C.tangentImage _ hqt _
  have hp := chartMomentumPairingActual F C (q t) (v t) B hqt hvt
  have heq : localMomentum L (q t) (v t) B=
      fderiv ℝ (energy F.F (γ t)) (deriv γ t) (fderiv ℝ C.X (q t) B) := by
    rw [hbase,hvel] at hp
    rw [←hp]
    unfold localMomentum
    rw [derivativeCoordinateExpansion]
    apply Finset.sum_congr rfl
    intro i hi
    unfold dY L
    ring
  change _ = localMomentum L (q t) (v t) B at hW
  unfold B at heq hBt
  unfold B at hW
  rw [heq,←primalMomentumPairing F _ _ _ (hγ.2.1 t).1 hBt,hB,
    actualSU2NormalizedBracketMomentum F hF hAtlas γ hγ hγ0 n u w hn hor hN0 t] at hW
  exact hW

end
end HomogeneousRanders
