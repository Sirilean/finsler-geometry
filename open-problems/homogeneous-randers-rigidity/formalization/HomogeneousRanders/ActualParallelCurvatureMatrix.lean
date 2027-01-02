import HomogeneousRanders.ActualSineIndexInequality

/-! Actual normal curvature matrix in the genuine parallel frame.
The readout is chart independent by the complete unit-curvature
intertwining already proved. Symmetry and trace use the actual
canonical operator and the genuine orthonormal frame. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set
open scoped BigOperators ContDiff

theorem actualUnitGeodesicShift {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (γ : ℝ→Vec ι) (hγ : UnitGeodesic n F γ) (a : ℝ) :
    UnitGeodesic n F (fun t=>γ (t+a)) := by
  refine ⟨hγ.1.comp (by fun_prop),?_,?_⟩
  · intro t
    rw [derivativeShift];exact hγ.2.1 (t+a)
  · intro C t ht
    let q := fun s=>C.Y (γ s)
    change deriv (deriv (fun s=>q (s+a))) t=_
    rw [show deriv (fun s=>q (s+a))=(fun s=>deriv q (s+a)) from funext (derivativeShift q a),derivativeShift]
    simpa [q,derivativeShift] using hγ.2.2 C (t+a) ht

theorem actualUnitCurvatureIntertwiningAt {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hAtlas : HasAtlas (ι:=ι) n)
    (γ : ℝ→Vec ι) (hγ : UnitGeodesic n F γ)
    (C D : SphereChart ι n) (t : ℝ)
    (hC : γ t∈C.X '' C.U) (hD : γ t∈D.X '' D.U) :
    let q := fun r=>C.Y (γ r)
    let Q := fun r=>D.Y (γ r)
    let v := deriv q
    let V := deriv Q
    let T := fderiv ℝ (sphereChartTransition C D) (q t)
    ∀ u,matrixAct (curvatureMatrix (chartEnergy F D) (Q t) (V t)) (T u)=
      T (matrixAct (curvatureMatrix (chartEnergy F C) (q t) (v t)) u) := by
  have hShift := actualUnitGeodesicShift F γ hγ t
  have h := actualUnitCurvatureIntertwining F hAtlas (fun r=>γ (r+t)) hShift C D
    (by simpa using hC) (by simpa using hD)
  simpa [derivativeShift (fun r => C.Y (γ r)) t 0,derivativeShift (fun r => D.Y (γ r)) t 0] using h

def actualFrameCurvatureChartRead {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (γ : ℝ→Vec (Fin (n+1))) (C : SphereChart (Fin (n+1)) n)
    (E : Fin (n-1)→ℝ→Vec (Fin (n+1))) (t : ℝ) : Matrix (Fin (n-1)) (Fin (n-1)) ℝ :=
  let q := C.Y (γ t)
  let v := deriv (fun r=>C.Y (γ r)) t
  let G := gMatrix (chartEnergy F C) q v
  let R := curvatureMatrix (chartEnergy F C) q v
  fun i j=>bilinear G (matrixAct R (fderiv ℝ C.Y (γ t) (E j t))) (fderiv ℝ C.Y (γ t) (E i t))

def actualFrameCurvature {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (γ : ℝ→Vec (Fin (n+1))) (hγ : UnitGeodesic n F γ)
    (hAtlas : HasAtlas (ι:=Fin (n+1)) n) (E : Fin (n-1)→ℝ→Vec (Fin (n+1)))
    (t : ℝ) : Matrix (Fin (n-1)) (Fin (n-1)) ℝ :=
  actualFrameCurvatureChartRead F γ (actualCurveChosenChart hAtlas γ (fun r=>(hγ.2.1 r).1) t) E t

theorem actualFrameCurvatureChartReadEq {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (γ : ℝ→Vec (Fin (n+1))) (hγ : UnitGeodesic n F γ)
    (hAtlas : HasAtlas (ι:=Fin (n+1)) n) (E : Fin (n-1)→ℝ→Vec (Fin (n+1)))
    (t : ℝ) (hE : ∀ i,Tangent (γ t) (E i t))
    (C D : SphereChart (Fin (n+1)) n) (hC : γ t∈C.X '' C.U) (hD : γ t∈D.X '' D.U) :
    actualFrameCurvatureChartRead F γ C E t=actualFrameCurvatureChartRead F γ D E t := by
  let q := C.Y (γ t)
  let Q := D.Y (γ t)
  let v := deriv (fun r=>C.Y (γ r)) t
  let V := deriv (fun r=>D.Y (γ r)) t
  let T := fderiv ℝ (sphereChartTransition C D) q
  let e := fun i=>fderiv ℝ C.Y (γ t) (E i t)
  let d := fun i=>fderiv ℝ D.Y (γ t) (E i t)
  have hq := chartInverseInDomain C _ hC
  have hQ := chartInverseInDomain D _ hD
  have hX : C.X q=γ t := C.rightInverse _ hC
  have hY : D.X Q=γ t := D.rightInverse _ hD
  have he : ∀ i,fderiv ℝ C.X q (e i)=E i t := by
    intro i;unfold e;rw [←hX]
    exact chartDifferentialInverseOnTangent C q _ hq (hX ▸ hE i)
  have hd : ∀ i,fderiv ℝ D.X Q (d i)=E i t := by
    intro i;unfold d;rw [←hY]
    exact chartDifferentialInverseOnTangent D Q _ hQ (hY ▸ hE i)
  have hT : ∀ u,fderiv ℝ D.X Q (T u)=fderiv ℝ C.X q u := by
    intro u
    have h := actualChartTransitionTangentLift C D q u hq (by rwa [hX])
    change fderiv ℝ D.X (sphereChartTransition C D q) (T u)=_ at h
    rwa [show sphereChartTransition C D q=Q by unfold sphereChartTransition Q;rw [hX]] at h
  have hTe : ∀ i,T (e i)=d i := by
    intro i
    apply chartTangentInjective D Q hQ
    rw [hT,he,hd]
  ext i j
  let RC := curvatureMatrix (chartEnergy F C) q v
  let RD := curvatureMatrix (chartEnergy F D) Q V
  have hR := actualUnitCurvatureIntertwiningAt F hAtlas γ hγ C D t hC hD (e j)
  change matrixAct RD (T (e j))=T (matrixAct RC (e j)) at hR
  have h1 := actualChartPairAmbientRegistration F C γ hγ t hC (matrixAct RC (e j)) (e i)
  have h2 := actualChartPairAmbientRegistration F D γ hγ t hD (matrixAct RD (d j)) (d i)
  dsimp only at h2
  rw [←hTe j,←hTe i,hR,hT,hT] at h2
  rw [←hR,hTe,hTe] at h2
  exact h1.trans h2.symm

theorem actualFrameCurvatureRegistration {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (γ : ℝ→Vec (Fin (n+1))) (hγ : UnitGeodesic n F γ)
    (hAtlas : HasAtlas (ι:=Fin (n+1)) n) (E : Fin (n-1)→ℝ→Vec (Fin (n+1)))
    (t : ℝ) (hE : ∀ i,Tangent (γ t) (E i t))
    (C : SphereChart (Fin (n+1)) n) (hC : γ t∈C.X '' C.U) :
    actualFrameCurvature F γ hγ hAtlas E t=actualFrameCurvatureChartRead F γ C E t :=
  actualFrameCurvatureChartReadEq F γ hγ hAtlas E t hE _ C
    (actualCurveChosenChartMember hAtlas γ _ t) hC

theorem actualFrameCurvatureSymmetric {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (γ : ℝ→Vec (Fin (n+1))) (hγ : UnitGeodesic n F γ)
    (hAtlas : HasAtlas (ι:=Fin (n+1)) n) (E : Fin (n-1)→ℝ→Vec (Fin (n+1)))
    (t : ℝ) :
    (actualFrameCurvature F γ hγ hAtlas E t).transpose=actualFrameCurvature F γ hγ hAtlas E t := by
  let C := actualCurveChosenChart hAtlas γ (fun r=>(hγ.2.1 r).1) t
  have hC := actualCurveChosenChartMember hAtlas γ (fun r=>(hγ.2.1 r).1) t
  let q := fun r=>C.Y (γ r)
  let v := deriv q
  let L := chartEnergy F C
  let G := gMatrix L (q t) (v t)
  let R := curvatureMatrix L (q t) (v t)
  obtain ⟨hqt,hqs,_,hvt⟩ := geodesicChartVelocity F C γ hγ t hC
  have hq := (hqs.differentiableAt (by simp)).hasDerivAt
  have hv : HasDerivAt v ((-2:ℝ) • spray L (q t) (v t)) t := by
    have hvs : ContDiffAt ℝ ∞ v t := (hqs.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
    have eq : deriv v t = (-2:ℝ) • spray L (q t) (v t) := hγ.2.2 C t hC
    rw [←eq]; exact (hvs.differentiableAt (by simp)).hasDerivAt
  have hG := actualChartMetricSymmetric F C (q t) (v t) hqt hvt
  have hGR := actualCanonicalCurvatureSelfAdjointAlongGeodesic F C q v t hqt hvt hq hv
  have hSym : ∀ u w,bilinear G (matrixAct R u) w=bilinear G (matrixAct R w) u := by
    intro u w
    rw [bilinearSymmetric G hG _ w,bilinearSymmetric G hG _ u,
      bilinearMatrixPairing,bilinearMatrixPairing,←matrixActMulActual,←matrixActMulActual]
    rw [←bilinearMatrixPairing,←bilinearMatrixPairing]
    exact bilinearSymmetric (G*R) hGR w u
  ext i j
  exact hSym _ _

theorem actualFrameCurvatureContinuousOn {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (γ : ℝ→Vec (Fin (n+1))) (hγ : UnitGeodesic n F γ)
    (hAtlas : HasAtlas (ι:=Fin (n+1)) n) (E : Fin (n-1)→ℝ→Vec (Fin (n+1)))
    (T : ℝ) (hE : ∀ i t,t∈Icc 0 T→Tangent (γ t) (E i t))
    (hEc : ∀ i,ContinuousOn (E i) (Icc 0 T)) (i j : Fin (n-1)) :
    ContinuousOn (fun t=>actualFrameCurvature F γ hγ hAtlas E t i j) (Icc 0 T) := by
  intro t ht
  let C := actualCurveChosenChart hAtlas γ (fun r=>(hγ.2.1 r).1) t
  have hC := actualCurveChosenChartMember hAtlas γ (fun r=>(hγ.2.1 r).1) t
  let q := fun r=>C.Y (γ r)
  let v := deriv q
  obtain ⟨hqt,hqs,_,hvt⟩ := geodesicChartVelocity F C γ hγ t hC
  have hvs : ContDiffAt ℝ ∞ v t := (hqs.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  have hG : ∀ a b,ContinuousAt (fun r=>gMatrix (chartEnergy F C) (q r) (v r) a b) t := fun a b=>
    ((localGMatrixEntriesSmooth (chartEnergy F C) (q t) (v t)
      (actualChartEnergyJointSmooth F C (q t) (v t) hqt hvt) a b).comp (f := fun r => (q r,v r)) t (hqs.prodMk hvs)).continuousAt
  have hR : ∀ a b,ContinuousAt (fun r=>curvatureMatrix (chartEnergy F C) (q r) (v r) a b) t := fun a b=>
    ((actualCurvatureEntriesSmooth F C (q t) (v t) hqt hvt a b).comp (f := fun r => (q r,v r)) t (hqs.prodMk hvs)).continuousAt
  have hY := C.smoothY.contDiffAt (C.YdomainOpen.mem_nhds (C.imageInYdomain hC))
  have hD := ((hY.fderiv_right (m := ∞) (by simp)).comp t hγ.1.contDiffAt).continuousAt
  have hEi : ContinuousWithinAt (fun r=>fderiv ℝ C.Y (γ r) (E i r)) (Icc 0 T) t :=
    hD.continuousWithinAt.clm_apply (hEc i t ht)
  have hEj : ContinuousWithinAt (fun r=>fderiv ℝ C.Y (γ r) (E j r)) (Icc 0 T) t :=
    hD.continuousWithinAt.clm_apply (hEc j t ht)
  have hF : ContinuousWithinAt (fun r=>actualFrameCurvatureChartRead F γ C E r i j) (Icc 0 T) t := by
    unfold actualFrameCurvatureChartRead bilinear matrixAct
    unfold ContinuousWithinAt
    dsimp only
    apply tendsto_finset_sum
    intro a _
    apply tendsto_finset_sum
    intro b _
    refine ((hG a b).continuousWithinAt.tendsto.mul ?_).mul (tendsto_pi_nhds.mp hEi.tendsto b)
    apply tendsto_finset_sum
    intro l _
    exact (hR a l).continuousWithinAt.tendsto.mul (tendsto_pi_nhds.mp hEj.tendsto l)
  obtain ⟨U,hU,hCU⟩ := C.relativelyOpen
  have htU : γ t∈U := by rw [hCU] at hC;exact hC.1
  have he : (fun r=>actualFrameCurvature F γ hγ hAtlas E r i j)=ᶠ[nhdsWithin t (Icc 0 T)]
      (fun r=>actualFrameCurvatureChartRead F γ C E r i j) := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds
      (hγ.1.continuous.continuousAt.eventually (hU.mem_nhds htU))] with r hr hrU
    have hCr : γ r∈C.X '' C.U := by rw [hCU];exact ⟨hrU,(hγ.2.1 r).1⟩
    exact congrFun (congrFun (actualFrameCurvatureRegistration F γ hγ hAtlas E r (fun i=>hE i r hr) C hCr) i) j
  exact hF.congr_of_eventuallyEq he
    (congrFun (congrFun (actualFrameCurvatureRegistration F γ hγ hAtlas E t (fun i=>hE i t ht) C hC) i) j)

end
end HomogeneousRanders
