import HomogeneousRanders.ActualAngularJacobiNormalField

/-! First geometric step for the canonical contact measure.
The form is the literal ambient fibre momentum paired with a
variation of the base point; preservation is proved along every
actual unit-state curve by Euler--Lagrange and the differentiated
unit energy. The local exterior derivative is also nondegenerate
on its actual contact hyperplane. A global contact-volume measure
still requires chart gluing and the exterior-product density. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set
open scoped BigOperators ContDiff

def actualHilbertForm {ι : Type*} [Fintype ι] (F : SphereMetric ι)
    (z u : Vec ι×Vec ι) : ℝ :=
  fderiv ℝ (energy F.F z.1) z.2 u.1

theorem actualHilbertFormFlowPreserved {ι : Type*} [Fintype ι] {n : ℕ}
    {F : SphereMetric ι} {hAtlas : HasAtlas (ι:=ι) n}
    (P : ActualUnitFlowFamily F hAtlas) (z u : Vec ι×Vec ι)
    (hz : z∈finslerUnitTangentLocus F)
    (c : ℝ→Vec ι×Vec ι) (hc0 : c 0=z) (hc : HasDerivAt c u 0)
    (hcK : ∀ᶠ s in nhds 0,c s∈finslerUnitTangentLocus F) (t : ℝ) :
    actualHilbertForm F (P.flow z t) (actualFamilyVariation P z u t)=
      actualHilbertForm F z u := by
  let h := fun t=>actualHilbertForm F (P.flow z t) (actualFamilyVariation P z u t)
  have hd : ∀ t,HasDerivAt h 0 t :=
    actualAngularVariationMomentumDerivative P z u hz c hc0 hc hcK
  have he := zeroDerivativeGlobal h hd t 0
  change actualHilbertForm F (P.flow z t) (actualFamilyVariation P z u t)=
    actualHilbertForm F (P.flow z 0) (actualFamilyVariation P z u 0) at he
  rwa [P.initial,actualFamilyVariationInitial] at he

def actualChartHilbert {n : ℕ} (L : LocalL n) (q v a _b : Vec (Fin n)) : ℝ :=
  dot (fun i=>dY L q v i) a

def actualChartHilbertDerivative {n : ℕ} (L : LocalL n)
    (q v a b c _d : Vec (Fin n)) : ℝ :=
  dot (matrixAct (mixedXY L q v) a+matrixAct (gMatrix L q v) b) c

def actualChartContactTwoForm {n : ℕ} (L : LocalL n)
    (q v a b c d : Vec (Fin n)) : ℝ :=
  actualChartHilbertDerivative L q v a b c d-
    actualChartHilbertDerivative L q v c d a b

theorem actualChartHilbertDerivativeReadout {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q v a b c d : Vec (Fin n))
    (hq : q∈C.U) (hv : v≠0) :
    HasDerivAt (fun t : ℝ=>actualChartHilbert (chartEnergy F C) (q+t • a) (v+t • b) c d)
      (actualChartHilbertDerivative (chartEnergy F C) q v a b c d) 0 := by
  let L := chartEnergy F C
  have hL := actualChartEnergyJointSmooth F C q v hq hv
  have hD : ∀ i,HasDerivAt (fun t : ℝ=>dY L (q+t • a) (v+t • b) i)
      ((matrixAct (mixedXY L q v) a+matrixAct (gMatrix L q v) b) i) 0 := by
    intro i
    let f := fun z : Vec (Fin n)×Vec (Fin n)=>dY L z.1 z.2 i
    have hF := (localSmoothPartialY L q v hL i).differentiableAt (by simp)
    have hline : HasDerivAt (fun t : ℝ=>(q+t • a,v+t • b)) (a,b) 0 :=
      (affineHasDerivAt q a 0).prodMk (affineHasDerivAt v b 0)
    have hF' : HasFDerivAt f (fderiv ℝ f (q,v)) ((q+(0:ℝ) • a,v+(0:ℝ) • b)) := by
      simpa using hF.hasFDerivAt
    have hD := hF'.comp_hasDerivAt 0 hline
    rw [splitProductDerivative f q v a b hF,derivativeCoordinateExpansion,
      derivativeCoordinateExpansion] at hD
    simpa [mul_comm,f,mixedXY,gMatrix,matrixAct,Pi.add_apply] using hD
  have hh := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>(hD i).mul_const (c i))
  simpa [actualChartHilbert,actualChartHilbertDerivative,dot] using hh

/-- On an actual unit-energy level, the kernel of the Hilbert form
inside the energy tangent hyperplane has nondegenerate dα.
Two explicitly chosen test directions suffice; no determinant
certificate or generic symplectic theorem is assumed. -/
theorem actualChartContactKernelNondegenerate {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q v a b : Vec (Fin n))
    (hq : q∈C.U) (hv : v≠0)
    (hunit : F.F (C.X q) (fderiv ℝ C.X q v)=1)
    (hα : actualChartHilbert (chartEnergy F C) q v a b=0)
    (hE : dot (fun i=>dX (chartEnergy F C) q v i) a+
      dot (fun i=>dY (chartEnergy F C) q v i) b=0)
    (hzero : ∀ c d,actualChartHilbert (chartEnergy F C) q v c d=0→
      dot (fun i=>dX (chartEnergy F C) q v i) c+
      dot (fun i=>dY (chartEnergy F C) q v i) d=0→
      actualChartContactTwoForm (chartEnergy F C) q v a b c d=0) :
    a=0 ∧ b=0 := by
  let L := chartEnergy F C
  let p := fun i=>dY L q v i
  let m := fun i=>dX L q v i
  let G := gMatrix L q v
  have hpv : dot p v=1 := by
    have h := actualChartEnergyEuler F C q v hq hv
    change dot p v=2*L q v at h
    rw [h]
    simp [L,chartEnergy,energy,hunit]
  change dot p a=0 at hα
  have ha : a=0 := by
    by_contra hane
    have he := hzero 0 a (by simp [actualChartHilbert,dot])
      (by change dot m 0+dot p a=0;simpa [dot] using hα)
    have hh : bilinear G a a=0 := by
      change dot (matrixAct (mixedXY L q v) a+matrixAct G b) 0-
        dot (matrixAct (mixedXY L q v) 0+matrixAct G a) a=0 at he
      rw [show matrixAct (mixedXY L q v) 0=0 from by ext i;simp [matrixAct],
        zero_add] at he
      have hD : dot (matrixAct G a) a=0 := by
        simpa [dot] using he
      rw [bilinearMatrixPairing,dotSwapActual]
      exact hD
    exact (actualChartMatrixPositive F C q v a hq hv hane).ne' hh
  have hpb : dot p b=0 := by
    change dot m a+dot p b=0 at hE
    simpa [ha,dot] using hE
  let d := -(dot m b) • v
  have hE' : dot m b+dot p d=0 := by
    rw [show dot p d=-(dot m b)*dot p v from dotSmulRight p v _,hpv]
    ring
  have he := hzero b d hpb hE'
  have hb : b=0 := by
    by_contra hbne
    change dot (matrixAct (mixedXY L q v) a+matrixAct G b) b-
      dot (matrixAct (mixedXY L q v) b+matrixAct G d) a=0 at he
    rw [ha] at he
    have hD : dot (matrixAct G b) b=0 := by
      simpa [matrixAct,dot] using he
    have hP := actualChartMatrixPositive F C q v b hq hv hbne
    rw [bilinearMatrixPairing,dotSwapActual,hD] at hP
    exact (lt_irrefl 0) hP
  exact ⟨ha,hb⟩

end
end HomogeneousRanders
