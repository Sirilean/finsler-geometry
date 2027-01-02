import HomogeneousRanders.CanonicalSprayHomogeneity

/-!
# The actual canonical curvature annihilates the radial velocity

Differentiate the true Euler identity N v=2G along the canonical
geodesic q'=v, v'=-2G. The curvature formula then cancels exactly:
R v=2G_x v-N'v-N²v=0. Together with self-adjointness, this provides
the actual normal preservation needed by scalar flag polarization.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped BigOperators

theorem canonicalSprayEntryAlongGeodesic {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (q v : ℝ → Vec (Fin n)) (t : ℝ) (i : Fin n)
    (hqt : q t∈C.U) (hvt : v t≠0)
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v ((-2:ℝ) • spray (chartEnergy F C) (q t) (v t)) t) :
    let L := chartEnergy F C
    HasDerivAt (fun s => spray L (q s) (v s) i)
      (matrixAct (sprayBaseMatrix L (q t) (v t)) (v t) i+
        matrixAct (sprayVerticalMatrix L (q t) (v t))
          ((-2:ℝ) • spray L (q t) (v t)) i) t := by
  let L := chartEnergy F C
  let f := fun z : Vec (Fin n) × Vec (Fin n) => spray L z.1 z.2 i
  have hs := (contDiffAt_pi.1 (actualCanonicalSpraySmooth F C (q t) (v t) hqt hvt)) i
  have hf : DifferentiableAt ℝ f (q t,v t) := hs.differentiableAt (by simp)
  have hd := hf.hasFDerivAt.comp_hasDerivAt t (hq.prodMk hv)
  rw [splitProductDerivative f (q t) (v t) _ _ hf,
    derivativeCoordinateExpansion,derivativeCoordinateExpansion] at hd
  convert hd using 1
  unfold f sprayBaseMatrix sprayVerticalMatrix matrixAct dX dY sprayComp
  apply congrArg₂ (·+·) <;> apply Finset.sum_congr rfl <;> intro j hj <;> ring

theorem actualCanonicalRadialCurvatureAlongGeodesic {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (q v : ℝ → Vec (Fin n)) (t : ℝ)
    (hqt : q t∈C.U) (hvt : v t≠0)
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v ((-2:ℝ) • spray (chartEnergy F C) (q t) (v t)) t) :
    matrixAct (curvatureMatrix (chartEnergy F C) (q t) (v t)) (v t)=0 := by
  let L := chartEnergy F C
  let N := fun s => sprayVerticalMatrix L (q s) (v s)
  let G := fun s => spray L (q s) (v s)
  let Nd := sprayVerticalRate L (q t) (v t)
  let B := sprayBaseMatrix L (q t) (v t)
  have hs := actualCanonicalSpraySmooth F C (q t) (v t) hqt hvt
  have hN : ∀ i j, HasDerivAt (fun s => N s i j) (Nd i j) t :=
    fun i j => verticalEntryDerivativeAlongGeodesic L q v t i j hq hv
      ((localSmoothPartialY (sprayComp L i) (q t) (v t) ((contDiffAt_pi.1 hs) i) j).differentiableAt (by simp))
  have hG : ∀ i, HasDerivAt (fun s => G s i)
      (matrixAct B (v t) i+matrixAct (N t) ((-2:ℝ) • G t) i) t :=
    fun i => canonicalSprayEntryAlongGeodesic F C q v t i hqt hvt hq hv
  have hvi : ∀ j, HasDerivAt (fun s => v s j) (((-2:ℝ) • G t) j) t :=
    fun j => (ContinuousLinearMap.proj j : Vec (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hv
  have hnearQ : ∀ᶠ s in nhds t, q s∈C.U :=
    hq.continuousAt.eventually (C.openU.mem_nhds hqt)
  have hnearV : ∀ᶠ s in nhds t, v s≠0 :=
    hv.continuousAt.eventually (isOpen_compl_singleton.mem_nhds hvt)
  have hEq : ∀ i, (fun s => 2*G s i) =ᶠ[nhds t]
      (fun s => ∑ j, N s i j*v s j) := by
    intro i
    filter_upwards [hnearQ,hnearV] with s hQs hVs
    exact (congrFun (actualCanonicalSprayEuler F C (q s) (v s) hQs hVs) i).symm
  have hNdv : matrixAct Nd (v t)+matrixAct (N t) ((-2:ℝ) • G t)=
      (2:ℝ) • (matrixAct B (v t)+matrixAct (N t) ((-2:ℝ) • G t)) := by
    funext i
    have hsum := HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ => (hN i j).mul (hvi j))
    have hright := (hG i).const_mul 2
    have he := hsum.unique (hright.congr_of_eventuallyEq (hEq i).symm)
    simpa [matrixAct,Finset.sum_add_distrib] using he
  have hNv : matrixAct (N t) (v t)=(2:ℝ) • G t :=
    actualCanonicalSprayEuler F C (q t) (v t) hqt hvt
  rw [actualCanonicalCurvatureDecomposition,matrixActSubActual,matrixActSubActual,
    matrixActSmulActual,matrixActMulActual,hNv,matrixActSmulVector]
  change (2:ℝ) • matrixAct B (v t)-matrixAct Nd (v t)-
    (2:ℝ) • matrixAct (N t) (G t)=0
  rw [matrixActSmulVector,smul_add,smul_smul] at hNdv
  funext i
  have he := congrFun hNdv i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at he
  simp only [Pi.sub_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
  linarith

/-- The actual scalar flag equation is scalar on the genuine normal
plane along the original unit geodesic in a chart, using actual
self-adjointness and the radial kernel. -/
theorem actualScalarNormalOperatorAlongGeodesic {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (q v : ℝ → Vec (Fin n)) (t : ℝ)
    (hqt : q t∈C.U) (hvt : v t≠0)
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v ((-2:ℝ) • spray (chartEnergy F C) (q t) (v t)) t)
    (hK : FlagEquation (chartEnergy F C) (q t) (v t) (0:ℝ) ∨
      ∃ κ, FlagEquation (chartEnergy F C) (q t) (v t) κ) :
    ∃ κ : ℝ, ∀ u,
      bilinear (gMatrix (chartEnergy F C) (q t) (v t)) (v t) u=0 →
      matrixAct (curvatureMatrix (chartEnergy F C) (q t) (v t)) u=κ • u := by
  let L := chartEnergy F C
  let G := gMatrix L (q t) (v t)
  let R := curvatureMatrix L (q t) (v t)
  let y := v t
  have hG : G.transpose=G := actualChartMetricSymmetric F C (q t) (v t) hqt hvt
  have hGR : (G*R).transpose=G*R :=
    actualCanonicalCurvatureSelfAdjointAlongGeodesic F C q v t hqt hvt hq hv
  have hRy : matrixAct R y=0 := actualCanonicalRadialCurvatureAlongGeodesic F C q v t hqt hvt hq hv
  have hself : ∀ u w, bilinear G (matrixAct R u) w=bilinear G u (matrixAct R w) := by
    intro u w
    rw [bilinearSymmetric G hG (matrixAct R u) w,bilinearMatrixPairing,bilinearMatrixPairing,
      ←matrixActMulActual,←matrixActMulActual]
    rw [←bilinearMatrixPairing,←bilinearMatrixPairing]
    exact bilinearSymmetric (G*R) hGR _ _
  have hnormal : ∀ u, bilinear G y u=0 → bilinear G y (matrixAct R u)=0 := by
    intro u hu
    rw [←hself y u,hRy]
    simp [bilinear]
  have hpos : ∀ u, u≠0 → 0<bilinear G u u :=
    fun u hu => actualChartMatrixPositive F C (q t) (v t) u hqt hvt hu
  have hk : ∃ κ, FlagEquation L (q t) y κ := hK.elim (fun h => ⟨0,h⟩) id
  obtain ⟨κ,hflag⟩ := hk
  exact ⟨κ*(2*L (q t) y),scalarNormalOperator G R y _ hG hpos hself hnormal hflag⟩

end
end HomogeneousRanders
