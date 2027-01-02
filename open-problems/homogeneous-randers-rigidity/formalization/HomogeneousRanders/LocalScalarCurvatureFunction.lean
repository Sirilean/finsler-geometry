import HomogeneousRanders.LocalScalarJacobi

/-!
# Smooth scalar normal curvature along the actual local geodesic

Use one genuine nonzero normal direction at the initial state,
project it to the changing normal plane, and evaluate the actual
curvature quadratic form on that direction. This yields a smooth
local scalar function which equals the scalar normal eigenvalue.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open scoped BigOperators

theorem actualCurvatureEntriesSmooth {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q v : Vec (Fin n))
    (hq : q∈C.U) (hv : v≠0) (i j : Fin n) :
    ContDiffAt ℝ ∞
      (fun z : Vec (Fin n) × Vec (Fin n) => curvatureMatrix (chartEnergy F C) z.1 z.2 i j)
      (q,v) := by
  let L := chartEnergy F C
  have hs := actualCanonicalSpraySmooth F C q v hq hv
  have hS : ∀ i, ContDiffAt ℝ ∞ (Function.uncurry (sprayComp L i)) (q,v) :=
    fun i => (contDiffAt_pi.1 hs) i
  have hX := localSmoothPartialX (sprayComp L i) q v (hS i) j
  have hY : ∀ i j, ContDiffAt ℝ ∞
      (Function.uncurry (fun a b => dY (sprayComp L i) a b j)) (q,v) :=
    fun i j => localSmoothPartialY (sprayComp L i) q v (hS i) j
  have hYX : ∀ k, ContDiffAt ℝ ∞
      (Function.uncurry (fun a b => dX (fun p w => dY (sprayComp L i) p w j) a b k)) (q,v) :=
    fun k => localSmoothPartialX _ q v (hY i j) k
  have hYY : ∀ k, ContDiffAt ℝ ∞
      (Function.uncurry (fun a b => dY (fun p w => dY (sprayComp L i) p w j) a b k)) (q,v) :=
    fun k => localSmoothPartialY _ q v (hY i j) k
  unfold curvatureMatrix
  fun_prop

/-- Construct a nonzero G-normal direction from two independent
coordinate basis vectors. -/
theorem positiveNormalExists {n : ℕ} (hn : 2≤n)
    (G : Matrix (Fin n) (Fin n) ℝ) (v : Vec (Fin n)) (hv : v≠0)
    (hpos : ∀ u, u≠0 → 0<bilinear G u u) :
    ∃ u, u≠0 ∧ bilinear G v u=0 := by
  have hgv := hpos v hv
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let proj := fun w : Vec (Fin n) => w-(bilinear G v w/bilinear G v v) • v
  have hnrm : ∀ w, bilinear G v (proj w)=0 := by
    intro w
    unfold proj
    rw [show bilinear G v (w-(bilinear G v w/bilinear G v v) • v)=
      bilinear G v w-(bilinear G v w/bilinear G v v)*bilinear G v v by
      generalize bilinear G v w / bilinear G v v = c
      unfold bilinear
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      ring]
    rw [div_mul_cancel₀ _ hgv.ne',sub_self]
  by_cases hi : proj (localBasis i)≠0
  · exact ⟨proj (localBasis i),hi,hnrm _⟩
  by_cases hj : proj (localBasis j)≠0
  · exact ⟨proj (localBasis j),hj,hnrm _⟩
  push_neg at hi hj
  let a := bilinear G v (localBasis i)/bilinear G v v
  let b := bilinear G v (localBasis j)/bilinear G v v
  have hai : localBasis i=a • v := sub_eq_zero.mp hi
  have hbj : localBasis j=b • v := sub_eq_zero.mp hj
  have hij : i≠j := by intro h; have := congrArg Fin.val h; simp [i,j] at this
  have ha := congrFun hai i
  have hb := congrFun hbj j
  have hcross := congrFun hai j
  simp [localBasis,hij.symm] at ha hb hcross
  have hane : a≠0 := by intro h; rw [h,zero_mul] at ha; norm_num at ha
  have hvj : v j=0 := hcross.resolve_left hane
  rw [hvj,mul_zero] at hb
  norm_num at hb

/-- Actual local scalar eigenvalue equals the quadratic value on a
chosen nonzero normal vector; no scalar coefficient is stipulated. -/
def normalCurvatureCoefficient {n : ℕ}
    (L : LocalL n) (q v u : Vec (Fin n)) : ℝ :=
  bilinear (gMatrix L q v) (matrixAct (curvatureMatrix L q v) u) u/
    bilinear (gMatrix L q v) u u

theorem localNormalCurvatureSmooth {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q v u : Vec (Fin n))
    (hq : q∈C.U) (hv : v≠0) (hu : u≠0) :
    ContDiffAt ℝ ∞
      (fun z : (Vec (Fin n) × Vec (Fin n)) × Vec (Fin n) =>
        normalCurvatureCoefficient (chartEnergy F C) z.1.1 z.1.2 z.2)
      ((q,v),u) := by
  let L := chartEnergy F C
  have hg := localGMatrixEntriesSmooth L q v (actualChartEnergyJointSmooth F C q v hq hv)
  have hr := actualCurvatureEntriesSmooth F C q v hq hv
  have hp : 0<bilinear (gMatrix L q v) u u := actualChartMatrixPositive F C q v u hq hv hu
  have hm : ∀ i j, ContDiffAt ℝ ∞
      (fun z : (Vec (Fin n) × Vec (Fin n)) × Vec (Fin n) => gMatrix L z.1.1 z.1.2 i j)
      ((q,v),u) := fun i j => (hg i j).comp ((q,v),u) contDiffAt_fst
  have hR : ∀ i j, ContDiffAt ℝ ∞
      (fun z : (Vec (Fin n) × Vec (Fin n)) × Vec (Fin n) => curvatureMatrix L z.1.1 z.1.2 i j)
      ((q,v),u) := fun i j => (hr i j).comp ((q,v),u) contDiffAt_fst
  unfold normalCurvatureCoefficient
  apply ContDiffAt.div
  · unfold bilinear matrixAct; fun_prop
  · unfold bilinear; fun_prop
  · exact ne_of_gt hp

end
end HomogeneousRanders
