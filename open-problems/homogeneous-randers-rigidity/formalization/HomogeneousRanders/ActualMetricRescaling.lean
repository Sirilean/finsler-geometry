import HomogeneousRanders.ActualNavigationCentralizer
import HomogeneousRanders.CanonicalSprayHomogeneity

/-! Constant metric normalization is performed on the actual
SphereMetric, its actual coordinate energy and canonical spray.
Multiplication of the norm by s>0 multiplies the Hessian and
energy by s², leaves the spray and curvature matrix unchanged,
and divides flag curvature by s². Its dual support divides by s.
No geometric scale identity is used as an unproved theorem. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff BigOperators
open Set Filter Topology

theorem actualFderivConstMulNonzero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E→ℝ) (x : E) (c : ℝ) (hc : c≠0) :
    fderiv ℝ (fun y=>c*f y) x=c • fderiv ℝ f x := by
  by_cases h : DifferentiableAt ℝ f x
  · exact (h.hasFDerivAt.const_mul c).fderiv
  · have hn : ¬DifferentiableAt ℝ (fun y=>c*f y) x := by
      intro hd
      have h' := hd.const_mul c⁻¹
      have he : (fun y=>c⁻¹*(c*f y))=f := by
        funext y
        rw [←mul_assoc,inv_mul_cancel₀ hc,one_mul]
      rw [he] at h'
      exact h h'
    rw [fderiv_zero_of_not_differentiableAt hn,fderiv_zero_of_not_differentiableAt h,smul_zero]

theorem actualFderivConstSmulNonzero {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E→G) (x : E) (c : ℝ) (hc : c≠0) :
    fderiv ℝ (fun y=>c • f y) x=c • fderiv ℝ f x := by
  by_cases h : DifferentiableAt ℝ f x
  · exact (h.hasFDerivAt.const_smul c).fderiv
  · have hn : ¬DifferentiableAt ℝ (fun y=>c • f y) x := by
      intro hd
      have h' := hd.const_smul c⁻¹
      have he : (fun y=>c⁻¹ • (c • f y))=f := by
        funext y
        rw [smul_smul,inv_mul_cancel₀ hc,one_smul]
      change DifferentiableAt ℝ (fun y => c⁻¹ • (c • f y)) x at h'
      rw [he] at h'
      exact h h'
    rw [fderiv_zero_of_not_differentiableAt hn,fderiv_zero_of_not_differentiableAt h,smul_zero]

theorem actualEnergyMetricScale {ι : Type*} [Fintype ι]
    (F : Vec ι→Vec ι→ℝ) (s : ℝ) (x y : Vec ι) :
    energy (fun x y=>s*F x y) x y=s^2*energy F x y := by unfold energy;ring

theorem actualFibreHessianMetricScale {ι : Type*} [Fintype ι]
    (F : Vec ι→Vec ι→ℝ) (s : ℝ) (hs : 0<s) (x y u v : Vec ι) :
    fibreHessian (fun x y=>s*F x y) x y u v=s^2*fibreHessian F x y u v := by
  have hE : energy (fun x y=>s*F x y) x=(fun z=>s^2*energy F x z) :=
    funext (actualEnergyMetricScale F s x)
  have hD : fderiv ℝ (energy (fun x y=>s*F x y) x)=
      (fun z=>s^2 • fderiv ℝ (energy F x) z) := by
    funext z
    rw [hE,actualFderivConstMulNonzero _ _ _ (pow_ne_zero 2 hs.ne')]
  unfold fibreHessian
  rw [hD,actualFderivConstSmulNonzero (fderiv ℝ (energy F x)) y (s^2) (pow_ne_zero 2 hs.ne')]
  rfl

def actualScaledSphereMetric {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (s : ℝ) (hs : 0<s) : SphereMetric ι where
  F := fun x y=>s*F.F x y
  smoothSlit := contDiffOn_const.mul F.smoothSlit
  zero := fun x hx=>by rw [F.zero x hx,mul_zero]
  positive := fun x y hx hy hne=>mul_pos hs (F.positive x y hx hy hne)
  posHomogeneous := fun x y a hx hy ha=>by rw [F.posHomogeneous x y a hx hy ha];ring
  strongConvex := fun x y u hx hy hne hu hune=>by
    rw [actualFibreHessianMetricScale F.F s hs]
    exact mul_pos (sq_pos_of_pos hs) (F.strongConvex x y u hx hy hne hu hune)

theorem actualScaledSphereMetricEnergy {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (s : ℝ) (hs : 0<s) (C : SphereChart ι n) :
    chartEnergy (actualScaledSphereMetric F s hs) C=
      (fun q v=>s^2*chartEnergy F C q v) := by
  funext q v
  exact actualEnergyMetricScale F.F s _ _

theorem chartDXMetricScale {n : ℕ} (L : LocalL n) (c : ℝ) (hc : c≠0)
    (q v : Vec (Fin n)) (i : Fin n) :
    dX (fun q v=>c*L q v) q v i=c*dX L q v i := by
  unfold dX
  rw [actualFderivConstMulNonzero _ _ c hc]
  rfl

theorem chartDYMetricScale {n : ℕ} (L : LocalL n) (c : ℝ) (hc : c≠0)
    (q v : Vec (Fin n)) (i : Fin n) :
    dY (fun q v=>c*L q v) q v i=c*dY L q v i := by
  unfold dY
  rw [actualFderivConstMulNonzero _ _ c hc]
  rfl

theorem chartGMetricScale {n : ℕ} (L : LocalL n) (c : ℝ) (hc : c≠0)
    (q v : Vec (Fin n)) :
    gMatrix (fun q v=>c*L q v) q v=c • gMatrix L q v := by
  ext i j
  unfold gMatrix
  simp only [chartDYMetricScale L c hc]
  rw [actualFderivConstMulNonzero _ _ c hc]
  rfl

theorem chartMixedMetricScale {n : ℕ} (L : LocalL n) (c : ℝ) (hc : c≠0)
    (q v : Vec (Fin n)) (i j : Fin n) :
    mixedXY (fun q v=>c*L q v) q v i j=c*mixedXY L q v i j := by
  unfold mixedXY
  simp only [chartDYMetricScale L c hc]
  rw [actualFderivConstMulNonzero _ _ c hc]
  rfl

theorem chartForceMetricScale {n : ℕ} (L : LocalL n) (c : ℝ) (hc : c≠0)
    (q v : Vec (Fin n)) :
    elForce (fun q v=>c*L q v) q v=c • elForce L q v := by
  funext i
  unfold elForce
  simp only [chartMixedMetricScale L c hc,chartDXMetricScale L c hc,Pi.smul_apply,smul_eq_mul,mul_sub]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem actualSprayMetricScale {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (s : ℝ) (hs : 0<s) (C : SphereChart ι n)
    (q v : Vec (Fin n)) (hq : q∈C.U) (hv : v≠0) :
    spray (chartEnergy (actualScaledSphereMetric F s hs) C) q v=spray (chartEnergy F C) q v := by
  let c := s^2
  have hc : c≠0 := pow_ne_zero 2 hs.ne'
  let L := chartEnergy F C
  have hdet : IsUnit (gMatrix L q v).det := isUnit_iff_ne_zero.mpr (actualChartMatrixDet F C q v hq hv)
  let k : ℝˣ := Units.mk0 c hc
  have hInv : (c • gMatrix L q v)⁻¹=c⁻¹ • (gMatrix L q v)⁻¹ := by
    simpa [k,Units.smul_def] using (gMatrix L q v).inv_smul' k hdet
  rw [actualScaledSphereMetricEnergy F s hs C]
  change spray (fun q v=>c*L q v) q v=spray L q v
  funext i
  unfold spray
  rw [chartGMetricScale L c hc,chartForceMetricScale L c hc,hInv]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.smul_apply,Pi.smul_apply,smul_eq_mul]
  field_simp [hc]

theorem actualSprayBaseDerivativeMetricScale {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (s : ℝ) (hs : 0<s) (C : SphereChart ι n)
    (q v : Vec (Fin n)) (hq : q∈C.U) (hv : v≠0) (i j : Fin n) :
    dX (sprayComp (chartEnergy (actualScaledSphereMetric F s hs) C) i) q v j=
      dX (sprayComp (chartEnergy F C) i) q v j := by
  have he : (fun p=>sprayComp (chartEnergy (actualScaledSphereMetric F s hs) C) i p v)=ᶠ[nhds q]
      (fun p=>sprayComp (chartEnergy F C) i p v) := by
    filter_upwards [C.openU.mem_nhds hq] with p hp
    exact congrFun (actualSprayMetricScale F s hs C p v hp hv) i
  unfold dX
  rw [he.fderiv_eq]

theorem actualSprayVerticalDerivativeMetricScale {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (s : ℝ) (hs : 0<s) (C : SphereChart ι n)
    (q v : Vec (Fin n)) (hq : q∈C.U) (hv : v≠0) (i j : Fin n) :
    dY (sprayComp (chartEnergy (actualScaledSphereMetric F s hs) C) i) q v j=
      dY (sprayComp (chartEnergy F C) i) q v j := by
  have he : (fun u=>sprayComp (chartEnergy (actualScaledSphereMetric F s hs) C) i q u)=ᶠ[nhds v]
      (fun u=>sprayComp (chartEnergy F C) i q u) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hv] with u hu
    exact congrFun (actualSprayMetricScale F s hs C q u hq hu) i
  unfold dY
  rw [he.fderiv_eq]

theorem actualSprayMixedDerivativeMetricScale {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (s : ℝ) (hs : 0<s) (C : SphereChart ι n)
    (q v : Vec (Fin n)) (hq : q∈C.U) (hv : v≠0) (i j k : Fin n) :
    dX (fun p w=>dY (sprayComp (chartEnergy (actualScaledSphereMetric F s hs) C) i) p w j) q v k=
      dX (fun p w=>dY (sprayComp (chartEnergy F C) i) p w j) q v k := by
  have he : (fun p=>dY (sprayComp (chartEnergy (actualScaledSphereMetric F s hs) C) i) p v j)=ᶠ[nhds q]
      (fun p=>dY (sprayComp (chartEnergy F C) i) p v j) := by
    filter_upwards [C.openU.mem_nhds hq] with p hp
    exact actualSprayVerticalDerivativeMetricScale F s hs C p v hp hv i j
  unfold dX
  rw [he.fderiv_eq]

theorem actualSpraySecondVerticalMetricScale {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (s : ℝ) (hs : 0<s) (C : SphereChart ι n)
    (q v : Vec (Fin n)) (hq : q∈C.U) (hv : v≠0) (i j k : Fin n) :
    dY (fun p w=>dY (sprayComp (chartEnergy (actualScaledSphereMetric F s hs) C) i) p w j) q v k=
      dY (fun p w=>dY (sprayComp (chartEnergy F C) i) p w j) q v k := by
  have he : (fun u=>dY (sprayComp (chartEnergy (actualScaledSphereMetric F s hs) C) i) q u j)=ᶠ[nhds v]
      (fun u=>dY (sprayComp (chartEnergy F C) i) q u j) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hv] with u hu
    exact actualSprayVerticalDerivativeMetricScale F s hs C q u hq hu i j
  exact congrArg (fun B : Vec (Fin n) →L[ℝ] ℝ => B (localBasis k)) (he.fderiv_eq (𝕜 := ℝ))

theorem actualCurvatureMatrixMetricScale {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (s : ℝ) (hs : 0<s) (C : SphereChart ι n)
    (q v : Vec (Fin n)) (hq : q∈C.U) (hv : v≠0) :
    curvatureMatrix (chartEnergy (actualScaledSphereMetric F s hs) C) q v=
      curvatureMatrix (chartEnergy F C) q v := by
  ext i j
  unfold curvatureMatrix
  simp only [actualSprayBaseDerivativeMetricScale F s hs C q v hq hv,
    actualSprayVerticalDerivativeMetricScale F s hs C q v hq hv,
    actualSprayMixedDerivativeMetricScale F s hs C q v hq hv,
    actualSpraySecondVerticalMetricScale F s hs C q v hq hv,
    actualSprayMetricScale F s hs C q v hq hv]

theorem bilinearMetricScale {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) (u v : Vec (Fin n)) :
    bilinear (c • G) u v=c*bilinear G u v := by
  unfold bilinear
  simp only [Matrix.smul_apply,smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem actualFlagEquationMetricScaleIff {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (s : ℝ) (hs : 0<s) (C : SphereChart ι n)
    (q v : Vec (Fin n)) (hq : q∈C.U) (hv : v≠0) (κ : ℝ) :
    FlagEquation (chartEnergy (actualScaledSphereMetric F s hs) C) q v κ ↔
      FlagEquation (chartEnergy F C) q v (s^2*κ) := by
  let L := chartEnergy F C
  let L' := chartEnergy (actualScaledSphereMetric F s hs) C
  have hL : L' q v=s^2*L q v := congrFun (congrFun (actualScaledSphereMetricEnergy F s hs C) q) v
  have hG : gMatrix L' q v=s^2 • gMatrix L q v := by
    dsimp [L',L]
    rw [actualScaledSphereMetricEnergy F s hs C,chartGMetricScale _ _ (pow_ne_zero 2 hs.ne')]
  have hR : curvatureMatrix L' q v=curvatureMatrix L q v:=actualCurvatureMatrixMetricScale F s hs C q v hq hv
  change FlagEquation L' q v κ ↔ FlagEquation L q v (s^2*κ)
  unfold FlagEquation
  simp only [hG,hR,hL,bilinearMetricScale]
  have hc : s^2≠0 := pow_ne_zero 2 hs.ne'
  constructor
  · intro h u hu
    have hh := h u (by rw [hu,mul_zero])
    apply (mul_left_cancel₀ hc)
    nlinarith [hh]
  · intro h u hu
    have hu' : bilinear (gMatrix L q v) v u=0 := (mul_eq_zero.mp hu).resolve_left hc
    have hh := h u hu'
    rw [hh]
    ring

theorem actualConstantFlagMetricScaleIff {ι : Type*} [Fintype ι] (n : ℕ)
    (F : SphereMetric ι) (s : ℝ) (hs : 0<s) (κ : ℝ) :
    ConstantFlag n (actualScaledSphereMetric F s hs) κ ↔ ConstantFlag n F (s^2*κ) := by
  constructor
  · rintro ⟨hA,hC⟩
    exact ⟨hA,fun C q v hq hv=>(actualFlagEquationMetricScaleIff F s hs C q v hq hv κ).1 (hC C q v hq hv)⟩
  · rintro ⟨hA,hC⟩
    exact ⟨hA,fun C q v hq hv=>(actualFlagEquationMetricScaleIff F s hs C q v hq hv κ).2 (hC C q v hq hv)⟩

theorem actualScalarFlagMetricScale {ι : Type*} [Fintype ι] (n : ℕ)
    (F : SphereMetric ι) (s : ℝ) (hs : 0<s) (h : ScalarFlag n F) :
    ScalarFlag n (actualScaledSphereMetric F s hs) := by
  refine ⟨h.1,?_⟩
  intro C q v hq hv
  obtain ⟨κ,hκ⟩ := h.2 C q v hq hv
  refine ⟨κ/s^2,(actualFlagEquationMetricScaleIff F s hs C q v hq hv _).2 ?_⟩
  have he : s^2*(κ/s^2)=κ := by field_simp [hs.ne']
  rwa [he]

theorem actualMetricIsometryScaleIff {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (s : ℝ) (hs : 0<s) (D : SphereDiffeomorphism ι) :
    MetricIsometry (actualScaledSphereMetric F s hs) D ↔ MetricIsometry F D := by
  constructor
  · intro h x y hx hy
    exact mul_left_cancel₀ hs.ne' (h x y hx hy)
  · intro h x y hx hy
    exact congrArg (fun t=>s*t) (h x y hx hy)

theorem actualHomogeneousMetricScaleIff {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (s : ℝ) (hs : 0<s) :
    Homogeneous (actualScaledSphereMetric F s hs) ↔ Homogeneous F := by
  constructor
  · intro h x z hx hz
    obtain ⟨D,hD,he⟩ := h x z hx hz
    exact ⟨D,(actualMetricIsometryScaleIff F s hs D).1 hD,he⟩
  · intro h x z hx hz
    obtain ⟨D,hD,he⟩ := h x z hx hz
    exact ⟨D,(actualMetricIsometryScaleIff F s hs D).2 hD,he⟩

theorem actualSupportMetricScale {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (s : ℝ) (hs : 0<s)
    (x p : Vec ι) (hx : OnSphere x) (hp : Tangent x p) :
    support (actualScaledSphereMetric F s hs).F x p=s⁻¹*support F.F x p := by
  let F' := actualScaledSphereMetric F s hs
  by_cases hp0 : p=0
  · have hz (G : SphereMetric ι) : support G.F x (0:Vec ι)=0 := by
      unfold support
      apply exactSupFromMax
      · exact ⟨0,by simp [Tangent,dot],by rw [G.zero x hx];norm_num,by simp [dot]⟩
      · rintro z ⟨y,hy,hY,rfl⟩;simp [dot]
    rw [hp0,hz F',hz F,mul_zero]
  · obtain ⟨y,hy,hy1,hyM⟩ := actualSupportMax F x p hx hp hp0
    obtain ⟨z,hz,hz1,hzM⟩ := actualSupportMax F' x p hx hp hp0
    have hY : F'.F x (s⁻¹ • y)=1 := by
      change s*F.F x (s⁻¹ • y)=1
      rw [F.posHomogeneous x y _ hx hy (inv_pos.mpr hs),hy1,mul_one,mul_inv_cancel₀ hs.ne']
    have h1 := pairingLeSupport F' x p (s⁻¹ • y) (supportSetsBounded F' x p hx hp hp0 p)
      (tangentScaled x y _ hy) hY.le
    rw [dotSmulRight,hyM] at h1
    have hZ : F.F x (s • z)=1 := by
      rw [F.posHomogeneous x z _ hx hz hs]
      exact hz1
    have h2 := pairingLeSupport F x p (s • z) (supportSetsBounded F x p hx hp hp0 p)
      (tangentScaled x z _ hz) hZ.le
    rw [dotSmulRight,hzM] at h2
    apply le_antisymm _ h1
    have h := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hs.le)
    rwa [←mul_assoc,inv_mul_cancel₀ hs.ne',one_mul] at h

end
end HomogeneousRanders
