import HomogeneousRanders.ActualKillingNormality

/-!
# Symmetry of actual coordinate partial derivatives

The scalar chart energy and its first derivatives are smooth.
Second Frechet derivative symmetry on the coordinate product
therefore yields equality of the true mixed partials, and third
velocity partial symmetry follows by applying the same fact to
the actual first velocity derivative.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

theorem scalarProductPartialX {n : ℕ} (L : LocalL n)
    (q v u : Vec (Fin n))
    (h : DifferentiableAt ℝ (Function.uncurry L) (q,v)) :
    fderiv ℝ (fun a => L a v) q u =
      fderiv ℝ (Function.uncurry L) (q,v) (u,0) := by
  have hmap : HasFDerivAt (fun a : Vec (Fin n) => (a,v))
      ((ContinuousLinearMap.id ℝ _).prod (0 : Vec (Fin n) →L[ℝ] Vec (Fin n))) q := by
    simpa using (hasFDerivAt_id q).prodMk (hasFDerivAt_const v q)
  exact congrArg (fun A : Vec (Fin n) →L[ℝ] ℝ => A u)
    (h.hasFDerivAt.comp q hmap).fderiv

theorem scalarProductPartialY {n : ℕ} (L : LocalL n)
    (q v u : Vec (Fin n))
    (h : DifferentiableAt ℝ (Function.uncurry L) (q,v)) :
    fderiv ℝ (L q) v u =
      fderiv ℝ (Function.uncurry L) (q,v) (0,u) := by
  have hmap : HasFDerivAt (fun b : Vec (Fin n) => (q,b))
      ((0 : Vec (Fin n) →L[ℝ] Vec (Fin n)).prod (ContinuousLinearMap.id ℝ _)) v := by
    simpa using (hasFDerivAt_const q v).prodMk (hasFDerivAt_id v)
  exact congrArg (fun A : Vec (Fin n) →L[ℝ] ℝ => A u)
    (h.hasFDerivAt.comp v hmap).fderiv

theorem scalarMixedPartialCommute {n : ℕ}
    (L : LocalL n) (q v : Vec (Fin n)) (i j : Fin n)
    (hs : ContDiffAt ℝ ∞ (Function.uncurry L) (q,v)) :
    dX (fun a b => dY L a b i) q v j=
      dY (fun a b => dX L a b j) q v i := by
  let f := Function.uncurry L
  let H := fderiv ℝ (fderiv ℝ f) (q,v)
  have hs2 : ContDiffAt ℝ 2 f (q,v) := hs.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))
  have hsym := hs2.isSymmSndFDerivAt (by simp)
  have hfd := hs.fderiv_right (m := ∞) (by simp) |>.differentiableAt (by simp)
  have h1map : HasFDerivAt (fun a : Vec (Fin n) => (a,v))
      ((ContinuousLinearMap.id ℝ _).prod (0 : Vec (Fin n) →L[ℝ] Vec (Fin n))) q := by
    simpa using (hasFDerivAt_id q).prodMk (hasFDerivAt_const v q)
  have h2map : HasFDerivAt (fun b : Vec (Fin n) => (q,b))
      ((0 : Vec (Fin n) →L[ℝ] Vec (Fin n)).prod (ContinuousLinearMap.id ℝ _)) v := by
    simpa using (hasFDerivAt_const q v).prodMk (hasFDerivAt_id v)
  have hd1 := (hfd.hasFDerivAt.comp q h1map).clm_apply
    (hasFDerivAt_const ((0:Vec (Fin n)),localBasis i) q)
  have hd2 := (hfd.hasFDerivAt.comp v h2map).clm_apply
    (hasFDerivAt_const (localBasis j,(0:Vec (Fin n))) v)
  have hs1 : ContDiffAt ℝ 1 f (q,v) := hs.of_le (by simp)
  have hevent : ∀ᶠ z in nhds (q,v), DifferentiableAt ℝ f z := by
    filter_upwards [hs1.eventually (by norm_num)] with z hz
    exact hz.differentiableAt (by norm_num)
  have hmap1 : Tendsto (fun a : Vec (Fin n) => (a,v)) (nhds q) (nhds (q,v)) :=
    continuous_id.continuousAt.prodMk continuousAt_const
  have hmap2 : Tendsto (fun b : Vec (Fin n) => (q,b)) (nhds v) (nhds (q,v)) :=
    continuousAt_const.prodMk continuous_id.continuousAt
  have he1 : (fun a => fderiv ℝ f (a,v) (0,localBasis i)) =ᶠ[nhds q]
      (fun a => dY L a v i) := by
    filter_upwards [hmap1.eventually hevent] with a ha
    exact (scalarProductPartialY L a v (localBasis i) ha).symm
  have he2 : (fun b => fderiv ℝ f (q,b) (localBasis j,0)) =ᶠ[nhds v]
      (fun b => dX L q b j) := by
    filter_upwards [hmap2.eventually hevent] with b hb
    exact (scalarProductPartialX L q b (localBasis j) hb).symm
  have hd1' := hd1.congr_of_eventuallyEq he1.symm
  have hd2' := hd2.congr_of_eventuallyEq he2.symm
  have h1 := congrArg (fun B : Vec (Fin n) →L[ℝ] ℝ => B (localBasis j)) hd1'.fderiv
  have h2 := congrArg (fun B : Vec (Fin n) →L[ℝ] ℝ => B (localBasis i)) hd2'.fderiv
  simp at h1 h2
  change dX (fun a b => dY L a b i) q v j=
    H (localBasis j,0) (0,localBasis i) at h1
  change dY (fun a b => dX L a b j) q v i=
    H (0,localBasis i) (localBasis j,0) at h2
  rw [h1,h2]
  exact hsym _ _

theorem localVelocityHessianSymm {n : ℕ}
    (L : LocalL n) (q v : Vec (Fin n)) (i j : Fin n)
    (hs : ContDiffAt ℝ ∞ (Function.uncurry L) (q,v)) :
    gMatrix L q v i j=gMatrix L q v j i := by
  have hmap : ContDiffAt ℝ ∞ (fun w : Vec (Fin n) => (q,w)) v := by fun_prop
  have hv : ContDiffAt ℝ 2 (L q) v := (hs.comp v hmap).of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))
  have hsym := hv.isSymmSndFDerivAt (by simp)
  have hD : ContDiffAt ℝ ∞ (L q) v := hs.comp v hmap
  have hd := hD.fderiv_right (m := ∞) (by simp) |>.differentiableAt (by simp)
  have h1 := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (localBasis i) v)
  have h2 := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (localBasis j) v)
  have he1 := congrArg (fun A : Vec (Fin n) →L[ℝ] ℝ => A (localBasis j)) h1.fderiv
  have he2 := congrArg (fun A : Vec (Fin n) →L[ℝ] ℝ => A (localBasis i)) h2.fderiv
  simp at he1 he2
  change gMatrix L q v i j=((fderiv ℝ (fderiv ℝ (L q)) v) (localBasis j)) (localBasis i) at he1
  change gMatrix L q v j i=((fderiv ℝ (fderiv ℝ (L q)) v) (localBasis i)) (localBasis j) at he2
  rw [he1,he2]
  exact hsym _ _

end
end HomogeneousRanders
