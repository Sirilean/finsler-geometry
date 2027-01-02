import HomogeneousRanders.ActualPhaseSpray

/-!
# Mixed derivatives for actual phase families on a product state

The same ordinary Frechet derivative argument applies to the
combined position-velocity space, permitting a third mixed
derivative without assuming an artificial Jacobi field.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

theorem genericProductPartialVelocity {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : ℝ → E → G)
    (s : ℝ) (q v : E)
    (h : DifferentiableAt ℝ (Function.uncurry A) (s,q)) :
    fderiv ℝ (A s) q v=fderiv ℝ (Function.uncurry A) (s,q) (0,v) := by
  have hmap : HasFDerivAt (fun u : E => (s,u))
      ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)) q := by
    simpa using (hasFDerivAt_const s q).prodMk (hasFDerivAt_id q)
  have he := congrArg (fun B : E →L[ℝ] G => B v)
    (h.hasFDerivAt.comp q hmap).fderiv
  exact he

theorem genericProductPartialTime {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : ℝ → E → G)
    (s : ℝ) (q : E)
    (h : DifferentiableAt ℝ (Function.uncurry A) (s,q)) :
    deriv (fun t => A t q) s=fderiv ℝ (Function.uncurry A) (s,q) (1,0) := by
  have hmap : HasDerivAt (fun t : ℝ => (t,q)) ((1:ℝ),0) s := by
    simpa using (hasDerivAt_id s).prodMk (hasDerivAt_const s q)
  exact (h.hasFDerivAt.comp_hasDerivAt s hmap).deriv

theorem genericMixedPhaseTrajectoryDerivative {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : ℝ → E → G)
    (q : ℝ → E) (t : ℝ) (v : E)
    (hq : HasDerivAt q v t)
    (hA : ContDiffAt ℝ ∞ (Function.uncurry A) (0,q t)) :
    ∃ d : G,
      HasDerivAt (fun s => fderiv ℝ (A s) (q t) v) d 0 ∧
      HasDerivAt (fun r => deriv (fun s => A s (q r)) 0) d t := by
  let f := Function.uncurry A
  let H := fderiv ℝ (fderiv ℝ f) (0,q t)
  have h2 : ContDiffAt ℝ 2 f (0,q t) := hA.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))
  have hsym := h2.isSymmSndFDerivAt (by simp)
  have hD := hA.fderiv_right (m := ∞) (by simp) |>.differentiableAt (by simp)
  have hmap1 : HasDerivAt (fun s : ℝ => (s,q t)) ((1:ℝ),0) 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) (q t))
  have hmap2 : HasDerivAt (fun r : ℝ => ((0:ℝ),q r)) ((0:ℝ),v) t :=
    (hasDerivAt_const t (0:ℝ)).prodMk hq
  have h1clm := hD.hasFDerivAt.comp_hasDerivAt (0:ℝ) hmap1
  have h2clm := hD.hasFDerivAt.comp_hasDerivAt t hmap2
  have h1 : HasDerivAt (fun s : ℝ => fderiv ℝ f (s,q t) (0,v))
      (H (1,0) (0,v)) 0 := by
    simpa only [Function.comp_def,map_zero,add_zero] using h1clm.clm_apply (hasDerivAt_const (0:ℝ) ((0:ℝ),v))
  have h2' : HasDerivAt (fun r : ℝ => fderiv ℝ f (0,q r) (1,0))
      (H (0,v) (1,0)) t := by
    simpa only [Function.comp_def,map_zero,add_zero] using h2clm.clm_apply (hasDerivAt_const t ((1:ℝ),(0:E)))
  have hA1 : ContDiffAt ℝ 1 f (0,q t) := hA.of_le (by simp)
  have hevent : ∀ᶠ z in nhds (0,q t), DifferentiableAt ℝ f z := by
    filter_upwards [hA1.eventually (by norm_num)] with z hz
    exact hz.differentiableAt (by norm_num)
  have hm1 : Tendsto (fun s : ℝ => (s,q t)) (nhds 0) (nhds (0,q t)) :=
    continuous_id.continuousAt.prodMk continuousAt_const
  have hm2 : Tendsto (fun r : ℝ => ((0:ℝ),q r)) (nhds t) (nhds (0,q t)) :=
    continuousAt_const.prodMk hq.continuousAt
  have he1 : (fun s : ℝ => fderiv ℝ f (s,q t) (0,v)) =ᶠ[nhds 0]
      (fun s => fderiv ℝ (A s) (q t) v) := by
    filter_upwards [hm1.eventually hevent] with s hs
    exact (genericProductPartialVelocity A s (q t) v hs).symm
  have he2 : (fun r : ℝ => fderiv ℝ f (0,q r) (1,0)) =ᶠ[nhds t]
      (fun r => deriv (fun s => A s (q r)) 0) := by
    filter_upwards [hm2.eventually hevent] with r hr
    exact (genericProductPartialTime A 0 (q r) hr).symm
  refine ⟨H (1,0) (0,v),h1.congr_of_eventuallyEq he1.symm,?_⟩
  have h := h2'.congr_of_eventuallyEq he2.symm
  rwa [hsym (0,v) (1,0)] at h


end
end HomogeneousRanders
