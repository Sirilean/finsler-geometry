import HomogeneousRanders.ChartIsometryLift

/-!
# Commutation of actual phase and trajectory variations

The joint smooth chart phase action has a symmetric second Frechet
derivative. Differentiating its tangent lift in the phase parameter
therefore agrees with differentiating its Killing field along the
trajectory. This is the required genuine infinitesimal variation,
rather than an assumed equality of the two derivatives.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

theorem productPartialVelocity {n : ℕ}
    (A : ℝ → Vec (Fin n) → Vec (Fin n))
    (s : ℝ) (q v : Vec (Fin n))
    (h : DifferentiableAt ℝ (Function.uncurry A) (s,q)) :
    fderiv ℝ (A s) q v=fderiv ℝ (Function.uncurry A) (s,q) (0,v) := by
  have hmap : HasFDerivAt (fun u : Vec (Fin n) => (s,u))
      ((0 : Vec (Fin n) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)) q := by
    simpa using (hasFDerivAt_const s q).prodMk (hasFDerivAt_id q)
  have he := congrArg (fun B : Vec (Fin n) →L[ℝ] Vec (Fin n) => B v)
    (h.hasFDerivAt.comp q hmap).fderiv
  exact he

theorem productPartialTime {n : ℕ}
    (A : ℝ → Vec (Fin n) → Vec (Fin n))
    (s : ℝ) (q : Vec (Fin n))
    (h : DifferentiableAt ℝ (Function.uncurry A) (s,q)) :
    deriv (fun t => A t q) s=fderiv ℝ (Function.uncurry A) (s,q) (1,0) := by
  have hmap : HasDerivAt (fun t : ℝ => (t,q)) ((1:ℝ),0) s := by
    simpa using (hasDerivAt_id s).prodMk (hasDerivAt_const s q)
  exact (h.hasFDerivAt.comp_hasDerivAt s hmap).deriv

theorem mixedPhaseTrajectoryDerivative {n : ℕ}
    (A : ℝ → Vec (Fin n) → Vec (Fin n))
    (q : ℝ → Vec (Fin n)) (t : ℝ) (v : Vec (Fin n))
    (hq : HasDerivAt q v t)
    (hA : ContDiffAt ℝ ∞ (Function.uncurry A) (0,q t)) :
    ∃ d : Vec (Fin n),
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
    simpa only [Function.comp_def,map_zero,add_zero] using h2clm.clm_apply (hasDerivAt_const t ((1:ℝ),(0:Vec (Fin n))))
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
    exact (productPartialVelocity A s (q t) v hs).symm
  have he2 : (fun r : ℝ => fderiv ℝ f (0,q r) (1,0)) =ᶠ[nhds t]
      (fun r => deriv (fun s => A s (q r)) 0) := by
    filter_upwards [hm2.eventually hevent] with r hr
    exact (productPartialTime A 0 (q r) hr).symm
  refine ⟨H (1,0) (0,v),h1.congr_of_eventuallyEq he1.symm,?_⟩
  have h := h2'.congr_of_eventuallyEq he2.symm
  rwa [hsym (0,v) (1,0)] at h

/-- Genuine local Noether derivative for the chart phase along a
canonical coordinate solution. The actual energy invariance and
actual symmetry of the mixed derivative give the infinitesimal
relation; the earlier Euler--Lagrange identity completes it. -/
theorem actualLocalPhaseNoether {k n : ℕ}
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (C : SphereChart (QIndex k) n) (e : QVec k) (he : qHerm e e=Q4.one)
    (ξ : Q4) (hξ : Q4.Imaginary ξ) (hu : Q4.sqNorm ξ=1)
    (q : ℝ → Vec (Fin n)) (t : ℝ) (hq : q t∈C.U)
    (hv : deriv q t≠0) (hqd : HasDerivAt q (deriv q t) t)
    (hvd : HasDerivAt (deriv q) (deriv (deriv q) t) t)
    (hgeo : deriv (deriv q) t=(-2:ℝ) • spray (chartEnergy F C) (q t) (deriv q t)) :
    let J := fun r => deriv (fun s => chartLinePhaseAction C e ξ s (q r)) 0
    HasDerivAt (fun r => ∑ i, dY (chartEnergy F C) (q r) (deriv q r) i*J r i) 0 t := by
  let A := chartLinePhaseAction C e ξ
  let J := fun r => deriv (fun s => A s (q r)) 0
  let L := chartEnergy F C
  have hs := chartLinePhaseJointSmoothAt C e ξ (q t) hq
  obtain ⟨W,hWphase,hWtime⟩ := mixedPhaseTrajectoryDerivative A q t (deriv q t) hqd hs
  have hJphase : HasDerivAt (fun s => A s (q t)) (J t) 0 := by
    have hmap : ContDiffAt ℝ ∞ (fun s : ℝ => (s,q t)) 0 := by fun_prop
    have h := hs.comp 0 hmap
    exact (h.differentiableAt (by simp)).hasDerivAt
  have hbase : A 0 (q t)=q t := chartLinePhaseIdentity C e ξ _ hq
  have hvel : fderiv ℝ (A 0) (q t) (deriv q t)=deriv q t := by
    have heq : A 0 =ᶠ[nhds (q t)] id := by
      filter_upwards [C.openU.mem_nhds hq] with z hz
      exact chartLinePhaseIdentity C e ξ z hz
    rw [heq.fderiv_eq,fderiv_id]
    rfl
  have hL := (actualChartEnergyJointSmooth F C (q t) (deriv q t) hq hv).differentiableAt (by simp)
  have hinv := chartLineLiftInvariantNearZero F hF C e he ξ hξ hu (q t) (deriv q t) hq
  have hInv := actualLocalEnergyInvariantDerivative L (fun s => A s (q t))
    (fun s => fderiv ℝ (A s) (q t) (deriv q t)) (q t) (deriv q t) (J t) W
    hbase hvel hJphase hWphase hL hinv
  have hJder : deriv J t=W := hWtime.deriv
  rw [←hJder] at hInv
  apply noetherDerivativeFromActualEL L q (deriv q) J t
    (actualChartEulerLagrange F C q t hq hv hqd hvd hgeo) _ hInv
  intro i
  rw [hJder]
  exact (ContinuousLinearMap.proj i).hasFDerivAt.comp_hasDerivAt t hWtime

end
end HomogeneousRanders
