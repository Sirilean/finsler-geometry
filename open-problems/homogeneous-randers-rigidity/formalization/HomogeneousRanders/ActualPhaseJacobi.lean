import HomogeneousRanders.GenericPhaseCommutation

/-!
# Linearizing the genuine phase-transformed canonical spray

The true tangent lift is smooth in the combined (phase,position,
velocity) state. Commuting its phase and trajectory derivatives
shows that differentiating the transformed spray gives the
canonical linearized Jacobi equation of the actual coordinate
Killing field.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

theorem splitProductDerivativeVector {n : ℕ}
    (f : Vec (Fin n) × Vec (Fin n) → Vec (Fin n))
    (q v u w : Vec (Fin n)) (h : DifferentiableAt ℝ f (q,v)) :
    fderiv ℝ f (q,v) (u,w)=
      fderiv ℝ (fun p => f (p,v)) q u+
      fderiv ℝ (fun p => f (q,p)) v w := by
  let A := fderiv ℝ f (q,v)
  have hl : HasFDerivAt (fun p : Vec (Fin n) => (p,v))
      ((ContinuousLinearMap.id ℝ _).prod 0) q := by
    simpa using (hasFDerivAt_id q).prodMk (hasFDerivAt_const v q)
  have hr : HasFDerivAt (fun p : Vec (Fin n) => (q,p))
      ((0 : Vec (Fin n) →L[ℝ] Vec (Fin n)).prod (ContinuousLinearMap.id ℝ _)) v := by
    simpa using (hasFDerivAt_const q v).prodMk (hasFDerivAt_id v)
  change _ = fderiv ℝ (f ∘ fun p => (p,v)) q u + fderiv ℝ (f ∘ fun p => (q,p)) v w
  rw [(h.hasFDerivAt.comp q hl).fderiv,(h.hasFDerivAt.comp v hr).fderiv]
  change A (u,w)=A (u,0)+A (0,w)
  rw [←map_add]
  congr 1
  simp

theorem actualPhaseLiftJointSmooth {k n : ℕ}
    (C : SphereChart (QIndex k) n) (e : QVec k) (ξ : Q4)
    (q v : Vec (Fin n)) (hq : q∈C.U) :
    ContDiffAt ℝ ∞
      (fun z : ℝ × (Vec (Fin n) × Vec (Fin n)) =>
        fderiv ℝ (chartLinePhaseAction C e ξ z.1) z.2.1 z.2.2) (0,(q,v)) := by
  let A := chartLinePhaseAction C e ξ
  let f := fun (z : ℝ × (Vec (Fin n) × Vec (Fin n))) (w : Vec (Fin n)) => A z.1 w
  let g := fun z : ℝ × (Vec (Fin n) × Vec (Fin n)) => z.2.1
  have hA := chartLinePhaseJointSmoothAt C e ξ q hq
  have hm : ContDiffAt ℝ ∞
      (fun z : (ℝ × (Vec (Fin n) × Vec (Fin n))) × Vec (Fin n) => (z.1.1,z.2))
      ((0,(q,v)),q) := by fun_prop
  have hf : ContDiffAt ℝ ∞ (Function.uncurry f) ((0,(q,v)),g (0,(q,v))) :=
    by have hh := hA.comp (((0:ℝ),(q,v)),q) hm;exact hh
  have hg : ContDiffAt ℝ ∞ g (0,(q,v)) := by fun_prop
  have hV : ContDiffAt ℝ ∞ (fun z : ℝ × (Vec (Fin n) × Vec (Fin n)) => z.2.2) (0,(q,v)) := by fun_prop
  exact (hf.fderiv hg (by simp)).clm_apply hV

theorem actualPhaseCanonicalJacobiAt {k n : ℕ}
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (C : SphereChart (QIndex k) n) (e : QVec k) (he : qHerm e e=Q4.one)
    (ξ : Q4) (hξ : Q4.Imaginary ξ) (hu : Q4.sqNorm ξ=1)
    (q : ℝ → Vec (Fin n)) (t : ℝ) (hqt : q t∈C.U)
    (hvt : deriv q t≠0) (hqs : ContDiffAt ℝ ∞ q t)
    (hgeo : deriv (deriv q) t=(-2:ℝ) • spray (chartEnergy F C) (q t) (deriv q t)) :
    let J := fun r => deriv (fun s => chartLinePhaseAction C e ξ s (q r)) 0
    let L := chartEnergy F C
    deriv (deriv J) t=(-2:ℝ) •
      (fderiv ℝ (fun p => spray L p (deriv q t)) (q t) (J t)+
       fderiv ℝ (spray L (q t)) (deriv q t) (deriv J t)) := by
  let A := chartLinePhaseAction C e ξ
  let L := chartEnergy F C
  let v := deriv q
  let J := fun r => deriv (fun s => A s (q r)) 0
  let B := fun (s : ℝ) (z : Vec (Fin n) × Vec (Fin n)) => fderiv ℝ (A s) z.1 z.2
  let z := fun r => (q r,v r)
  have hqd : HasDerivAt q (v t) t := (hqs.differentiableAt (by simp)).hasDerivAt
  have hvs : ContDiffAt ℝ ∞ v t := (hqs.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  have hvd : HasDerivAt v (deriv v t) t := (hvs.differentiableAt (by simp)).hasDerivAt
  have hstate := hqd.prodMk hvd
  have hAs := chartLinePhaseJointSmoothAt C e ξ (q t) hqt
  have hBs : ContDiffAt ℝ ∞ (Function.uncurry B) (0,z t) := actualPhaseLiftJointSmooth C e ξ (q t) (v t) hqt
  obtain ⟨W,hWphase,hWtime⟩ := mixedPhaseTrajectoryDerivative A q t (v t) hqd hAs
  have hJd : deriv J t=W := hWtime.deriv
  obtain ⟨Z,hZphase,hZtime⟩ := genericMixedPhaseTrajectoryDerivative B z t (v t,deriv v t) hstate hBs
  have hnearQ : ∀ᶠ r in nhds t, q r∈C.U := hqd.continuousAt.eventually (C.openU.mem_nhds hqt)
  have hq1 : ContDiffAt ℝ 1 q t := hqs.of_le (by simp)
  have hnearDiff : ∀ᶠ r in nhds t, DifferentiableAt ℝ q r := by
    filter_upwards [hq1.eventually (by norm_num)] with r hr
    exact hr.differentiableAt (by norm_num)
  have hJdnear : (fun r => deriv (fun s => B s (z r)) 0) =ᶠ[nhds t] (deriv J) := by
    filter_upwards [hnearQ,hnearDiff] with r hrQ hrD
    obtain ⟨w,hwphase,hwtime⟩ := mixedPhaseTrajectoryDerivative A q r (v r)
      hrD.hasDerivAt (chartLinePhaseJointSmoothAt C e ξ (q r) hrQ)
    change deriv (fun s => fderiv ℝ (A s) (q r) (v r)) 0=_
    rw [hwphase.deriv]
    exact hwtime.deriv.symm
  have hJdd : deriv (deriv J) t=Z := (hZtime.congr_of_eventuallyEq hJdnear.symm).deriv
  have hphaseGeo := actualPhasePreservesSprayAt F hF C e he ξ hξ hu q v t hqt hvt hqd
    (by rwa [hgeo] at hvd)
  have hB1 : ContDiffAt ℝ 1 (Function.uncurry B) (0,z t) := hBs.of_le (by simp)
  have hBnear : ∀ᶠ s in nhds (0:ℝ), DifferentiableAt ℝ (Function.uncurry B) (s,z t) := by
    have hm : Tendsto (fun s : ℝ => (s,z t)) (nhds 0) (nhds (0,z t)) :=
      continuous_id.continuousAt.prodMk continuousAt_const
    filter_upwards [hm.eventually (hB1.eventually (by norm_num))] with s hs
    exact hs.differentiableAt (by norm_num)
  have hAcc : (fun s => fderiv ℝ (B s) (z t) (v t,deriv v t)) =ᶠ[nhds 0]
      (fun s => (-2:ℝ) • spray L (A s (q t)) (B s (z t))) := by
    filter_upwards [hphaseGeo,hBnear] with s hgeoS hBdiff
    have hmap : HasFDerivAt (fun a : Vec (Fin n) × Vec (Fin n) => (s,a))
      ((0 : (Vec (Fin n) × Vec (Fin n)) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)) (z t) := by
      simpa using (hasFDerivAt_const s (z t)).prodMk (hasFDerivAt_id (z t))
    have hBpartial := (hBdiff.hasFDerivAt.comp (z t) hmap).fderiv
    have hd := hBdiff.hasFDerivAt.comp (z t) hmap
    have hBcurve := hd.comp_hasDerivAt t hstate
    have hder := hBcurve.unique hgeoS.2
    rw [←hBpartial] at hder
    exact hder
  have hA0 : A 0 (q t)=q t := chartLinePhaseIdentity C e ξ (q t) hqt
  have hB0 : B 0 (z t)=v t := by
    have heq : A 0 =ᶠ[nhds (q t)] id := by
      filter_upwards [C.openU.mem_nhds hqt] with u hu'
      exact chartLinePhaseIdentity C e ξ u hu'
    change fderiv ℝ (A 0) (q t) (v t)=v t
    rw [heq.fderiv_eq,fderiv_id]
    rfl
  have hphaseA : HasDerivAt (fun s => A s (q t)) (J t) 0 := by
    have hm : ContDiffAt ℝ ∞ (fun s : ℝ => (s,q t)) 0 := by fun_prop
    exact ((hAs.comp 0 hm).differentiableAt (by simp)).hasDerivAt
  have hphaseB : HasDerivAt (fun s => B s (z t)) (deriv J t) 0 := by
    rw [hJd]
    exact hWphase
  have hSpr : DifferentiableAt ℝ (Function.uncurry (spray L)) (A 0 (q t),B 0 (z t)) := by
    rw [hA0,hB0]
    exact (actualCanonicalSpraySmooth F C (q t) (v t) hqt hvt).differentiableAt (by simp)
  have hR := (hSpr.hasFDerivAt.comp_hasDerivAt (0:ℝ) (hphaseA.prodMk hphaseB)).const_smul (-2:ℝ)
  have he' := (hZphase.congr_of_eventuallyEq hAcc.symm).unique hR
  rw [hA0,hB0] at he'
  rw [←hJdd,splitProductDerivativeVector (Function.uncurry (spray L)) _ _ _ _
    (by simpa [hA0,hB0] using hSpr)] at he'
  exact he'

end
end HomogeneousRanders
