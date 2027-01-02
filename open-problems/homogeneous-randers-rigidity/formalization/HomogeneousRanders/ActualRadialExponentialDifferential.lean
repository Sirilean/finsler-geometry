import HomogeneousRanders.ActualJointTimeInitialFlow
import HomogeneousRanders.ActualCollapsedBoundaryLocalHomeomorph

/-! True radial exponential differential on every nonzero
Finsler tangent vector. Differentiating the actual gauge and
normalized velocity gives a radial time component and an
actual angular Jacobi field. No absence-of-conjugacy
invertibility is assumed; it follows from this decomposition. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology Set

def actualRadialExp {n : ℕ} {F : SphereMetric (Fin (n+1))}
    {hAtlas : HasAtlas (ι:=Fin (n+1)) n}
    (P : ActualUnitFlowFamily F hAtlas) (x : Vec (Fin (n+1))) (hx : OnSphere x)
    (v : collapseTangentSubmodule x) : RoundSphereType n :=
  actualBoundaryRadialFlowEndpoint F x hx 1 P.flow P.unitInvariant v

def actualGaugeDerivative {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x v w : Vec ι) : ℝ :=
  fderiv ℝ (F.F x) v w

def actualNormalizedAngularDerivative {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x v w : Vec ι) : Vec ι :=
  let r := F.F x v
  r⁻¹ • w-(actualGaugeDerivative F x v w/r^2) • v

theorem actualNormalizedVelocityCurveDerivative {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x v w : Vec ι)
    (hx : OnSphere x) (hv : Tangent x v) (_hw : Tangent x w) (hvn : v≠0) :
    HasDerivAt (fun s : ℝ=>(F.F x (v+s • w))⁻¹ • (v+s • w))
      (actualNormalizedAngularDerivative F x v w) 0 := by
  have hpos : 0<F.F x v := F.positive _ _ hx hv hvn
  have hf := (actualNormFibreSmooth F x v hx hv hvn).differentiableAt (by simp)
  have hline := affineHasDerivAt v w 0
  have h := (show HasFDerivAt (F.F x) (fderiv ℝ (F.F x) v) (v+(0:ℝ) • w) by simpa using hf.hasFDerivAt).comp_hasDerivAt 0 hline
  have hd := (h.inv (by simpa using (ne_of_gt hpos))).smul hline
  simpa only [Pi.inv_apply,Function.comp_apply,zero_smul,add_zero,actualNormalizedAngularDerivative,actualGaugeDerivative,sub_eq_add_neg,
    neg_div,smul_neg,neg_smul,add_comm] using hd

theorem actualNormalizedAngularNormal {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x v w : Vec ι)
    (hx : OnSphere x) (hv : Tangent x v) (hw : Tangent x w) (hvn : v≠0) :
    let r := F.F x v
    let y := r⁻¹ • v
    let u := actualNormalizedAngularDerivative F x v w
    Tangent x u ∧ fibreHessian F.F x y y u=0 := by
  let r := F.F x v
  let y := r⁻¹ • v
  let u := actualNormalizedAngularDerivative F x v w
  have hr : 0<r := F.positive _ _ hx hv hvn
  have hyv : Tangent x y := by unfold y Tangent;rw [dotSmulRight,show dot x v=0 from hv,mul_zero]
  have hy1 : F.F x y=1 := by unfold y;rw [F.posHomogeneous _ _ _ hx hv (inv_pos.mpr hr),inv_mul_cancel₀ (ne_of_gt hr)]
  have hyn : y≠0 := by intro h;rw [h,F.zero _ hx] at hy1;norm_num at hy1
  have hu : Tangent x u := by
    unfold u actualNormalizedAngularDerivative Tangent
    rw [dotSubRight,dotSmulRight,dotSmulRight,show dot x v=0 from hv,show dot x w=0 from hw]
    ring
  let c := fun s : ℝ=>(F.F x (v+s • w))⁻¹ • (v+s • w)
  have hc := actualNormalizedVelocityCurveDerivative F x v w hx hv hw hvn
  have hc0 : c 0=y := by simp [c,y,r]
  have hpos : ∀ᶠ s in nhds (0:ℝ), 0<F.F x (v+s • w) := by
    have h : ContinuousAt (fun s : ℝ => F.F x (v+s • w)) 0 := by
      exact (show ContinuousAt (F.F x) ((fun s : ℝ => v+s • w) 0) by simpa using (actualNormFibreSmooth F x v hx hv hvn).continuousAt).comp (f:=fun s : ℝ => v+s • w) (affineHasDerivAt v w 0).continuousAt
    exact h.eventually (lt_mem_nhds (by simpa using hr))
  have he : (fun s=>F.F x (c s))=ᶠ[nhds 0] (fun _=>(1:ℝ)) := by
    filter_upwards [hpos] with s hs
    have htan : Tangent x (v+s • w) := by unfold Tangent at *;simp [dotAddRight,dotSmulRight,hv,hw]
    unfold c
    rw [F.posHomogeneous _ _ _ hx htan (inv_pos.mpr hs),inv_mul_cancel₀ (ne_of_gt hs)]
  have hf := (actualNormFibreSmooth F x y hx hyv hyn).differentiableAt (by simp)
  rw [←hc0] at hf
  have h := hf.hasFDerivAt.comp_hasDerivAt 0 hc
  have hh := (h.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const (0:ℝ) (1:ℝ))
  rw [hc0,actualNormDerivativeAtUnit F x y u hx hyv hy1 hu] at hh
  exact ⟨hu,hh⟩

theorem actualRadialExpSmoothAwayZero {n : ℕ} {F : SphereMetric (Fin (n+1))}
    {hAtlas : HasAtlas (ι:=Fin (n+1)) n}
    (P : ActualUnitFlowFamily F hAtlas) (x : Vec (Fin (n+1))) (hx : OnSphere x)
    (v : collapseTangentSubmodule x) (hv : v.val≠0) :
    ContDiffAt ℝ 1 (fun v=>(actualRadialExp P x hx v).val) v := by
  let I := (collapseTangentSubmodule x).subtype.toContinuousLinearMap
  let r := fun u : collapseTangentSubmodule x => F.F x u.val
  let y := fun u : collapseTangentSubmodule x => (r u)⁻¹ • u.val
  have hr : 0<r v := F.positive _ _ hx v.property hv
  have hR : ContDiffAt ℝ ∞ r v :=
    (actualNormFibreSmooth F x v.val hx v.property hv).comp v I.contDiff.contDiffAt
  have hY : ContDiffAt ℝ ∞ y v := (hR.inv (ne_of_gt hr)).smul I.contDiff.contDiffAt
  have hP := actualJointTimeInitialContDiffAt P.A P.smoothA P.compactA P.flow P.initial P.solution
    (r v) (x,y v)
  have hC := hP.comp v ((hR.of_le (by simp)).prodMk
    (contDiffAt_const.prodMk (hY.of_le (by simp))))
  have hh := contDiffAt_fst.comp v hC
  have he : (fun u : collapseTangentSubmodule x => (P.flow (x,y u) (r u)).1)
      =ᶠ[nhds v] (fun u=>(actualRadialExp P x hx u).val) := by
    filter_upwards [I.continuous.continuousAt.eventually_ne hv] with u hu
    have hne : u ≠ 0 := fun h => hu (by rw [h];rfl)
    simp [actualRadialExp,actualBoundaryRadialFlowEndpoint,hne,boundaryNormalize,r,y]
  exact hh.congr_of_eventuallyEq he.symm

theorem actualRadialExpDifferentialFormula {n : ℕ} {F : SphereMetric (Fin (n+1))}
    {hAtlas : HasAtlas (ι:=Fin (n+1)) n}
    (P : ActualUnitFlowFamily F hAtlas) (x : Vec (Fin (n+1))) (hx : OnSphere x)
    (v w : collapseTangentSubmodule x) (hv : v.val≠0) :
    let r := F.F x v.val
    let y := r⁻¹ • v.val
    let a := actualGaugeDerivative F x v.val w.val
    let u := actualNormalizedAngularDerivative F x v.val w.val
    let z := (x,y)
    fderiv ℝ (fun v=>(actualRadialExp P x hx v).val) v w=
      a • (P.flow z r).2+(actualFamilyVariation P z (0,u) r).1 := by
  let r := F.F x v.val
  let y := r⁻¹ • v.val
  let a := actualGaugeDerivative F x v.val w.val
  let u := actualNormalizedAngularDerivative F x v.val w.val
  let z := (x,y)
  let c := fun s : ℝ => v+s • w
  have hr : 0<r := F.positive _ _ hx v.property hv
  have hy : Tangent x y := by unfold y Tangent;rw [dotSmulRight,show dot x v.val=0 from v.property,mul_zero]
  have hy1 : F.F x y=1 := by unfold y;rw [F.posHomogeneous _ _ _ hx v.property (inv_pos.mpr hr),inv_mul_cancel₀ (ne_of_gt hr)]
  have hz : z∈finslerUnitTangentLocus F := ⟨hx,hy,hy1⟩
  have hline : HasDerivAt c w 0 := by simpa [c] using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add v
  have hlineV : HasDerivAt (fun s : ℝ=>v.val+s • w.val) w.val 0 := affineHasDerivAt _ _ _
  have hR := (actualNormFibreSmooth F x v.val hx v.property hv).differentiableAt (by simp)
  have hrd : HasDerivAt (fun s : ℝ=>F.F x (v.val+s • w.val)) a 0 :=
    (show HasFDerivAt (F.F x) (fderiv ℝ (F.F x) v.val) (v.val+(0:ℝ) • w.val) by simpa using hR.hasFDerivAt).comp_hasDerivAt 0 hlineV
  have hyd := actualNormalizedVelocityCurveDerivative F x v.val w.val hx v.property w.property hv
  have hmap := hrd.prodMk ((hasDerivAt_const (0:ℝ) x).prodMk hyd)
  have hJ := actualJointTimeInitialContDiffAt P.A P.smoothA P.compactA P.flow P.initial P.solution r z
  have hFd := (hJ.differentiableAt (by norm_num)).hasFDerivAt
  have hd := (show HasFDerivAt (fun p : ℝ×(Vec (Fin (n+1))×Vec (Fin (n+1)))=>P.flow p.2 p.1) (fderiv ℝ (fun p : ℝ×(Vec (Fin (n+1))×Vec (Fin (n+1)))=>P.flow p.2 p.1) (r,z)) (F.F x (v.val+(0:ℝ) • w.val),x,(F.F x (v.val+(0:ℝ) • w.val))⁻¹ • (v.val+(0:ℝ) • w.val)) by simpa [r,z,y] using hFd).comp_hasDerivAt 0 hmap
  have hd' := (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp_hasDerivAt 0 hd
  have hFormula := actualJointTimeInitialDerivative P.A P.smoothA P.compactA P.flow P.initial
    P.solution P.initialSmooth r z a (0,u)
  have hnear : (fun s : ℝ=>(P.flow (x,(F.F x (v.val+s • w.val))⁻¹ • (v.val+s • w.val))
      (F.F x (v.val+s • w.val))).1)=ᶠ[nhds 0] (fun s=>(actualRadialExp P x hx (c s)).val) := by
    filter_upwards [hlineV.continuousAt.eventually_ne (show v.val+(0:ℝ) • w.val ≠ 0 by simpa using hv)] with s hs
    simp [actualRadialExp,actualBoundaryRadialFlowEndpoint,boundaryNormalize,c,hs]
  have hExp := (actualRadialExpSmoothAwayZero P x hx v hv).differentiableAt (by norm_num)
  have hExp' := (show HasFDerivAt (fun v=>(actualRadialExp P x hx v).val) (fderiv ℝ (fun v=>(actualRadialExp P x hx v).val) v) (c 0) by simpa [c] using hExp.hasFDerivAt).comp_hasDerivAt 0 hline
  have hh := hExp'.unique (hd'.congr_of_eventuallyEq hnear.symm)
  change fderiv ℝ (fun v=>(actualRadialExp P x hx v).val) v w=
    (fderiv ℝ (fun p : ℝ×(Vec (Fin (n+1))×Vec (Fin (n+1)))=>P.flow p.2 p.1) (r,z) (a,(0,u))).1 at hh
  rw [hFormula] at hh
  change _=a • (P.A (P.flow z r)).1+(actualFamilyVariation P z (0,u) r).1 at hh
  rw [←P.registerA (P.unitInvariant z hz r),intrinsicAmbientFieldFirstComponent F hAtlas _
    (P.unitInvariant z hz r)] at hh
  exact hh

end
end HomogeneousRanders
