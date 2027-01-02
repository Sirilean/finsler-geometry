import HomogeneousRanders.ActualRadialExponentialDifferential

/-! Absence of a genuine conjugate time implies injectivity
of the actual radial exponential derivative. Pairing with the
unit endpoint velocity detects the radial coefficient;
the remaining genuine angular Jacobi field has zero initial
position and hence cannot vanish twice before conjugacy. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology Set

theorem actualRadialExpDerivativeTangent {n : ℕ} {F : SphereMetric (Fin (n+1))}
    {hAtlas : HasAtlas (ι:=Fin (n+1)) n}
    (P : ActualUnitFlowFamily F hAtlas) (x : Vec (Fin (n+1))) (hx : OnSphere x)
    (v w : collapseTangentSubmodule x) (hv : v.val≠0) :
    Tangent (actualRadialExp P x hx v).val
      (fderiv ℝ (fun v=>(actualRadialExp P x hx v).val) v w) := by
  let E := fun v=>(actualRadialExp P x hx v).val
  let c := fun t : ℝ=>v+t • w
  have hc : HasDerivAt c w 0 := by simpa [c] using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add v
  have he := (actualRadialExpSmoothAwayZero P x hx v hv).differentiableAt (by norm_num)
  have hd := (show HasFDerivAt E (fderiv ℝ E v) (c 0) by simpa [c] using he.hasFDerivAt).comp_hasDerivAt 0 hc
  have hp := dotCurveDerivativeActual (fun t=>E (c t)) (fun t=>E (c t)) 0 _ _ hd hd
  have hEq : (fun t=>dot (E (c t)) (E (c t)))=(fun _=>(1:ℝ)) :=
    funext (fun t=>(actualRadialExp P x hx (c t)).property)
  rw [hEq] at hp
  have hh := hp.unique (hasDerivAt_const (0:ℝ) (1:ℝ))
  change dot (E v) (fderiv ℝ E v w)=0
  simp [c,dotSwapActual] at hh
  linarith

theorem actualRadialExpDerivativeNoConjugate {n : ℕ} {F : SphereMetric (Fin (n+1))}
    {hAtlas : HasAtlas (ι:=Fin (n+1)) n}
    (P : ActualUnitFlowFamily F hAtlas) (x : Vec (Fin (n+1))) (hx : OnSphere x)
    (v : collapseTangentSubmodule x) (hv : v.val≠0)
    (hNC : ¬ConjugateAt n F
      (fun t=>(P.flow (x,(F.F x v.val)⁻¹ • v.val) t).1) (F.F x v.val)) :
    Function.Injective (fderiv ℝ (fun v=>(actualRadialExp P x hx v).val) v) := by
  let E := fderiv ℝ (fun v=>(actualRadialExp P x hx v).val) v
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro w hw
  change w=0
  have hE : E w=0 := hw
  let r := F.F x v.val
  let y := r⁻¹ • v.val
  let a := actualGaugeDerivative F x v.val w.val
  let u := actualNormalizedAngularDerivative F x v.val w.val
  let z := (x,y)
  let γ := fun t=>(P.flow z t).1
  let J := fun t=>(actualFamilyVariation P z ((0:Vec (Fin (n+1))),u) t).1
  have hr : 0<r := F.positive _ _ hx v.property hv
  have hy : Tangent x y := by unfold Tangent y;rw [dotSmulRight,show dot x v.val=0 from v.property,mul_zero]
  have hy1 : F.F x y=1 := by unfold y;rw [F.posHomogeneous _ _ _ hx v.property (inv_pos.mpr hr),inv_mul_cancel₀ (ne_of_gt hr)]
  have hz : z∈finslerUnitTangentLocus F := ⟨hx,hy,hy1⟩
  obtain ⟨hu,hun⟩ := actualNormalizedAngularNormal F x v.val w.val hx v.property w.property hv
  obtain ⟨hJ,hJ0,hJd0,hJd⟩ := actualNormalAngularJacobi P x y u hx hy hu hy1 hun
  have hformula : E w=a • (P.flow z r).2+J r := actualRadialExpDifferentialFormula P x hx v w hv
  rw [hE] at hformula
  have hγ := P.geodesic z hz
  have hunit := hγ.1.2.1 r
  have hJnorm := (hJ.2.1 r).2
  rw [hγ.2 r] at hunit hJnorm
  let Y := (P.flow z r).2
  let X := (P.flow z r).1
  have hYn : Y≠0 := by intro h;have hh:=hunit.2.2;change F.F X Y=1 at hh;rw [h,F.zero _ hunit.1] at hh;norm_num at hh
  have hYY : 0<fibreHessian F.F X Y Y Y := F.strongConvex _ _ _ hunit.1 hunit.2.1 hYn hunit.2.1 hYn
  have hm := congrArg (fun W=>fibreHessian F.F X Y Y W) hformula
  have ha0 : a=0 := by
    change fibreHessian F.F X Y Y 0=fibreHessian F.F X Y Y (a • Y+J r) at hm
    change fibreHessian F.F X Y Y (J r)=0 at hJnorm
    unfold fibreHessian at hm hYY hJnorm
    simp only [map_zero,map_add,map_smul,smul_eq_mul,hJnorm,add_zero] at hm
    exact (mul_eq_zero.mp hm.symm).resolve_right (ne_of_gt hYY)
  have hJr : J r=0 := by rw [ha0,zero_smul,zero_add] at hformula;exact hformula.symm
  have hu0 : u=0 := by
    by_contra hune
    apply hNC
    exact ⟨J,hJ,hJ0,hJr,by rwa [hJd0]⟩
  have he : u=r⁻¹ • w.val := by change r⁻¹ • w.val-(a/r^2) • v.val=r⁻¹ • w.val;rw [ha0,zero_div,zero_smul,sub_zero]
  have hw0 : r⁻¹ • w.val=0 := he.symm.trans hu0
  exact Subtype.ext ((smul_eq_zero.mp hw0).resolve_left (inv_ne_zero (ne_of_gt hr)))

end
end HomogeneousRanders
