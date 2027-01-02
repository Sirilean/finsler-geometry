import HomogeneousRanders.ActualComplexConservation

namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff

def complexFlowRotation {l:ℕ} (θ:ℝ) (x:Vec (CIndex l)):Vec (CIndex l):=
  Real.cos θ • x+Real.sin θ • cVertical x

theorem cVertical_add {l:ℕ} (x y:Vec (CIndex l)):cVertical (x+y)=cVertical x+cVertical y:=cVerticalLinear.map_add _ _

theorem cVertical_smul {l:ℕ} (a:ℝ) (x:Vec (CIndex l)):cVertical (a • x)=a • cVertical x:=cVerticalLinear.map_smul _ _

theorem complexFlowRotation_add {l:ℕ} (θ:ℝ) (x y:Vec (CIndex l)):
    complexFlowRotation θ (x+y)=complexFlowRotation θ x+complexFlowRotation θ y:=by
  unfold complexFlowRotation;rw [cVertical_add];simp [smul_add];abel

theorem complexFlowRotation_smul {l:ℕ} (θ a:ℝ) (x:Vec (CIndex l)):
    complexFlowRotation θ (a • x)=a • complexFlowRotation θ x:=by
  unfold complexFlowRotation;rw [cVertical_smul,smul_add]
  simp only [smul_smul];rw [mul_comm a (Real.cos θ),mul_comm a (Real.sin θ)]

theorem complexFlowRotation_comp {l:ℕ} (α β:ℝ) (x:Vec (CIndex l)):
    complexFlowRotation α (complexFlowRotation β x)=complexFlowRotation (α+β) x:=by
  unfold complexFlowRotation
  rw [cVertical_add,cVertical_smul,cVertical_smul,cVertical_square,Real.cos_add,Real.sin_add]
  funext i;simp;ring

theorem complexFlowRotation_zero {l:ℕ} (x:Vec (CIndex l)):complexFlowRotation 0 x=x:=by simp [complexFlowRotation]

theorem complexFlowRotation_J {l:ℕ} (θ:ℝ) (x:Vec (CIndex l)):
    complexFlowRotation θ (cVertical x)=cVertical (complexFlowRotation θ x):=by
  unfold complexFlowRotation
  rw [cVertical_add,cVertical_smul,cVertical_smul,cVertical_square]

theorem complexFlowRotation_derivative {l:ℕ} (b:ℝ) (X:ℝ→Vec (CIndex l)) (t:ℝ) (v:Vec (CIndex l))
    (hX:HasDerivAt X v t):
    HasDerivAt (fun u=>complexFlowRotation (b*u) (X u))
      (complexFlowRotation (b*t) (v+b • cVertical (X t))) t:=by
  have hb:HasDerivAt (fun u:ℝ=>b*u) b t:=by simpa using (hasDerivAt_id t).const_mul b
  have hc:HasDerivAt (fun u:ℝ=>Real.cos (b*u)) (-b*Real.sin (b*t)) t:=by
    convert (Real.hasDerivAt_cos (b*t)).comp t hb using 1;ring
  have hs:HasDerivAt (fun u:ℝ=>Real.sin (b*u)) (b*Real.cos (b*t)) t:=by
    convert (Real.hasDerivAt_sin (b*t)).comp t hb using 1;ring
  have hJ:=cVerticalLinear.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hX
  have hd:HasDerivAt (fun u=>Real.cos (b*u) • X u+Real.sin (b*u) • cVertical (X u))
      ((-b*Real.sin (b*t)) • X t+Real.cos (b*t) • v+
      ((b*Real.cos (b*t)) • cVertical (X t)+Real.sin (b*t) • cVertical v)) t:=
    by
      rw [add_comm ((-b*Real.sin (b*t)) • X t),add_comm ((b*Real.cos (b*t)) • cVertical (X t))]
      exact (hc.smul hX).add (hs.smul hJ)
  convert hd using 1
  unfold complexFlowRotation
  rw [cVertical_add,cVertical_smul,cVertical_square]
  funext i;simp;ring

theorem actual_complex_coupled_solution {l:ℕ} (c b:ℝ) (X N:ℝ→Vec (CIndex l))
    (hX:∀ t,HasDerivAt X (c • N t+b • cVertical (X t)) t)
    (hN:∀ t,HasDerivAt N ((-c) • X t+b • cVertical (N t)) t):
    ∀ t,X t=complexFlowRotation (b*t) (Real.cos (c*t) • X 0+Real.sin (c*t) • N 0):=by
  let A:=fun t=>complexFlowRotation (-b*t) (X t)
  let B:=fun t=>complexFlowRotation (-b*t) (N t)
  have hA:∀ t,HasDerivAt A (c • B t) t:=by
    intro t
    have H:=complexFlowRotation_derivative (-b) X t _ (hX t)
    have he:c • N t+b • cVertical (X t)+(-b) • cVertical (X t)=c • N t:=by
      simp [neg_smul]
    rw [he,complexFlowRotation_smul] at H
    exact H
  have hB:∀ t,HasDerivAt B ((-c) • A t) t:=by
    intro t
    have H:=complexFlowRotation_derivative (-b) N t _ (hN t)
    have he:(-c) • X t+b • cVertical (N t)+(-b) • cVertical (N t)=(-c) • X t:=by
      simp [neg_smul]
    rw [he,complexFlowRotation_smul] at H
    exact H
  let U:=fun t=>Real.cos (c*t) • A t-Real.sin (c*t) • B t
  let V:=fun t=>Real.sin (c*t) • A t+Real.cos (c*t) • B t
  have hU:∀ t,HasDerivAt U 0 t:=by
    intro t
    have hC:HasDerivAt (fun u:ℝ=>c*u) c t:=by simpa using (hasDerivAt_id t).const_mul c
    have h1:HasDerivAt (fun u:ℝ=>Real.cos (c*u)) (-c*Real.sin (c*t)) t:=by convert (Real.hasDerivAt_cos _).comp t hC using 1;ring
    have h2:HasDerivAt (fun u:ℝ=>Real.sin (c*u)) (c*Real.cos (c*t)) t:=by convert (Real.hasDerivAt_sin _).comp t hC using 1;ring
    convert ((h1.smul (hA t)).sub (h2.smul (hB t))) using 1
    funext i;simp;ring
  have hV:∀ t,HasDerivAt V 0 t:=by
    intro t
    have hC:HasDerivAt (fun u:ℝ=>c*u) c t:=by simpa using (hasDerivAt_id t).const_mul c
    have h1:HasDerivAt (fun u:ℝ=>Real.cos (c*u)) (-c*Real.sin (c*t)) t:=by convert (Real.hasDerivAt_cos _).comp t hC using 1;ring
    have h2:HasDerivAt (fun u:ℝ=>Real.sin (c*u)) (c*Real.cos (c*t)) t:=by convert (Real.hasDerivAt_sin _).comp t hC using 1;ring
    convert ((h2.smul (hA t)).add (h1.smul (hB t))) using 1
    funext i;simp;ring
  have hConst (W:ℝ→Vec (CIndex l)) (hW:∀ t,HasDerivAt W 0 t) (t:ℝ):W t=W 0:=by
    funext i
    exact zeroDerivativeGlobal (fun r=>W r i)
      (fun r=>by simpa using (ContinuousLinearMap.proj i).hasFDerivAt.comp_hasDerivAt r (hW r)) t 0
  have hU0:U 0=X 0:=by simp [U,A,complexFlowRotation_zero]
  have hV0:V 0=N 0:=by simp [V,B,complexFlowRotation_zero]
  intro t
  have hE:A t=Real.cos (c*t) • U t+Real.sin (c*t) • V t:=by
    unfold U V
    funext i;simp
    have H:=Real.sin_sq_add_cos_sq (c*t)
    linear_combination -(A t i) * H
  rw [hConst U hU t,hU0,hConst V hV t,hV0] at hE
  have H:=congrArg (complexFlowRotation (b*t)) hE
  unfold A at H
  rw [complexFlowRotation_comp,show b*t+(-b)*t=0 by ring,complexFlowRotation_zero] at H
  exact H

theorem actual_complex_geodesic_formula {l d:ℕ} (hl:2≤l) (special:Bool) (hls:special=true→3≤l)
    (F:SphereMetric (CIndex l)) (hF:ComplexStandardInvariant special F) (hAtlas:HasAtlas (ι:=CIndex l) d)
    (γ:ℝ→Vec (CIndex l)) (hγ:UnitGeodesic d F γ)
    (hs:|complexMomentumParameter (γ 0) (primalMomentum F (γ 0) (deriv γ 0))|<1):
    let s:=complexMomentumParameter (γ 0) (primalMomentum F (γ 0) (deriv γ 0))
    let c:=complexProfileC hl F s
    let b:=deriv (actualComplexPhi hl F) s
    let n:=roundUnitMomentum F (γ 0) (deriv γ 0)
    ∀ t,γ t=complexFlowRotation (b*t) (Real.cos (c*t) • γ 0+Real.sin (c*t) • n):=by
  have H:=actual_complex_normalized_dynamics hl special hls F hF hAtlas γ hγ hs
  exact actual_complex_coupled_solution _ _ γ (fun t=>roundUnitMomentum F (γ t) (deriv γ t)) (fun t=>(H t).1) (fun t=>(H t).2)

end
end HomogeneousRanders
