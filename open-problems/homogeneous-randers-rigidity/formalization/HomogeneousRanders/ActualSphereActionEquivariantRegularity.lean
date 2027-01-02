import HomogeneousRanders.ActualSphereActionSardRegularPoint

/-! Transitivity on source and target turns the genuine
nonzero equivariant sphere map into a smooth surjection,
and then transports one Sard-regular tangent derivative
to every point using the actual derivative of the action. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff

theorem actualEquivariantSphereMap_surjective {n:ℕ} {F:SphereMetric (Fin (n+1))}
    {G:Type*} [Group G]
    (σ:G→*ActualFinslerIsometryGroup F)
    (ρ:G→* (Vec (Fin (n+1))→L[ℝ]Vec (Fin (n+1))))
    (C:RoundSphereType n≃ₜRoundSphereType n)
    (hC:∀ g:G,∀ x:RoundSphereType n,(C ((σ g).val x)).val=ρ g (C x).val)
    (hTrans:∀ x y:RoundSphereType n,∃ g:G,(σ g).val x=y)
    (b:Vec (Fin (n+1))→Vec (Fin (n+1))) (hS:∀ x,OnSphere x→OnSphere (b x))
    (hbEq:∀ g:G,∀ x:RoundSphereType n,b ((σ g).val x).val=ρ g (b x.val)):
    Function.Surjective (actualSphereMap_subtype b hS):=by
  intro y
  let x0:RoundSphereType n:=⟨actualStereoX 1 0,actualStereoXUnit 1 (by norm_num) 0⟩
  let z:=C.symm (actualSphereMap_subtype b hS x0)
  let w:=C.symm y
  obtain ⟨g,hg⟩:=hTrans z w
  have hρ:ρ g (b x0.val)=y.val:=by
    have H:=hC g z
    rw [hg] at H
    unfold z w at H
    rw [C.apply_symm_apply,C.apply_symm_apply] at H
    exact H.symm
  refine ⟨(σ g).val x0,Subtype.ext ?_⟩
  exact (hbEq g x0).trans hρ

theorem actualEquivariantSphereMap_derivative {n:ℕ} {F:SphereMetric (Fin (n+1))}
    {G:Type*} [Group G]
    (σ:G→*ActualFinslerIsometryGroup F)
    (ρ:G→* (Vec (Fin (n+1))→L[ℝ]Vec (Fin (n+1))))
    (b:Vec (Fin (n+1))→Vec (Fin (n+1))) (hb:ContDiff ℝ ∞ b)
    (hbEq:∀ g:G,∀ x:RoundSphereType n,b ((σ g).val x).val=ρ g (b x.val))
    (g:G) (x:RoundSphereType n) (v:Vec (Fin (n+1))) (hv:Tangent x.val v):
    fderiv ℝ b ((σ g).val x).val (fderiv ℝ (actualIsometryRepresentative (σ g)).f x.val v)=
      ρ g (fderiv ℝ b x.val v):=by
  let D:=actualIsometryRepresentative (σ g)
  have hD:actualSpherePermutation D=(σ g).val:=(actualIsometryRepresentative_spec (σ g)).2
  let γ:=actualNavigationTangentCurve x.val v
  obtain ⟨h0,hd,hγ⟩:=actualNavigationTangentCurveSpec x.val v x.property hv
  change γ 0 = x.val at h0
  have hA:HasDerivAt (fun t=>D.f (γ t)) (fderiv ℝ D.f x.val v) 0:=by
    have H:=((D.smoothF.differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hd)
    rwa [h0] at H
  have hL:HasDerivAt (fun t=>b (D.f (γ t)))
      (fderiv ℝ b (D.f x.val) (fderiv ℝ D.f x.val v)) 0:=by
    have H:=((hb.differentiable (by simp) (D.f (γ 0))).hasFDerivAt.comp_hasDerivAt 0 hA)
    rwa [h0] at H
  have hB:HasDerivAt (fun t=>b (γ t)) (fderiv ℝ b x.val v) 0:=by
    have H:=((hb.differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hd)
    rwa [h0] at H
  have hR:HasDerivAt (fun t=>ρ g (b (γ t))) (ρ g (fderiv ℝ b x.val v)) 0:=
    (ρ g).hasFDerivAt.comp_hasDerivAt 0 hB
  have he:(fun t=>b (D.f (γ t)))=fun t=>ρ g (b (γ t)):=by
    funext t
    have H:=hbEq g ⟨γ t,hγ t⟩
    rw [←hD] at H
    exact H
  rw [he] at hL
  have h:=hL.unique hR
  rwa [←hD]

theorem actualEquivariantSphereMap_tangentInjective {n:ℕ} {F:SphereMetric (Fin (n+1))}
    {G:Type*} [Group G]
    (σ:G→*ActualFinslerIsometryGroup F)
    (ρ:G→* (Vec (Fin (n+1))→L[ℝ]Vec (Fin (n+1))))
    (hTrans:∀ x y:RoundSphereType n,∃ g:G,(σ g).val x=y)
    (b:Vec (Fin (n+1))→Vec (Fin (n+1))) (hb:ContDiff ℝ ∞ b)
    (hS:∀ x,OnSphere x→OnSphere (b x))
    (hbEq:∀ g:G,∀ x:RoundSphereType n,b ((σ g).val x).val=ρ g (b x.val))
    (hSurj:Function.Surjective (actualSphereMap_subtype b hS)):
    ∀ x:RoundSphereType n,∀ v,Tangent x.val v→fderiv ℝ b x.val v=0→v=0:=by
  obtain ⟨z,hz⟩:=actualSphereMap_exists_regularPoint b hb hS hSurj
  intro x v hv hv0
  obtain ⟨g,hg⟩:=hTrans x z
  let D:=actualIsometryRepresentative (σ g)
  have hD:actualSpherePermutation D=(σ g).val:=(actualIsometryRepresentative_spec (σ g)).2
  have hDx:D.f x.val=z.val:=by rw [←hD] at hg;exact congrArg Subtype.val hg
  let w:=fderiv ℝ D.f x.val v
  have hw:Tangent z.val w:=by
    have H:=actualSphereDiffeomorphismDerivativeTangent D x.val v x.property hv
    rwa [hDx] at H
  have H:=actualEquivariantSphereMap_derivative σ ρ b hb hbEq g x v hv
  rw [hg,hv0,map_zero] at H
  have hzero:w=0:=hz w hw H
  have hi:=actualSphereDiffeomorphismDerivativeLeftInverse D x.val v x.property hv
  change fderiv ℝ D.inv (D.f x.val) w=v at hi
  rw [hzero,map_zero] at hi
  exact hi.symm

end
end HomogeneousRanders
