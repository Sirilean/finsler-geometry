import HomogeneousRanders.ActualSphereActionEquivariantRegularity

/-! A genuine regular sphere map has local smooth inverses in
the explicit stereographic charts. The inverse-function theorem
is applied to an ordinary Euclidean map, whose derivative
injectivity is proved from the true tangent map. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff

def actualStereoPointMap {n:ℕ} (s:ℝ) (hs:s*s=1) (q:Vec (Fin n)):RoundSphereType n:=
  ⟨actualStereoX s q,actualStereoXUnit s hs q⟩

theorem actualStereoPointMap_range {n:ℕ} (s:ℝ) (hs:s*s=1):
    Set.range (actualStereoPointMap (n:=n) s hs)={x:RoundSphereType n|x.val∈actualStereoDomain s}:=by
  ext x
  constructor
  · rintro ⟨q,rfl⟩
    exact actualStereoXDomain s hs q
  · intro hx
    exact ⟨actualStereoY s x.val,Subtype.ext (actualStereoRightInverse s hs x.val x.property hx)⟩

def actualStereoPointHomeomorph {n:ℕ} (s:ℝ) (hs:s*s=1):
    Vec (Fin n)≃ₜ{x:RoundSphereType n|x.val∈actualStereoDomain s} where
  toFun:=fun q=>⟨actualStereoPointMap s hs q,actualStereoXDomain s hs q⟩
  invFun:=fun x=>actualStereoY s x.val.val
  left_inv:=actualStereoLeftInverse s hs
  right_inv:=fun x=>Subtype.ext (Subtype.ext (actualStereoRightInverse s hs x.val.val x.val.property x.property))
  continuous_toFun:=((actualStereoXSmooth s).continuous.subtype_mk _).subtype_mk _
  continuous_invFun:=by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hc : Continuous (fun z : {y : RoundSphereType n | y.val ∈ actualStereoDomain s} => z.val.val) := continuous_subtype_val.comp continuous_subtype_val
    have h := (actualStereoYSmoothAt s x.val.val x.property).continuousAt.comp (f := fun z : {y : RoundSphereType n | y.val ∈ actualStereoDomain s} => z.val.val) (x := x) hc.continuousAt
    exact h

theorem actualStereoPointMap_openEmbedding {n:ℕ} (s:ℝ) (hs:s*s=1):
    IsOpenEmbedding (actualStereoPointMap (n:=n) s hs):=
  (((actualStereoDomainOpen (n:=n) s).preimage (continuous_subtype_val (p:=fun x => OnSphere x)))).isOpenEmbedding_subtypeVal.comp
    (actualStereoPointHomeomorph s hs).isOpenEmbedding

theorem actualRegularSphereChartLocalInverse {n:ℕ}
    (b:Vec (Fin (n+1))→Vec (Fin (n+1))) (hb:ContDiff ℝ ∞ b)
    (hS:∀ x,OnSphere x→OnSphere (b x))
    (x:RoundSphereType n) (hReg:∀ v,Tangent x.val v→fderiv ℝ b x.val v=0→v=0):
    ∃ s t:ℝ,s*s=1 ∧ t*t=1 ∧ x.val∈actualStereoDomain s ∧ b x.val∈actualStereoDomain t ∧
      ∃ e:OpenPartialHomeomorph (Vec (Fin n)) (Vec (Fin n)),
        actualStereoY s x.val∈e.source ∧
        (e:Vec (Fin n)→Vec (Fin n))=(fun q=>actualStereoY t (b (actualStereoX s q))) ∧
        ContDiffAt ℝ ∞ e.symm (actualStereoY t (b x.val)):=by
  obtain ⟨s,hs,hxs⟩:=actualStereoTwoCover x
  obtain ⟨t,ht,hxt⟩:=actualStereoTwoCover (actualSphereMap_subtype b hS x)
  let q:=actualStereoY s x.val
  let r:=actualStereoY t (b x.val)
  have hX:actualStereoX s q=x.val:=actualStereoRightInverse s hs x.val x.property hxs
  have hY:actualStereoX t r=b x.val:=actualStereoRightInverse t ht _ (hS _ x.property) hxt
  let f:=fun z:Vec (Fin n)=>actualStereoY t (b (actualStereoX s z))
  have hfq:f q=r:=by simp [f,hX,r]
  have hf:ContDiffAt ℝ ∞ f q:=by
    have hT:=actualStereoYSmoothAt t (b x.val) hxt
    rw [←hX] at hT
    have H := hT.comp q ((hb.contDiffAt (x:=actualStereoX s q)).comp q (actualStereoXSmooth s).contDiffAt)
    exact H
  let L:=fderiv ℝ f q
  have hL:L=(fderiv ℝ (actualStereoY t) (b x.val)).comp
      ((fderiv ℝ b x.val).comp (fderiv ℝ (actualStereoX s) q)):=by
    have hD:=((actualStereoYSmoothAt t (b x.val) hxt).differentiableAt (by simp)).hasFDerivAt
    rw [←hX] at hD
    have H:=hD.comp q (((hb.differentiable (by simp) (actualStereoX s q)).hasFDerivAt).comp q
      ((actualStereoXSmooth s).differentiable (by simp) q).hasFDerivAt)
    rw [hX] at H
    exact H.fderiv
  have hI:Function.Injective L:=by
    intro u v huv
    have h0:L (u-v)=0:=by rw [map_sub,huv,sub_self]
    let w:=fderiv ℝ (actualStereoX s) q (u-v)
    have hw:Tangent x.val w:=by rw [←hX];exact actualStereoXTangent s hs q (u-v)
    let z:=fderiv ℝ b x.val w
    have hz:Tangent (b x.val) z:=actualSphereMap_tangent b hb hS x.val w x.property hw
    have hZ:fderiv ℝ (actualStereoY t) (b x.val) z=0:=by rw [hL] at h0;exact h0
    have hRight:fderiv ℝ (actualStereoX t) r (fderiv ℝ (actualStereoY t) (b x.val) z)=z:=by
      rw [←hY] at hz ⊢
      exact actualStereoDifferentialRightInverse t ht r z hz
    have hz0:z=0:=by rw [hZ,map_zero] at hRight;exact hRight.symm
    have hw0:w=0:=hReg w hw hz0
    have hLeft:=actualStereoDifferentialLeftInverse s hs q (u-v)
    change fderiv ℝ (actualStereoY s) (actualStereoX s q) w=u-v at hLeft
    rw [hw0,map_zero] at hLeft
    exact sub_eq_zero.mp hLeft.symm
  have hSurj:Function.Surjective L:=LinearMap.injective_iff_surjective.mp hI
  let B:=(LinearEquiv.ofBijective L.toLinearMap ⟨hI,hSurj⟩).toContinuousLinearEquiv
  have hd:HasFDerivAt f (B : Vec (Fin n) →L[ℝ] Vec (Fin n)) q:=by
    have he : (B : Vec (Fin n) →L[ℝ] Vec (Fin n)) = L := by ext z; rfl
    rw [he]; exact (hf.differentiableAt (by simp)).hasFDerivAt
  let e:=hf.toOpenPartialHomeomorph f hd (by simp)
  have he: (e:Vec (Fin n)→Vec (Fin n))=f:=hf.toOpenPartialHomeomorph_coe hd (by simp)
  have hs0:q∈e.source:=hf.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hInv:ContDiffAt ℝ ∞ e.symm (f q):=hf.to_localInverse hd (by simp)
  rw [hfq] at hInv
  exact ⟨s,t,hs,ht,hxs,hxt,e,hs0,he,hInv⟩

end
end HomogeneousRanders
