import HomogeneousRanders.ActualQuotientIsometryLift
import HomogeneousRanders.ActualSphereActionRegularCover

/-! The inverse of the realized sphere bijection has genuine
smooth local expressions in the actual stereographic charts.
A radial normalization and the already proved finite smooth
patch construction produce a global ambient representative. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff

def actualRegularSphereMapEquiv {n:ℕ} (hn:1<n)
    (b:Vec (Fin (n+1))→Vec (Fin (n+1))) (hb:ContDiff ℝ ∞ b)
    (hS:∀ x,OnSphere x→OnSphere (b x))
    (hReg:∀ x:RoundSphereType n,∀ v,Tangent x.val v→fderiv ℝ b x.val v=0→v=0)
    (hSurj:Function.Surjective (actualSphereMap_subtype b hS)):
    RoundSphereType n≃RoundSphereType n:=
  Equiv.ofBijective _ (actualRegularSphereMap_bijective hn b hb hS hReg hSurj)

def actualRegularSphereInverseRadial {n:ℕ}
    (E:RoundSphereType n≃RoundSphereType n) (p:Vec (Fin (n+1))):Vec (Fin (n+1)):=
  if hp:p=0 then 0 else (E.symm (sphereNormalizePoint p hp)).val

theorem actualRegularSphereInverse_onSphere {n:ℕ}
    (E:RoundSphereType n≃RoundSphereType n) (y:RoundSphereType n):
    actualRegularSphereInverseRadial E y.val=(E.symm y).val:=by
  have h:y.val≠0:=by intro h;have H:=y.property;rw [h] at H;norm_num [OnSphere,dot] at H
  unfold actualRegularSphereInverseRadial
  rw [dif_neg h,sphereNormalizePoint_onSphere]

theorem actualRegularSphereInverse_smoothAt {n:ℕ} (hn:1<n)
    (b:Vec (Fin (n+1))→Vec (Fin (n+1))) (hb:ContDiff ℝ ∞ b)
    (hS:∀ x,OnSphere x→OnSphere (b x))
    (hReg:∀ x:RoundSphereType n,∀ v,Tangent x.val v→fderiv ℝ b x.val v=0→v=0)
    (hSurj:Function.Surjective (actualSphereMap_subtype b hS))
    (y:RoundSphereType n):
    ContDiffAt ℝ ∞ (actualRegularSphereInverseRadial
      (actualRegularSphereMapEquiv hn b hb hS hReg hSurj)) y.val:=by
  let E:=actualRegularSphereMapEquiv hn b hb hS hReg hSurj
  let x:=E.symm y
  have hx:b x.val=y.val:=congrArg Subtype.val (E.apply_symm_apply y)
  obtain ⟨s,t,hs,ht,hxs,hxt,e,heSrc,he,hInv⟩:=
    actualRegularSphereChartLocalInverse b hb hS x (hReg x)
  rw [hx] at hxt hInv
  let q:=actualStereoY s x.val
  let r:=actualStereoY t y.val
  have hXq:actualStereoX s q=x.val:=actualStereoRightInverse s hs x.val x.property hxs
  have heq:e q=r:=by rw [show e q=_ from congrFun he q,hXq,hx]
  have hr:r∈e.target:=by rw [←heq];exact e.map_source heSrc
  have heInv:e.symm r=q:=by rw [←heq];exact e.left_inv heSrc
  let Y:=fun p:Vec (Fin (n+1))=>(roundLength p)⁻¹ • p
  have hy:y.val≠0:=by intro h;have H:=y.property;rw [h] at H;norm_num [OnSphere,dot] at H
  have hY:ContDiffAt ℝ ∞ Y y.val:=by
    have hL:ContDiffAt ℝ ∞ roundLength y.val:=by
      unfold roundLength
      exact (show ContDiff ℝ ∞ (fun z:Vec (Fin (n+1))=>dot z z) by unfold dot;fun_prop).contDiffAt.sqrt
        (roundDotSelfPositive _ hy).ne'
    exact (hL.inv (roundLengthPositive _ hy).ne').smul contDiffAt_id
  have hY0:Y y.val=y.val:=congrArg Subtype.val (sphereNormalizePoint_onSphere y)
  let Q:=fun p=>actualStereoY t (Y p)
  have hQ:ContDiffAt ℝ ∞ Q y.val:=by
    have H:=actualStereoYSmoothAt t y.val hxt
    rw [←hY0] at H
    exact H.comp y.val hY
  have hQ0:Q y.val=r:=by simp [Q,hY0,r]
  let X:=fun p=>actualStereoX s (e.symm (Q p))
  have hX:ContDiffAt ℝ ∞ X y.val:=by
    have H:=hInv
    change ContDiffAt ℝ ∞ e.symm r at H
    rw [←hQ0] at H
    exact (actualStereoXSmooth s).contDiffAt.comp y.val (H.comp y.val hQ)
  have hX0:X y.val=x.val:=by simp [X,hQ0,heInv,hXq]
  have hN:∀ᶠ p in nhds y.val,p≠0:=isOpen_compl_singleton.mem_nhds hy
  have hQnear:∀ᶠ p in nhds y.val,Q p∈e.target:=
    hQ.continuousAt.eventually (by rw [hQ0];exact e.open_target.mem_nhds hr)
  have hYnear:∀ᶠ p in nhds y.val,Y p∈actualStereoDomain t:=
    hY.continuousAt.eventually (by rw [hY0];exact (actualStereoDomainOpen t).mem_nhds hxt)
  have hBnear:∀ᶠ p in nhds y.val,b (X p)∈actualStereoDomain t:=
    (hb.continuous.continuousAt.comp hX.continuousAt).eventually
      (by simp only [Function.comp_apply]; rw [hX0,hx];exact (actualStereoDomainOpen t).mem_nhds hxt)
  apply hX.congr_of_eventuallyEq
  filter_upwards [hN,hQnear,hYnear,hBnear] with p hp hpr hpy hpb
  have hEq:e (e.symm (Q p))=Q p:=e.right_inv hpr
  rw [show e (e.symm (Q p))=actualStereoY t (b (X p)) from congrFun he (e.symm (Q p))] at hEq
  have hXS:OnSphere (X p):=actualStereoXUnit s hs _
  have hYS:OnSphere (Y p):=normalizedRoundDirection p hp
  have hBX:b (X p)=Y p:=by
    calc
      _=actualStereoX t (actualStereoY t (b (X p))):=
        (actualStereoRightInverse t ht _ (hS _ hXS) hpb).symm
      _=actualStereoX t (actualStereoY t (Y p)):=by rw [hEq]
      _=Y p:=actualStereoRightInverse t ht _ hYS hpy
  let Z:RoundSphereType n:=⟨X p,hXS⟩
  have hE:E Z=sphereNormalizePoint p hp:=Subtype.ext hBX
  have hEZ:Z=E.symm (sphereNormalizePoint p hp):=E.injective (hE.trans (E.apply_symm_apply _).symm)
  unfold actualRegularSphereInverseRadial
  rw [dif_neg hp]
  exact congrArg Subtype.val hEZ.symm

def actualRegularSphereDiffeomorphism {n:ℕ} (hn:1<n)
    (b:Vec (Fin (n+1))→Vec (Fin (n+1))) (hb:ContDiff ℝ ∞ b)
    (hS:∀ x,OnSphere x→OnSphere (b x))
    (hReg:∀ x:RoundSphereType n,∀ v,Tangent x.val v→fderiv ℝ b x.val v=0→v=0)
    (hSurj:Function.Surjective (actualSphereMap_subtype b hS)):
    SphereDiffeomorphism (Fin (n+1)):=by
  let E:=actualRegularSphereMapEquiv hn b hb hS hReg hSurj
  let I:=actualRegularSphereInverseRadial E
  let K:Set (Vec (Fin (n+1))):={x|OnSphere x}
  have hex := sphereRadialSmoothCompactExtension n I
    (fun x hx=>⟨I,actualRegularSphereInverse_smoothAt hn b hb hS hReg hSurj ⟨x,hx⟩,
      Filter.Eventually.of_forall (fun _ _=>rfl)⟩)
  let c := Classical.choose hex
  have hc : ContDiff ℝ ∞ c := (Classical.choose_spec hex).1
  have hcEq : EqOn I c K := (Classical.choose_spec hex).2.2
  have hC:∀ y:RoundSphereType n,c y.val=(E.symm y).val:=by
    intro y
    rw [←hcEq y.property]
    exact actualRegularSphereInverse_onSphere E y
  exact
    {f:=b
     inv:=c
     smoothF:=hb
     smoothInv:=hc
     intoSphere:=hS
     invIntoSphere:=fun x hx=>by rw [hC ⟨x,hx⟩];exact (E.symm ⟨x,hx⟩).property
     leftInverse:=fun x hx=>by
       let X:RoundSphereType n:=⟨x,hx⟩
       change c (E X).val=X.val
       rw [hC,E.symm_apply_apply]
     rightInverse:=fun x hx=>by
       let X:RoundSphereType n:=⟨x,hx⟩
       rw [hC X]
       exact congrArg Subtype.val (E.apply_symm_apply X)}

end
end HomogeneousRanders
