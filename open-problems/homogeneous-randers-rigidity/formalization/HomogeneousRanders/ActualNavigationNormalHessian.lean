import HomogeneousRanders.ActualNavigationHamiltonian
import HomogeneousRanders.RestrictedDualInverseProof

/-! The true support Hessian of round-plus-wind on the normal
plane is the round identity; the original primal Hessian follows
from the proved restricted Legendre inverse, not a new metric. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology
variable {m : ℕ}

theorem actualNavigationSupportFirstDerivative
    (F : SphereMetric (Fin m)) (A : Matrix (Fin m) (Fin m) ℝ)
    (hNav : NavigationSupport F.F A)
    (x p W : Vec (Fin m)) (hx : OnSphere x)
    (hp : Tangent x p) (hpn : p≠0) (hW : Tangent x W) :
    fderiv ℝ (support F.F x) p W=
      (roundLength p)⁻¹*dot p W+dot W (ambientAct A x) := by
  have hH := (actualAmbientSupportSmooth F x p hx hp hpn).differentiableAt (by simp)
  have hD := hH.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) (affineHasDerivAt p W 0) (by simp)
  have hR := roundLengthDirectionalDerivative p W hpn
  have hpair : HasDerivAt (fun s : ℝ=>dot (p+s • W) (ambientAct A x))
      (dot W (ambientAct A x)) 0 := by
    have he : (fun s : ℝ=>dot (p+s • W) (ambientAct A x))=
      (fun s=>dot p (ambientAct A x)+s*dot W (ambientAct A x)) := by
      funext s;rw [dotAddLeft,dotSmulLeft]
    rw [he]
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (dot W (ambientAct A x))).const_add (dot p (ambientAct A x))
  have he : (fun s : ℝ=>roundLength (p+s • W)+dot (p+s • W) (ambientAct A x))=
      (fun s=>support F.F x (p+s • W)) := by
    funext s
    exact (hNav x _ hx (tangentAffine x p W hp hW s)).symm
  have hd := hR.add hpair
  change HasDerivAt (fun s : ℝ=>roundLength (p+s • W)+dot (p+s • W) (ambientAct A x)) _ 0 at hd
  rw [he] at hd
  exact hD.unique hd

theorem actualNavigationSupportNormalHessian
    (F : SphereMetric (Fin m)) (A : Matrix (Fin m) (Fin m) ℝ)
    (hNav : NavigationSupport F.F A)
    (x p Z W : Vec (Fin m)) (hx : OnSphere x)
    (hp : Tangent x p) (hpp : dot p p=1)
    (hZ : Tangent x Z) (hW : Tangent x W)
    (hZp : dot p Z=0) (hWp : dot p W=0) :
    supportHessian F x p Z W=dot Z W := by
  let R := fun s : ℝ=>roundLength (p+s • Z)
  have hpn : p≠0 := by intro h;rw [h] at hpp;simp [dot] at hpp
  have hR0 : R 0=1 := by simp [R,roundLength,hpp]
  have hRd : HasDerivAt R 0 0 := by
    simpa [R,hZp] using roundLengthDirectionalDerivative p Z hpn
  have hpair : (fun s : ℝ=>dot (p+s • Z) W)=(fun s=>s*dot Z W) := by
    funext s;rw [dotAddLeft,dotSmulLeft,hWp,zero_add]
  have hpairD : HasDerivAt (fun s : ℝ=>dot (p+s • Z) W) (dot Z W) 0 := by
    rw [hpair];simpa using (hasDerivAt_id (0:ℝ)).mul_const (dot Z W)
  have hcoef := hRd.inv (by rw [hR0];norm_num)
  have hside := (hcoef.mul hpairD).add_const (dot W (ambientAct A x))
  have hside' : HasDerivAt (fun s=> (R s)⁻¹*dot (p+s • Z) W+dot W (ambientAct A x))
      (dot Z W) 0 := by
    convert hside using 1
    simp [hR0,hWp]
  have hHd := (actualAmbientSupportSmooth F x p hx hp hpn).fderiv_right (m := (⊤ : ℕ∞)) (by simp) |>.differentiableAt (by simp)
  have hclm := hHd.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) (affineHasDerivAt p Z 0) (by simp)
  have horig : HasDerivAt (fun s : ℝ=>fderiv ℝ (support F.F x) (p+s • Z) W)
      (supportHessian F x p Z W) 0 := by
    simpa [supportHessian] using hclm.clm_apply (hasDerivAt_const (0:ℝ) W)
  have hnear : ∀ᶠ s : ℝ in nhds 0,p+s • Z≠0 := by
    have hc : Continuous (fun s : ℝ=>p+s • Z) := by fun_prop
    exact hc.continuousAt.eventually (isOpen_compl_singleton.mem_nhds (by simpa using hpn))
  have he : (fun s=> (R s)⁻¹*dot (p+s • Z) W+dot W (ambientAct A x))
      =ᶠ[nhds 0](fun s=>fderiv ℝ (support F.F x) (p+s • Z) W) := by
    filter_upwards [hnear] with s hs
    exact (actualNavigationSupportFirstDerivative F A hNav x _ W hx
      (tangentAffine x p Z hp hZ s) hs hW).symm
  exact horig.unique (hside'.congr_of_eventuallyEq he.symm)

theorem actualNavigationNormalPrimalHessian
    (F : SphereMetric (Fin m)) (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : Skew A) (hNav : NavigationSupport F.F A)
    (x y Z V : Vec (Fin m)) (hx : OnSphere x) (hy : Tangent x y)
    (hu : F.F x y=1)
    (hZ : Tangent x Z) (hV : Tangent x V)
    (hZp : dot (y-ambientAct A x) Z=0)
    (hVp : dot (y-ambientAct A x) V=0) :
    fibreHessian F.F x y Z V=dot Z V/(1+dot (y-ambientAct A x) (ambientAct A x)) := by
  let p := y-ambientAct A x
  have hs := actualNavigationMomentumDirection F A hA hNav x y hx hy hu
  have hround : roundUnitMomentum F x y=p := by
    let q := primalMomentum F x y
    have hq : q=roundLength q • p := hs.2.2.1
    change (roundLength q)⁻¹ • q=p
    calc
      _=(roundLength q)⁻¹ • (roundLength q • p) := congrArg (fun u=>(roundLength q)⁻¹ • u) hq
      _=p := by rw [smul_smul,inv_mul_cancel₀ hs.2.2.2.1.ne',one_smul]
  obtain ⟨hp,hpp,hdual⟩ := actualRoundUnitMomentumDualVelocity F x y hx hy hu
  rw [hround] at hp hpp hdual
  obtain ⟨W,hW,_⟩ := actualRestrictedDualInverseGeneral F x p y hx hp hpp hdual Z hZ hZp
  have hdiffT : Tangent x (W-Z) := by
    change dot x (W-Z)=0
    rw [dotSubRight,show dot x W=0 from hW.1,show dot x Z=0 from hZ,sub_zero]
  have hdiffp : dot p (W-Z)=0 := by rw [dotSubRight,hW.2.1,hZp,sub_zero]
  have hB := hW.2.2.1 (W-Z) hdiffT hdiffp
  rw [actualNavigationSupportNormalHessian F A hNav x p W (W-Z) hx hp hpp
    hW.1 hdiffT hW.2.1 hdiffp] at hB
  have hself : dot (W-Z) (W-Z)=0 := by rw [dotSubLeft,hB,sub_self]
  have he := sub_eq_zero.mp (roundDotSelfZero _ hself)
  have hH := hNav x p hx hp
  have hr : roundLength p=1 := by simp [roundLength,hpp]
  rw [hr] at hH
  exact (hW.2.2.2 V hV hVp).trans (by rw [he,hH])

end
end HomogeneousRanders
