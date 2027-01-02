import HomogeneousRanders.MixedProfileSmooth

/-!
# Actual dual energy gradient identifies the inverse Legendre map

At each nonzero tangent covector p, the inverse primal Legendre
vector z obeys F(z)=H(p) and <p,z>=H(p)² by Euler homogeneity. Its
normalized vector is therefore the actual support maximizer. The
true dual energy derivative is the round pairing with z, and
differentiating this identity yields the inverse Hessian.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

def dualEnergy {ι : Type*} [Fintype ι] (F : SphereMetric ι)
    (x p : Vec ι) : ℝ := (support F.F x p)^2/2

theorem actualInversePairing {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x : Vec ι) (hx : OnSphere x)
    (p : tangentSubmodule x) (hp : p.val≠0) :
    dot p.val (actualIntrinsicInverse F x hx p).val=(support F.F x p.val)^2 := by
  let z := actualIntrinsicInverse F x hx p
  have hs := actualIntrinsicInverseSpec F x hx p hp
  have he := intrinsicGradientPairing F x hx z z
  rw [hs.2.2] at he
  rw [he,energyEulerActual F x z.val hx z.property hs.1]
  unfold energy
  rw [hs.2.1]
  ring

theorem actualInverseNormalizedMaximizer {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x : Vec ι) (hx : OnSphere x)
    (p : tangentSubmodule x) (hp : p.val≠0) :
    let H := support F.F x p.val
    let y := H⁻¹ • (actualIntrinsicInverse F x hx p).val
    Tangent x y ∧ F.F x y=1 ∧ dot p.val y=H := by
  let z := actualIntrinsicInverse F x hx p
  let H := support F.F x p.val
  have hH := supportPositiveAtTangent F x p.val hx p.property hp
    (supportSetsBounded F x p.val hx p.property hp p.val)
  have hs := actualIntrinsicInverseSpec F x hx p hp
  refine ⟨tangentScaled x z.val H⁻¹ z.property,?_,?_⟩
  · rw [F.posHomogeneous x z.val H⁻¹ hx z.property (inv_pos.mpr hH),hs.2.1]
    exact inv_mul_cancel₀ (ne_of_gt hH)
  · rw [dotSmulRight,actualInversePairing F x hx p hp]
    field_simp [ne_of_gt hH]

theorem actualDualEnergyDerivative {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x : Vec ι) (hx : OnSphere x)
    (p : tangentSubmodule x) (hp : p.val≠0) :
    ∀ u : Vec ι, fderiv ℝ (dualEnergy F x) p.val u=
      dot u (actualIntrinsicInverse F x hx p).val := by
  intro u
  let H := support F.F x p.val
  let y := H⁻¹ • (actualIntrinsicInverse F x hx p).val
  have hH := supportPositiveAtTangent F x p.val hx p.property hp
    (supportSetsBounded F x p.val hx p.property hp p.val)
  have hs := actualInverseNormalizedMaximizer F x hx p hp
  have hd := (actualAmbientSupportSmooth F x p.val hx p.property hp).differentiableAt (by simp)
  have hd' := supportDifferentialAtActualMax F x p.val y hx p.property hp
    hs.1 hs.2.1.le hs.2.2 hd u
  have hE := (hd.hasFDerivAt.pow 2).mul_const (2:ℝ)⁻¹
  have he : fderiv ℝ (dualEnergy F x) p.val =
      (support F.F x p.val) • fderiv ℝ (support F.F x) p.val := by
    unfold dualEnergy
    simp only [div_eq_mul_inv]
    convert hE.fderiv using 1
    apply ContinuousLinearMap.ext; intro a
    simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  rw [he,ContinuousLinearMap.smul_apply,smul_eq_mul,hd',dotSmulRight]
  unfold H
  field_simp [ne_of_gt hH]

theorem actualDualFibreHessian {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x : Vec ι) (hx : OnSphere x)
    (p u w : tangentSubmodule x) (hp : p.val≠0) :
    ((fderiv ℝ (fderiv ℝ (dualEnergy F x)) p.val) u.val) w.val =
      dot w.val ((fderiv ℝ (actualIntrinsicInverse F x hx) p) u).val := by
  let E := dualEnergy F x
  let g := actualIntrinsicInverse F x hx
  have hgs := (actualIntrinsicInverseSmooth F x hx p hp).differentiableAt (by simp)
  have hEs : ContDiffAt ℝ ∞ E p.val :=
    ((actualAmbientSupportSmooth F x p.val hx p.property hp).pow 2).div_const 2
  have hEd := hEs.fderiv_right (m := ∞) (by simp) |>.differentiableAt (by simp)
  have hb : HasFDerivAt (fderiv ℝ E) (fderiv ℝ (fderiv ℝ E) p.val) (p.val+(0:ℝ) • u.val) := by simpa using hEd.hasFDerivAt
  have h1clm := hb.comp_hasDerivAt (0:ℝ) (affineHasDerivAt p.val u.val 0)
  have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ E (p.val+t • u.val) w.val)
      (((fderiv ℝ (fderiv ℝ E) p.val) u.val) w.val) 0 := by
    simpa using h1clm.clm_apply (hasDerivAt_const (0:ℝ) w.val)
  have hline : HasDerivAt (fun t : ℝ => p+t • u) u 0 := by
    simpa only [Pi.add_def,id_eq,zero_add,one_smul] using (hasDerivAt_const (0:ℝ) p).add ((hasDerivAt_id (0:ℝ)).smul_const u)
  have hb2 : HasFDerivAt g (fderiv ℝ g p) (p+(0:ℝ) • u) := by simpa [g] using hgs.hasFDerivAt
  have h2g := hb2.comp_hasDerivAt (0:ℝ) hline
  let I := tangentInclusionCLM x
  have h2I := I.hasFDerivAt.comp_hasDerivAt (0:ℝ) h2g
  have h2 := (dotCLM w.val).hasFDerivAt.comp_hasDerivAt (0:ℝ) h2I
  have h2' : HasDerivAt (fun t : ℝ => dot w.val (g (p+t • u)).val)
      (dot w.val ((fderiv ℝ g p) u).val) 0 := by
    have hswap : ∀ z, dotCLM w.val z = dot w.val z := fun z => (dotCLM_apply w.val z).trans (dotSwapActual z w.val)
    simpa only [Function.comp_def,hswap] using h2
  have hc : Continuous (fun t : ℝ => (p+t • u).val) := by
    change Continuous (fun t : ℝ => p.val+t • u.val)
    fun_prop
  have hn : ∀ᶠ t in nhds (0:ℝ), (p+t • u).val≠0 :=
    hc.continuousAt.eventually (isOpen_compl_singleton.mem_nhds (by simpa using hp))
  have he : (fun t : ℝ => dot w.val (g (p+t • u)).val) =ᶠ[nhds 0]
      (fun t : ℝ => fderiv ℝ E (p.val+t • u.val) w.val) := by
    filter_upwards [hn] with t ht
    exact (actualDualEnergyDerivative F x hx (p+t • u) ht w.val).symm
  exact h1.unique (h2'.congr_of_eventuallyEq he.symm)

/-- Derivative of the actual global inverse is the inverse of the
actual intrinsic primal Hessian. The identity is differentiated on
a genuine neighborhood of the original nonzero momentum. -/
theorem actualInverseDerivativeEquiv {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x : Vec ι) (hx : OnSphere x)
    (p : tangentSubmodule x) (hp : p.val≠0) :
    fderiv ℝ (actualIntrinsicInverse F x hx) p =
      (intrinsicHessianEquiv F x hx (actualIntrinsicInverse F x hx p)
        (actualIntrinsicInverseSpec F x hx p hp).1).toContinuousLinearEquiv.symm.toContinuousLinearMap := by
  let g := actualIntrinsicInverse F x hx
  let f := intrinsicGradient F x hx
  let E := (intrinsicHessianEquiv F x hx (g p)
    (actualIntrinsicInverseSpec F x hx p hp).1).toContinuousLinearEquiv
  let A := fderiv ℝ g p
  have hg : HasFDerivAt g A p :=
    (actualIntrinsicInverseSmooth F x hx p hp).differentiableAt (by simp) |>.hasFDerivAt
  have hf : HasFDerivAt f E.toContinuousLinearMap (g p) :=
    actualIntrinsicGradientDerivativeEquiv F x hx (g p)
      (actualIntrinsicInverseSpec F x hx p hp).1
  have hp' : p≠0 := fun h => hp (congrArg Subtype.val h)
  have hinv : ∀ᶠ q in nhds p, f (g q)=q := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hp'] with q hq
    exact (actualIntrinsicInverseSpec F x hx q (fun h => hq (Subtype.ext h))).2.2
  have he := localDerivativeInverse g f p A E.toContinuousLinearMap hg hf hinv
  change A=E.symm.toContinuousLinearMap
  apply ContinuousLinearMap.ext; intro u
  apply E.injective
  have h := congrArg (fun B : tangentSubmodule x →L[ℝ] tangentSubmodule x => B u) he
  simpa using h

end
end HomogeneousRanders
