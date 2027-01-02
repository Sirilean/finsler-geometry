import HomogeneousRanders.MixedRadialLine

/-!
# Equal-radius points joined by actual normalised affine paths

The path does not pass through zero unless its two equal-radius
endpoints are antipodal. For antipodal endpoints use one of two
explicit orthogonal coordinate basis directions. The normalized
path has constant round length and its tangent is normal to the
radial direction, as required to integrate the actual radial
gradient.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology

theorem nonAntipodalSegmentNonzero {ι : Type*} [Fintype ι]
    (a b : Vec ι) (h : dot a a=dot b b) (ha : a≠0)
    (hanti : b≠-a) (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) :
    a+t • (b-a)≠0 := by
  intro hz
  have he : (1-t) • a+t • b=0 := by
    rw [sub_smul,one_smul]
    rw [smul_sub] at hz
    convert hz using 1; abel
  have ht0 : t≠0 := by
    intro h0
    rw [h0,sub_zero,one_smul,zero_smul,add_zero] at he
    exact ha he
  have hh : (1-t) • a= -(t • b) := eq_neg_of_add_eq_zero_left he
  have hsq := congrArg (fun z => dot z z) hh
  have hneg : dot (-(t • b)) (-(t • b))=dot (t • b) (t • b) := by simp [dot]
  dsimp only at hsq
  rw [hneg,dotSmulLeft,dotSmulRight,dotSmulLeft,dotSmulRight,←h] at hsq
  have haa := roundDotSelfPositive a ha
  have h1 : (1-t)^2=t^2 := by
    apply mul_right_cancel₀ (ne_of_gt haa)
    convert hsq using 1 <;> ring
  have htHalf : t=1/2 := by linarith only [(sq_eq_sq₀ (sub_nonneg.mpr ht.2) ht.1).mp h1]
  rw [htHalf] at hh
  have haeq : (1/2:ℝ) • a=(1/2:ℝ) • (-b) := by
    norm_num at hh; simpa using hh
  have hab : a=-b := (smul_right_injective _ (by norm_num : (1/2:ℝ)≠0)) haeq
  exact hanti (by rw [hab,neg_neg])

def normalizedArc {ι : Type*} [Fintype ι] (a b : Vec ι) (r t : ℝ) : Vec ι :=
  (r/roundLength (a+t • (b-a))) • (a+t • (b-a))

theorem normalizedArcNorm {ι : Type*} [Fintype ι]
    (a b : Vec ι) (r t : ℝ) (hne : a+t • (b-a)≠0) :
    dot (normalizedArc a b r t) (normalizedArc a b r t)=r^2 := by
  let u := a+t • (b-a)
  have hR : 0<roundLength u := roundLengthPositive u hne
  have hs : (roundLength u)^2=dot u u := Real.sq_sqrt (roundDotSelfNonneg u)
  change dot ((r/roundLength u) • u) ((r/roundLength u) • u)=r^2
  rw [dotSmulLeft,dotSmulRight,←hs]
  field_simp [ne_of_gt hR]

theorem normalizedArcDifferentiable {ι : Type*} [Fintype ι]
    (a b : Vec ι) (r t : ℝ) (hne : a+t • (b-a)≠0) :
    DifferentiableAt ℝ (normalizedArc a b r) t := by
  let u := fun s : ℝ => a+s • (b-a)
  have hu := (affineHasDerivAt a (b-a) t).differentiableAt
  have hdot : DifferentiableAt ℝ (fun s => dot (u s) (u s)) t := by
    unfold dot
    fun_prop
  have hR : DifferentiableAt ℝ (fun s => roundLength (u s)) t :=
    hdot.sqrt (ne_of_gt (roundDotSelfPositive (u t) hne))
  have hA := (show DifferentiableAt ℝ (fun _ : ℝ => r) t from differentiableAt_const _).div hR (ne_of_gt (roundLengthPositive (u t) hne))
  exact hA.smul hu

theorem curveSelfDotDerivative {ι : Type*} [Fintype ι]
    (γ : ℝ → Vec ι) (t : ℝ) (h : DifferentiableAt ℝ γ t) :
    HasDerivAt (fun s => dot (γ s) (γ s)) (2*dot (γ t) (deriv γ t)) t := by
  unfold dot
  have h1 : ∀ i : ι, HasDerivAt (fun s => γ s i) (deriv γ t i) t := by
    intro i
    exact (ContinuousLinearMap.proj i).hasFDerivAt.comp_hasDerivAt t h.hasDerivAt
  have h2 : ∀ i : ι, HasDerivAt (fun s => γ s i*γ s i) (2*(γ t i*deriv γ t i)) t := by
    intro i
    convert (h1 i).mul (h1 i) using 1; ring
  have hd := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => h2 i)
  rw [Finset.mul_sum]
  exact hd

theorem normalizedArcOrthogonal {ι : Type*} [Fintype ι]
    (a b : Vec ι) (r t : ℝ) (hne : a+t • (b-a)≠0) :
    dot (normalizedArc a b r t) (deriv (normalizedArc a b r) t)=0 := by
  have hd := normalizedArcDifferentiable a b r t hne
  have hc : Continuous (fun s : ℝ => a+s • (b-a)) := by fun_prop
  have hnear : ∀ᶠ s in nhds t, a+s • (b-a)≠0 :=
    hc.continuousAt.eventually (isOpen_compl_singleton.mem_nhds hne)
  have he : (fun _ : ℝ => r^2) =ᶠ[nhds t]
      (fun s => dot (normalizedArc a b r s) (normalizedArc a b r s)) := by
    filter_upwards [hnear] with s hs
    exact (normalizedArcNorm a b r s hs).symm
  have hz := (hasDerivAt_const t (r^2)).congr_of_eventuallyEq he.symm
  have h := (curveSelfDotDerivative (normalizedArc a b r) t hd).unique hz
  linarith

theorem normalizedArcEndpoints {ι : Type*} [Fintype ι]
    (a b : Vec ι) (r : ℝ) (hr : 0<r) (ha : roundLength a=r) (hb : roundLength b=r) :
    normalizedArc a b r 0=a ∧ normalizedArc a b r 1=b := by
  constructor
  · unfold normalizedArc
    rw [zero_smul,add_zero,ha,div_self (ne_of_gt hr),one_smul]
  · unfold normalizedArc
    rw [one_smul,show a+(b-a)=b by abel,hb,div_self (ne_of_gt hr),one_smul]

end
end HomogeneousRanders
