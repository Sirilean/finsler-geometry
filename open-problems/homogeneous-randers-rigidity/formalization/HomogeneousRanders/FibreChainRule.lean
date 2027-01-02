import HomogeneousRanders.StrictConvex
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Actual fibre regularity and affine-line chain rule

The only input is the smooth ambient extension in the Finsler metric.
The local map never evaluates the Hessian at the zero section.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff

theorem slitAmbientOpen {ι : Type*} [Fintype ι] :
    IsOpen (slitAmbient : Set (Vec ι × Vec ι)) := by
  let U : Set (Vec ι × Vec ι) := {z | 0<dot z.1 z.1}
  have hdot : Continuous (fun z : Vec ι × Vec ι => dot z.1 z.1) :=
    selfDotContinuous.comp continuous_fst
  have hU : IsOpen U := isOpen_lt continuous_const hdot
  have hp : ContinuousOn (fun z : Vec ι × Vec ι => tangentProjection z.1 z.2) U := by
    apply continuousOn_pi.2
    intro i
    have hxy : Continuous (fun z : Vec ι × Vec ι => dot z.1 z.2) := by
      unfold dot
      fun_prop
    have hx : Continuous (fun z : Vec ι × Vec ι => z.1 i) := by fun_prop
    have hy : Continuous (fun z : Vec ι × Vec ι => z.2 i) := by fun_prop
    have hdiv := hxy.continuousOn.div hdot.continuousOn
      (fun z hz => ne_of_gt hz)
    simpa only [tangentProjection] using hy.continuousOn.sub (hdiv.mul hx.continuousOn)
  have h := hp.isOpen_inter_preimage hU (isOpen_ne (x := 0))
  exact h

theorem tangentSlitMember {ι : Type*} [Fintype ι] (x y : Vec ι)
    (hx : OnSphere x) (hy : Tangent x y) (hne : y≠0) :
    (x,y)∈(slitAmbient : Set (Vec ι × Vec ι)) := by
  change 0<dot x x ∧ tangentProjection x y≠0
  have hxx : dot x x=1 := hx
  have hxy : dot x y=0 := hy
  constructor
  · rw [hxx]; norm_num
  · rw [projectionTangentIdentity x y hx hy]; exact hne

theorem fibreEnergyContDiffAt {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x y : Vec ι)
    (hx : OnSphere x) (hy : Tangent x y) (hne : y≠0) :
    ContDiffAt ℝ ∞ (energy F.F x) y := by
  have h := F.smoothSlit.contDiffAt
    (slitAmbientOpen.mem_nhds (tangentSlitMember x y hx hy hne))
  have hmap : ContDiffAt ℝ ∞ (fun z : Vec ι => (x,z)) y := by fun_prop
  have hf := h.comp y hmap
  unfold energy
  exact (hf.pow 2).div_const 2

theorem affineHasDerivAt {ι : Type*} [Fintype ι]
    (y d : Vec ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ => y+s • d) d t := by
  simpa only [one_smul,zero_add] using (hasDerivAt_const t y).add ((hasDerivAt_id t).smul_const d)

/-- Differentiate the ambient energy and its first Frechet derivative,
then evaluate the latter on the fixed direction d. -/
theorem actualLineEnergyDerivatives : LineEnergyDerivativesGoal := by
  intro n hn F x y d hx hy hd t hne
  have htan : Tangent x (y+t • d) := by
    change dot x (y+t • d)=0
    rw [dotAddRight,dotSmulRight,show dot x y=0 from hy,show dot x d=0 from hd]
    ring
  have h := fibreEnergyContDiffAt F x (y+t • d) hx htan hne
  have h1 := h.differentiableAt (by simp)
  have h2 := (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hline := affineHasDerivAt y d t
  constructor
  · exact h1.hasFDerivAt.comp_hasDerivAt t hline
  · have hclm := h2.hasFDerivAt.comp_hasDerivAt t hline
    simpa only [fibreHessian,ContinuousLinearMap.zero_apply,add_zero,map_zero,zero_add] using hclm.clm_apply (hasDerivAt_const t d)

theorem actualStrictConvexEnergy : StrictConvexEnergyGoal :=
  strictConvexEnergyFromLineDerivatives actualLineEnergyDerivatives

end
end HomogeneousRanders
