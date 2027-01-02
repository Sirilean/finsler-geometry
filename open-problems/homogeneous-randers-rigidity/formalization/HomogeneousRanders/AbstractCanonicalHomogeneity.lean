import HomogeneousRanders.AbstractAtlasGeodesicUniqueness
import HomogeneousRanders.CanonicalSprayHomogeneity

/-! All local derivatives of the actual general Finsler energy
have the genuine homogeneous degrees, and the canonical spray
is two-homogeneous. This is derived from the atlas norm itself. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Topology Filter
open scoped ContDiff BigOperators
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)

theorem abstractAtlasEnergyScale (i : I) (q w : Vec (Fin n))
    (hq : q∈(A.chart i).target) (a : ℝ) (ha : 0<a) :
    abstractAtlasEnergy A i q (a • w)=a^2*abstractAtlasEnergy A i q w := by
  unfold abstractAtlasEnergy abstractCoordinateEnergy
  rw [A.normHomogeneous i q w a hq ha]
  ring

theorem abstractAtlasDYScale (i : I) (q w : Vec (Fin n))
    (hq : q∈(A.chart i).target) (hw : w≠0) (a : ℝ) (ha : 0<a) (k : Fin n) :
    dY (abstractAtlasEnergy A i) q (a • w) k=a*dY (abstractAtlasEnergy A i) q w k := by
  let L := abstractAtlasEnergy A i
  let V := fun t : ℝ=>w+t • localBasis k
  have hline := affineHasDerivAt w (localBasis k) 0
  have hmap : ContDiffAt ℝ ∞ (fun z : Vec (Fin n)=>(q,z)) w := by fun_prop
  have hmap' : ContDiffAt ℝ ∞ (fun z : Vec (Fin n)=>(q,z)) (a • w) := by fun_prop
  have h1 := ((abstractAtlasEnergySmooth A i q (a • w) hq (smul_ne_zero ha.ne' hw)).comp (a • w) hmap').differentiableAt (by simp)
  have h2 := ((abstractAtlasEnergySmooth A i q w hq hw).comp w hmap).differentiableAt (by simp)
  have hline' : HasDerivAt (fun t=>a • V t) (a • localBasis k) 0 := hline.const_smul a
  have hF : HasFDerivAt (L q) (fderiv ℝ (L q) (a • w)) (a • V 0) := by simpa [V] using h1.hasFDerivAt
  have hG : HasFDerivAt (L q) (fderiv ℝ (L q) w) (V 0) := by simpa [V] using h2.hasFDerivAt
  have hD1 := hF.comp_hasDerivAt 0 hline'
  have hD2 := (hG.comp_hasDerivAt 0 hline).const_mul (a^2)
  have he : (fun t=>a^2*L q (V t))=(fun t=>L q (a • V t)) :=
    funext (fun t=>(abstractAtlasEnergyScale A i q (V t) hq a ha).symm)
  simp only [Function.comp_def] at hD2
  rw [he] at hD2
  have hh := hD1.unique hD2
  change fderiv ℝ (L q) (a • w) (a • localBasis k)=
    a^2*fderiv ℝ (L q) w (localBasis k) at hh
  rw [map_smul,smul_eq_mul] at hh
  change fderiv ℝ (L q) (a • w) (localBasis k)=a*fderiv ℝ (L q) w (localBasis k)
  exact (mul_left_cancel₀ ha.ne') (by convert hh using 1; ring)

theorem abstractAtlasGScale (i : I) (q w : Vec (Fin n))
    (hq : q∈(A.chart i).target) (hw : w≠0) (a : ℝ) (ha : 0<a) :
    gMatrix (abstractAtlasEnergy A i) q (a • w)=gMatrix (abstractAtlasEnergy A i) q w := by
  ext k l
  let L := abstractAtlasEnergy A i
  let V := fun t : ℝ=>w+t • localBasis l
  have hline := affineHasDerivAt w (localBasis l) 0
  have hmap : ContDiffAt ℝ ∞ (fun z : Vec (Fin n)=>(q,z)) w := by fun_prop
  have hmap' : ContDiffAt ℝ ∞ (fun z : Vec (Fin n)=>(q,z)) (a • w) := by fun_prop
  have h1 := ((localSmoothPartialY L q (a • w) (abstractAtlasEnergySmooth A i q (a • w) hq (smul_ne_zero ha.ne' hw)) k).comp (a • w) hmap').differentiableAt (by simp)
  have h2 := ((localSmoothPartialY L q w (abstractAtlasEnergySmooth A i q w hq hw) k).comp w hmap).differentiableAt (by simp)
  have hline' : HasDerivAt (fun t=>a • V t) (a • localBasis l) 0 := hline.const_smul a
  have hF : HasFDerivAt (fun z=>dY L q z k)
      (fderiv ℝ (fun z=>dY L q z k) (a • w)) (a • V 0) := by simpa [V] using h1.hasFDerivAt
  have hG : HasFDerivAt (fun z=>dY L q z k)
      (fderiv ℝ (fun z=>dY L q z k) w) (V 0) := by simpa [V] using h2.hasFDerivAt
  have hD1 := hF.comp_hasDerivAt 0 hline'
  have hD2 := (hG.comp_hasDerivAt 0 hline).const_mul a
  have he : (fun t=>a*dY L q (V t) k)=ᶠ[nhds 0](fun t=>dY L q (a • V t) k) := by
    have h0 : V 0≠0 := by simpa [V] using hw
    filter_upwards [hline.continuousAt.eventually_ne h0] with t ht
    exact (abstractAtlasDYScale A i q (V t) hq ht a ha k).symm
  have hh := hD1.unique (hD2.congr_of_eventuallyEq he.symm)
  change fderiv ℝ (fun z=>dY L q z k) (a • w) (a • localBasis l)=
    a*fderiv ℝ (fun z=>dY L q z k) w (localBasis l) at hh
  rw [map_smul,smul_eq_mul] at hh
  exact mul_left_cancel₀ ha.ne' hh

theorem abstractAtlasDXScale (c : I) (q v : Vec (Fin n))
    (hq : q∈(A.chart c).target) (hv : v≠0) (a : ℝ) (ha : 0<a) (i : Fin n) :
    dX (abstractAtlasEnergy A c) q (a • v) i=a^2*dX (abstractAtlasEnergy A c) q v i := by
  let L := abstractAtlasEnergy A c
  have hmap1 : ContDiffAt ℝ ∞ (fun x : Vec (Fin n) => (x,a • v)) q := by fun_prop
  have hmap2 : ContDiffAt ℝ ∞ (fun x : Vec (Fin n) => (x,v)) q := by fun_prop
  have h1 := ((abstractAtlasEnergySmooth A c q (a • v) hq (smul_ne_zero (ne_of_gt ha) hv)).comp q hmap1).differentiableAt (by simp)
  have h2 := ((abstractAtlasEnergySmooth A c q v hq hv).comp q hmap2).differentiableAt (by simp)
  have he : (fun x => a^2*L x v) =ᶠ[nhds q] (fun x => L x (a • v)) := by
    filter_upwards [(A.chart c).open_target.mem_nhds hq] with x hx
    exact (abstractAtlasEnergyScale A c x v hx a ha).symm
  have hh := (h2.hasFDerivAt.const_mul (a^2)).congr_of_eventuallyEq he.symm
  have hder := congrArg (fun A : Vec (Fin n) →L[ℝ] ℝ => A (localBasis i)) (h1.hasFDerivAt.unique hh)
  exact hder

theorem abstractAtlasMixedScale (c : I) (q v : Vec (Fin n))
    (hq : q∈(A.chart c).target) (hv : v≠0) (a : ℝ) (ha : 0<a) (i j : Fin n) :
    mixedXY (abstractAtlasEnergy A c) q (a • v) i j=a*mixedXY (abstractAtlasEnergy A c) q v i j := by
  let L := abstractAtlasEnergy A c
  let f := fun z w => dY L z w i
  have hmap1 : ContDiffAt ℝ ∞ (fun x : Vec (Fin n) => (x,a • v)) q := by fun_prop
  have hmap2 : ContDiffAt ℝ ∞ (fun x : Vec (Fin n) => (x,v)) q := by fun_prop
  have hL1 := abstractAtlasEnergySmooth A c q (a • v) hq (smul_ne_zero (ne_of_gt ha) hv)
  have hL2 := abstractAtlasEnergySmooth A c q v hq hv
  have h1 := ((localSmoothPartialY L q (a • v) hL1 i).comp q hmap1).differentiableAt (by simp)
  have h2 := ((localSmoothPartialY L q v hL2 i).comp q hmap2).differentiableAt (by simp)
  have he : (fun x => a*f x v) =ᶠ[nhds q] (fun x => f x (a • v)) := by
    filter_upwards [(A.chart c).open_target.mem_nhds hq] with x hx
    exact (abstractAtlasDYScale A c x v hx hv a ha i).symm
  have hh := (h2.hasFDerivAt.const_mul a).congr_of_eventuallyEq he.symm
  exact congrArg (fun A : Vec (Fin n) →L[ℝ] ℝ => A (localBasis j)) (h1.hasFDerivAt.unique hh)


theorem abstractAtlasSprayScale (c : I) (q v : Vec (Fin n))
    (hq : q∈(A.chart c).target) (hv : v≠0) (a : ℝ) (ha : 0<a) :
    spray (abstractAtlasEnergy A c) q (a • v)=a^2 • spray (abstractAtlasEnergy A c) q v := by
  have hforce : elForce (abstractAtlasEnergy A c) q (a • v)=a^2 • elForce (abstractAtlasEnergy A c) q v := by
    funext i
    unfold elForce
    simp only [Pi.smul_apply,smul_eq_mul,abstractAtlasDXScale A c q v hq hv a ha]
    rw [mul_sub,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [abstractAtlasMixedScale A c q v hq hv a ha]
    ring
  unfold spray
  funext i
  rw [abstractAtlasGScale A c q v hq hv a ha]
  change (1/2:ℝ)*∑ j, ((gMatrix (abstractAtlasEnergy A c) q v)⁻¹) i j*
      elForce (abstractAtlasEnergy A c) q (a • v) j=_
  rw [hforce]
  simp only [Pi.smul_apply,smul_eq_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem abstractAtlasSprayEuler (c : I) (q v : Vec (Fin n))
    (hq : q∈(A.chart c).target) (hv : v≠0) :
    matrixAct (sprayVerticalMatrix (abstractAtlasEnergy A c) q v) v=
      (2:ℝ) • spray (abstractAtlasEnergy A c) q v := by
  let L := abstractAtlasEnergy A c
  have hs := abstractAtlasSpraySmooth A c q v hq hv
  have hmap : ContDiffAt ℝ ∞ (fun w : Vec (Fin n) => (q,w)) v := by fun_prop
  have h : DifferentiableAt ℝ (spray L q) v := (hs.comp v hmap).differentiableAt (by simp)
  have hline : HasDerivAt (fun t : ℝ => t • v) v 1 := by
    simpa using (hasDerivAt_id (1:ℝ)).smul_const v
  have h1 : HasDerivAt (fun t : ℝ => spray L q (t • v))
      (fderiv ℝ (spray L q) v v) 1 := by
    exact h.hasFDerivAt.comp_hasDerivAt_of_eq (1:ℝ) hline (by simp)
  have h2 : HasDerivAt (fun t : ℝ => t^2 • spray L q v) ((2:ℝ) • spray L q v) 1 := by
    simpa using ((hasDerivAt_id (1:ℝ)).pow 2).smul_const (spray L q v)
  have he : (fun t : ℝ => t^2 • spray L q v)=ᶠ[nhds 1]
      (fun t => spray L q (t • v)) := by
    filter_upwards [lt_mem_nhds (show (0:ℝ)<1 by norm_num)] with t ht
    exact (abstractAtlasSprayScale A c q v hq hv t ht).symm
  have heuler := h1.unique (h2.congr_of_eventuallyEq he.symm)
  funext i
  have hcoord := (ContinuousLinearMap.proj i : Vec (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp v h.hasFDerivAt
  have hentry : ∀ j, dY (sprayComp L i) q v j=(fderiv ℝ (spray L q) v (localBasis j)) i := by
    intro j
    exact congrArg (fun A : Vec (Fin n) →L[ℝ] ℝ => A (localBasis j)) hcoord.fderiv
  change (∑ j, dY (sprayComp L i) q v j*v j)=_
  -- Use the actual scalar coordinate derivative rather than an
  -- expansion of an arbitrary matrix action.
  have hsum := derivativeCoordinateExpansion (fderiv ℝ (sprayComp L i q) v) v
  have hcoordV := congrArg (fun A : Vec (Fin n) →L[ℝ] ℝ => A v) hcoord.fderiv
  change fderiv ℝ (sprayComp L i q) v v=(fderiv ℝ (spray L q) v v) i at hcoordV
  rw [hsum] at hcoordV
  rw [heuler] at hcoordV
  simpa [dY,sprayComp,mul_comm] using hcoordV

end
end HomogeneousRanders
