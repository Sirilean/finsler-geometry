import HomogeneousRanders.ActualStateRicci
import HomogeneousRanders.ActualNavigationCurvatureConverse
import HomogeneousRanders.ActualRoundSphereAtlas

/-! The original raw coordinate-trace goal is also valid at all
nonzero velocities by positive scaling, and at the zero section
with the literal totalized fderiv definition. The latter is not a
claim that flag curvature is defined at zero. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set
open scoped BigOperators

theorem actualChartEnergyAtZero {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q : Vec (Fin n))
    (hq : q∈C.U) : chartEnergy F C q 0=0 := by
  simp [chartEnergy,energy,F.zero _ (C.sphereImage q hq)]

theorem actualCanonicalSprayAtZero {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q : Vec (Fin n))
    (hq : q∈C.U) : spray (chartEnergy F C) q 0=0 := by
  have he : (fun p=>chartEnergy F C p 0)=ᶠ[nhds q](fun _=>0) := by
    filter_upwards [C.openU.mem_nhds hq] with p hp
    exact actualChartEnergyAtZero F C p hp
  have hX : ∀ i,dX (chartEnergy F C) q 0 i=0 := by
    intro i
    unfold dX
    rw [he.fderiv_eq]
    simp
  have hforce : elForce (chartEnergy F C) q 0=0 := by
    funext i
    simp [elForce,hX]
  unfold spray
  funext i
  rw [hforce]
  simp

theorem actualCanonicalSprayDerivativeAtZero {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q : Vec (Fin n))
    (hq : q∈C.U) (i j : Fin n) :
    dY (sprayComp (chartEnergy F C) i) q 0 j=0 := by
  let G := fun v=>spray (chartEnergy F C) q v i
  let w := localBasis j
  have hwn : w≠0 := by
    intro h
    have hh := congrFun h j
    simp [w,localBasis] at hh
  have hG0 : G 0=0 := congrFun (actualCanonicalSprayAtZero F C q hq) i
  have he : ∀ t∈Ici (0:ℝ),G (t • w)=t^2*G w := by
    intro t ht
    rcases eq_or_lt_of_le (show 0 ≤ t from ht) with h|h
    · subst t
      simp [hG0]
    · exact congrFun (actualCanonicalSprayScale F C q w hq hwn t h) i
  have hP : HasDerivAt (fun t : ℝ=>t^2*G w) 0 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).pow 2).mul_const (G w))
  have hR : HasDerivWithinAt (fun t : ℝ=>G (t • w)) 0 (Ici 0) 0 :=
    hP.hasDerivWithinAt.congr_of_mem he (mem_Ici.mpr le_rfl)
  by_cases hd : DifferentiableAt ℝ G 0
  · have hLine : HasDerivAt (fun t : ℝ=>t • w) w 0 := by
      simpa using (affineHasDerivAt (0:Vec (Fin n)) w 0)
    have hD : HasDerivAt (fun t : ℝ=>G (t • w)) (fderiv ℝ G 0 w) 0 := by
      have hDg : HasFDerivAt G (fderiv ℝ G 0) ((0:ℝ) • w) := by simpa using hd.hasFDerivAt
      exact hDg.comp_hasDerivAt 0 hLine
    have hUnique : UniqueDiffWithinAt ℝ (Ici (0:ℝ)) 0 := uniqueDiffWithinAt_Ici (0:ℝ)
    exact (hD.hasDerivWithinAt.derivWithin hUnique).symm.trans (hR.derivWithin hUnique)
  · change fderiv ℝ G 0 w=0
    rw [fderiv_zero_of_not_differentiableAt hd]
    rfl

theorem actualCurvatureMatrixAtZero {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q : Vec (Fin n))
    (hq : q∈C.U) : curvatureMatrix (chartEnergy F C) q 0=0 := by
  ext i j
  have he : (fun p=>sprayComp (chartEnergy F C) i p 0)=ᶠ[nhds q](fun _=>0) := by
    filter_upwards [C.openU.mem_nhds hq] with p hp
    exact congrFun (actualCanonicalSprayAtZero F C p hp) i
  have hX : dX (sprayComp (chartEnergy F C) i) q 0 j=0 := by
    unfold dX;rw [he.fderiv_eq];simp
  simp [curvatureMatrix,hX,actualCanonicalSprayAtZero F C q hq,
    actualCanonicalSprayDerivativeAtZero F C q hq]

theorem actualRicciWellDefinedGoal : RicciWellDefinedGoal := by
  intro n hn F C D q v r w hq hr hx hvw
  by_cases hv : v=0
  · have hw : w=0 := by
      apply chartTangentInjective D r hr
      rw [←hvw,hv,map_zero,map_zero]
    simp [hv,hw,RicciTrace,actualCurvatureMatrixAtZero F C q hq,
      actualCurvatureMatrixAtZero F D r hr]
  · let x := C.X q
    let y := fderiv ℝ C.X q v
    let a := F.F x y
    have hy : Tangent x y := C.tangentImage q hq v
    have hxp : OnSphere x := C.sphereImage q hq
    have ha : 0<a := F.positive x y hxp hy (chartTangentNonzero C q v hq hv)
    have hw : w≠0 := by
      intro h
      apply chartTangentNonzero C q v hq hv
      rw [hvw,h,map_zero]
    let e := a⁻¹ • v
    let f := a⁻¹ • w
    let z := a⁻¹ • y
    have he : fderiv ℝ C.X q e=z := by simp [e,z,y]
    have hf : fderiv ℝ D.X r f=z := by simp [f,z,y,hvw]
    have hz : Tangent x z := by rw [←he];exact C.tangentImage q hq e
    have hU : F.F x z=1 := by
      unfold z
      rw [F.posHomogeneous x y _ hxp hy (inv_pos.mpr ha),inv_mul_cancel₀ ha.ne']
    have h := actualUnitRicciAtCharts F (actualRoundSphereAtlas n) x z hxp hz hU
      C D q e r f hq hr rfl hx.symm he hf
    have he0 : e≠0 := smul_ne_zero (inv_ne_zero ha.ne') hv
    have hf0 : f≠0 := smul_ne_zero (inv_ne_zero ha.ne') hw
    have hve : a • e=v := by dsimp [e];rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
    have hwf : a • f=w := by dsimp [f];rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
    have hL := actualNavigationCurvatureVelocityScale F C q e hq he0 a ha
    have hR := actualNavigationCurvatureVelocityScale F D r f hr hf0 a ha
    rw [hve] at hL
    rw [hwf] at hR
    unfold RicciTrace at h ⊢
    rw [hL,hR]
    simp only [Matrix.smul_apply,smul_eq_mul,←Finset.mul_sum,h]

end
end HomogeneousRanders
