import HomogeneousRanders.ActualNavigationConverseGoal
import HomogeneousRanders.ActualArbitraryIsometryChart

/-! The original ambient round norm is a genuine SphereMetric.
Its true Hessian and support are the round dot and round length.
Consequently the already-proved navigation geodesic formula
at zero wind supplies actual round great circles. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff BigOperators
open Set Filter Topology
variable {m : ℕ}

def actualRoundNorm (x y : Vec (Fin m)) : ℝ := roundLength (x,y).2

theorem actualRoundEnergyEq (x : Vec (Fin m)) :
    energy actualRoundNorm x=(fun y=>dot y y/2) := by
  funext y
  simp [energy,actualRoundNorm,actualRoundLengthSquare]

theorem actualRoundEnergySmooth (x : Vec (Fin m)) :
    ContDiff ℝ ∞ (energy actualRoundNorm x) := by
  rw [actualRoundEnergyEq]
  unfold dot
  fun_prop

theorem actualRoundEnergyDerivative (x y u : Vec (Fin m)) :
    fderiv ℝ (energy actualRoundNorm x) y u=dot y u := by
  have hd0 : HasFDerivAt (energy actualRoundNorm x) (fderiv ℝ (energy actualRoundNorm x) y) (y+(0:ℝ) • u) := by
    simp only [zero_smul,add_zero]; exact ((actualRoundEnergySmooth x).differentiable (by simp) y).hasFDerivAt
  have h := hd0.comp_hasDerivAt 0 (affineHasDerivAt y u 0)
  have hd := (affineDotDerivative y y u u).div_const 2
  rw [actualRoundEnergyEq] at h
  have hh := h.unique hd
  rw [dotComm u y] at hh
  rw [actualRoundEnergyEq];linarith

theorem actualRoundEnergyHessian (x y u v : Vec (Fin m)) :
    fibreHessian actualRoundNorm x y u v=dot u v := by
  have hs : ContDiff ℝ ∞ (fderiv ℝ (energy actualRoundNorm x)) := (actualRoundEnergySmooth x).fderiv_right (by simp)
  have hd0 := (hs.differentiable (by norm_num) (y+(0:ℝ) • u)).hasFDerivAt
  have h := hd0.comp_hasDerivAt 0 (affineHasDerivAt y u 0)
  have hD : HasDerivAt (fun t : ℝ=>fderiv ℝ (energy actualRoundNorm x) (y+t • u) v)
      (fibreHessian actualRoundNorm x y u v) 0 := by
    simpa [fibreHessian] using h.clm_apply (hasDerivAt_const (0:ℝ) v)
  have he : (fun t : ℝ=>fderiv ℝ (energy actualRoundNorm x) (y+t • u) v)=
      (fun t=>dot y v+t*dot u v) := by
    funext t
    rw [actualRoundEnergyDerivative,dotAddLeft,dotSmulLeft]
  rw [he] at hD
  exact hD.unique (by simpa using ((hasDerivAt_id (0:ℝ)).mul_const (dot u v)).const_add (dot y v))

def actualRoundSphereMetric (m : ℕ) : SphereMetric (Fin m) where
  F := actualRoundNorm
  smoothSlit := by
    intro z hz
    have hy : z.2≠0 := by
      intro h
      apply hz.2
      rw [h]
      funext i
      simp [tangentProjection,dot]
    have hdot : ContDiff ℝ ∞ (fun z : Vec (Fin m)×Vec (Fin m)=>dot z.2 z.2) := by
      unfold dot
      fun_prop
    exact ((hdot.contDiffAt.sqrt (ne_of_gt (roundDotSelfPositive z.2 hy))).contDiffWithinAt)
  zero := fun _ _=>by simp [actualRoundNorm,roundLength,dot]
  positive := fun _ y _ _ hy=>roundLengthPositive y hy
  posHomogeneous := fun _ y a _ _ ha=>actualRoundLengthPositiveScale y a ha.le
  strongConvex := by
    intro x y u _ _ _ _ hu
    rw [actualRoundEnergyHessian]
    exact roundDotSelfPositive u hu

theorem actualRoundSupport (x p : Vec (Fin m)) (hx : OnSphere x) (hp : Tangent x p) :
    support (actualRoundSphereMetric m).F x p=roundLength p := by
  apply exactSupFromMax
  · by_cases hp0 : p=0
    · subst p
      exact ⟨0,by simp [Tangent,dot],by rw [(actualRoundSphereMetric m).zero x hx];norm_num,
        by simp [roundLength,dot]⟩
    · let r := roundLength p
      have hr : 0<r := roundLengthPositive p hp0
      refine ⟨r⁻¹ • p,tangentScaled x p _ hp,?_,?_⟩
      · change roundLength (r⁻¹ • p)≤1
        rw [actualRoundLengthPositiveScale p _ (inv_nonneg.mpr hr.le)]
        change r⁻¹*r≤1
        rw [inv_mul_cancel₀ hr.ne']
      · rw [dotSmulRight,←actualRoundLengthSquare]
        change r=r⁻¹*r^2
        field_simp [hr.ne']
  · rintro z ⟨y,hy,hy1,rfl⟩
    have hc := actualRoundCauchySchwarz p y
    exact hc.trans (by simpa using mul_le_mul_of_nonneg_left hy1 (Real.sqrt_nonneg (dot p p)))

theorem actualRoundNavigationSupport (m : ℕ) :
    NavigationSupport (actualRoundSphereMetric m).F (0:Matrix (Fin m) (Fin m) ℝ) := by
  intro x p hx hp
  rw [actualRoundSupport x p hx hp]
  simp [ambientAct,dot]

theorem actualRoundGeodesicFormula {n : ℕ} (hAtlas : HasAtlas (ι:=Fin m) n)
    (γ : ℝ→Vec (Fin m)) (hγ : UnitGeodesic n (actualRoundSphereMetric m) γ) :
    ∀ t,γ t=Real.cos t • γ 0+Real.sin t • deriv γ 0 := by
  have h := actualNavigationGeodesicFormula (actualRoundSphereMetric m)
    (0:Matrix (Fin m) (Fin m) ℝ) 0 (by simp [Skew]) (by simp [ConstantLength])
    (actualRoundNavigationSupport m) hAtlas γ hγ
  intro t
  have hz : ambientAct (0:Matrix (Fin m) (Fin m) ℝ) (γ 0)=0 := by ext; simp [ambientAct]
  simpa [actualNavigationRotation,hz] using h t

end
end HomogeneousRanders
