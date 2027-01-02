import HomogeneousRanders.ActualGeodesicCoordinateReindex

/-! Homogeneity survives exact finite coordinate relabeling.
This is needed when the standard complex or quaternionic action
is presented in its natural product index set. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

def actualReindexSphereDiffeomorphism {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι≃κ) (D : SphereDiffeomorphism ι) : SphereDiffeomorphism κ := by
  let E := actualVecReindex e
  have hdot : ∀ x y,dot (E.symm x) (E.symm y)=dot x y := by
    intro x y
    have h := actualVecReindexDot e (E.symm x) (E.symm y)
    rw [E.apply_symm_apply,E.apply_symm_apply] at h
    exact h.symm
  have hs : ∀ x,OnSphere x→OnSphere (E.symm x) := by
    intro x hx
    unfold OnSphere at *
    rwa [hdot]
  have hs' : ∀ x,OnSphere x→OnSphere (E x) := by
    intro x hx
    unfold OnSphere at *
    rwa [actualVecReindexDot]
  refine {
    f:=fun x=>E (D.f (E.symm x))
    inv:=fun x=>E (D.inv (E.symm x))
    smoothF:=E.contDiff.comp (D.smoothF.comp E.symm.contDiff)
    smoothInv:=E.contDiff.comp (D.smoothInv.comp E.symm.contDiff)
    intoSphere:=fun x hx=>hs' _ (D.intoSphere _ (hs x hx))
    invIntoSphere:=fun x hx=>hs' _ (D.invIntoSphere _ (hs x hx))
    leftInverse:=?_ 
    rightInverse:=?_ }
  · intro x hx
    rw [E.symm_apply_apply,D.leftInverse _ (hs x hx),E.apply_symm_apply]
  · intro x hx
    rw [E.symm_apply_apply,D.rightInverse _ (hs x hx),E.apply_symm_apply]

theorem actualReindexMetricIsometry {ι κ : Type*} [Fintype ι] [Fintype κ]
    (F : SphereMetric ι) (e : ι≃κ) (D : SphereDiffeomorphism ι)
    (hD : MetricIsometry F D) :
    MetricIsometry (actualReindexedMetric F e) (actualReindexSphereDiffeomorphism e D) := by
  let E := actualVecReindex e
  intro x p hx hp
  have hdot : ∀ x y,dot (E.symm x) (E.symm y)=dot x y := by
    intro x y
    have h := actualVecReindexDot e (E.symm x) (E.symm y)
    rw [E.apply_symm_apply,E.apply_symm_apply] at h
    exact h.symm
  have hx' : OnSphere (E.symm x) := by unfold OnSphere;rwa [hdot]
  have hp' : Tangent (E.symm x) (E.symm p) := by unfold Tangent;rwa [hdot]
  have hdiff : fderiv ℝ (actualReindexSphereDiffeomorphism e D).f x p=
      E (fderiv ℝ D.f (E.symm x) (E.symm p)) := by
    change fderiv ℝ (E ∘ D.f ∘ E.symm) x p=_
    rw [actualFderivPostCLE,actualFderivPreCLE]
    rfl
  change F.F (E.symm (E (D.f (E.symm x)))) (E.symm (fderiv ℝ (actualReindexSphereDiffeomorphism e D).f x p))=
    F.F (E.symm x) (E.symm p)
  rw [hdiff,E.symm_apply_apply,E.symm_apply_apply]
  exact hD _ _ hx' hp'

theorem actualReindexHomogeneous {ι κ : Type*} [Fintype ι] [Fintype κ]
    (F : SphereMetric ι) (e : ι≃κ) (hF : Homogeneous F) :
    Homogeneous (actualReindexedMetric F e) := by
  let E := actualVecReindex e
  intro x z hx hz
  have hdot : ∀ x y,dot (E.symm x) (E.symm y)=dot x y := by
    intro x y
    have h := actualVecReindexDot e (E.symm x) (E.symm y)
    rw [E.apply_symm_apply,E.apply_symm_apply] at h
    exact h.symm
  have hx' : OnSphere (E.symm x) := by unfold OnSphere;rwa [hdot]
  have hz' : OnSphere (E.symm z) := by unfold OnSphere;rwa [hdot]
  obtain ⟨D,hD,hxz⟩ := hF (E.symm x) (E.symm z) hx' hz'
  refine ⟨actualReindexSphereDiffeomorphism e D,actualReindexMetricIsometry F e D hD,?_⟩
  change E (D.f (E.symm x))=z
  rw [hxz,E.apply_symm_apply]

end
end HomogeneousRanders
