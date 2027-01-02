import HomogeneousRanders.SupportHessianPositive

/-!
# Positivity of the actual mixed coefficient c

Use the actual horizontal quaternionic direction e*i, which is
normal to the mixed covector and annihilated by the vertical
moment differential. The true normal Hessian evaluated on this
unit direction equals c, proving c>0.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

def quaternionI : Q4 := ⟨0,1,0,0⟩

theorem quaternionIImaginary : Q4.Imaginary quaternionI := rfl
theorem quaternionIUnit : Q4.sqNorm quaternionI=1 := by norm_num [quaternionI,Q4.sqNorm,Q4.ip]

theorem actualMixedCPositive {k : ℕ} (hk : 2≤k)
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (v : Vec (Fin 3)) (hv : dot v v<1) :
    0<phiC hk F v := by
  let x := baseX (by omega : 1≤k)
  let e := baseE hk
  let V := imag3 v
  let p := mixedRepresentative hk V
  let Z := rightAct e quaternionI
  have hx : OnSphere x := quaternionicBaseXUnit _
  have he : OnSphere e := qBasisEUnit hk
  have hpp : dot p p=1 := mixedRepresentativeUnit hk V (by rw [imag3Norm]; exact hv.le)
  have hmoment : qHerm (fromReal x) (fromReal p)=V := mixedRepresentativeMoment hk V
  have hp : Tangent x p := by
    change dot x p=0
    rw [←qHermRealPart,hmoment]
    rfl
  have hZmoment : qHerm (fromReal x) (fromReal Z)=Q4.zero := by
    unfold Z
    rw [qHermRightActionActual,qBasisOrthogonal hk]
    simp [Q4.mul,Q4.zero]
  have hZ : Tangent x Z := by
    change dot x Z=0
    rw [←qHermRealPart,hZmoment]
    rfl
  have hZZ : dot Z Z=1 := by
    unfold Z
    rw [realRightActionNorm,show dot e e=1 from he,quaternionIUnit,mul_one]
  have hZne : Z≠0 := by intro h; rw [h] at hZZ; simp [dot] at hZZ
  have hcross : dot (rightAct x V) Z=0 := by
    rw [←qHermRealPart,qHermLeftRightActionActual,hZmoment]
    simp [Q4.mul,Q4.zero]
  have heZ : dot e Z=0 := qWindTangent e quaternionI quaternionIImaginary
  have hZp : dot p Z=0 := by
    change dot (rightAct x V+Real.sqrt (1-Q4.sqNorm V) • e) Z=0
    rw [dotAddLeft,dotSmulLeft,hcross,heZ,mul_zero,add_zero]
  have hvp : momentCoordinates x p=v := by
    unfold momentCoordinates
    rw [hmoment]
    funext i
    fin_cases i <;> simp [imagCoordinates,V,imag3]
  have hLZ : momentCoordinates x Z=0 := by
    unfold momentCoordinates
    rw [hZmoment]
    funext i
    fin_cases i <;> simp [imagCoordinates,Q4.zero]
  have hpos := actualSupportHessianNormalPositive F x p Z hx hp hpp hZ hZp hZne
  rw [actualMixedNormalHessian hk F hF x p Z Z hx hp hpp hZ hZ hZp hZp (by rwa [hvp]),
    hvp,hLZ,hZZ,mul_one,map_zero,add_zero] at hpos
  exact hpos

end
end HomogeneousRanders
