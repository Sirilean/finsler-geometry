import HomogeneousRanders.ActualDualSmoothness

/-!
# Smoothness of the actual mixed support profile

The mixed representative never vanishes on the open unit ball.
The square root is evaluated at a strictly positive argument, and
the original support is smooth by the actual Legendre inverse.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open scoped BigOperators

theorem imag3Imaginary (v : Vec (Fin 3)) : Q4.Imaginary (imag3 v) := rfl

theorem imag3Norm (v : Vec (Fin 3)) :
    Q4.sqNorm (imag3 v)=dot v v := by
  simp [Q4.sqNorm,Q4.ip,imag3,dot,Fin.sum_univ_succ,add_assoc]

theorem mixedProfileSmoothAt {k : ℕ} (hk : 2≤k)
    (F : SphereMetric (QIndex k)) (v : Vec (Fin 3))
    (hv : dot v v<1) :
    ContDiffAt ℝ ∞ (phiFromSupport hk F) v := by
  let x := baseX (by omega : 1≤k)
  let e := baseE hk
  let m := fun u : Vec (Fin 3) => rightAct x (imag3 u)+Real.sqrt (1-dot u u) • e
  have hx : OnSphere x := quaternionicBaseXUnit _
  have hmt : Tangent x (m v) := by
    have hm : Tangent x (mixedRepresentative hk (imag3 v)) := by
      change dot x (mixedRepresentative hk (imag3 v))=0
      have he := mixedRepresentativeMoment hk (imag3 v)
      rw [←qHermRealPart,he]
      rfl
    simpa [m,mixedRepresentative,imag3Norm] using hm
  have hmu : dot (m v) (m v)=1 := by
    have he := mixedRepresentativeUnit hk (imag3 v) (by rw [imag3Norm]; exact hv.le)
    simpa [m,mixedRepresentative,imag3Norm] using he
  have hmn : m v≠0 := by intro h; rw [h] at hmu; simp [dot] at hmu
  have hs := actualAmbientSupportSmooth F x (m v) hx hmt hmn
  have hright : ContDiff ℝ ∞ (fun u : Vec (Fin 3) => rightAct x (imag3 u)) := by
    apply contDiff_pi.2
    intro i
    rcases i with ⟨j,l⟩
    fin_cases l <;> simp [rightAct,toReal,fromReal,imag3,Q4.mul] <;> fun_prop
  have hnorm : ContDiff ℝ ∞ (fun u : Vec (Fin 3) => 1-dot u u) := by
    unfold dot
    fun_prop
  have hsqrt : ContDiffAt ℝ ∞ (fun u : Vec (Fin 3) => Real.sqrt (1-dot u u)) v :=
    hnorm.contDiffAt.sqrt (ne_of_gt (sub_pos.mpr hv))
  have hm : ContDiffAt ℝ ∞ m v :=
    hright.contDiffAt.add (hsqrt.smul contDiffAt_const)
  exact hs.comp v hm

/-- In particular the true profile is differentiable at the origin
and at every interior mixed direction, as required in the exact
Hamiltonian chain. -/
theorem mixedProfileDifferentiableAt {k : ℕ} (hk : 2≤k)
    (F : SphereMetric (QIndex k)) (v : Vec (Fin 3))
    (hv : dot v v<1) :
    DifferentiableAt ℝ (phiFromSupport hk F) v :=
  (mixedProfileSmoothAt hk F v hv).differentiableAt (by simp)

end
end HomogeneousRanders
