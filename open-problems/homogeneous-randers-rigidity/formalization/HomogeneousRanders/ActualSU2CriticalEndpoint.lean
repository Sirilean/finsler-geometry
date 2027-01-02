import HomogeneousRanders.ActualSU2CriticalOrbit

/-! At any genuine critical unit body direction, construct its
actual canonical geodesic. If the original common endpoint and
no-return conclusion has been established, the critical support
lies in (0,2) and satisfies the exact endpoint phase equation.
This isolates the topological dependency without assuming the
body mean or rigidity conclusion. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

theorem actualSU2CriticalEndpoint (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (a : Vec (QIndex 1))
    (hEnd : ∀ γ, UnitGeodesic 3 F γ → γ 0=baseX (by decide : 1≤1) →
      γ Real.pi=a ∧ ∀ t, 0<t → t≤Real.pi → γ t≠baseX (by decide : 1≤1))
    (v : Vec (Fin 3)) (hv : dot v v=1) (hcrit : su2BodySphericalGrad F v=0) :
    0<bodySupport F v ∧ bodySupport F v<2 ∧
      qUnitPhase (imag3 v) (Real.pi*bodySupport F v)=getQ1 a := by
  let x := baseX (by decide : 1≤1)
  let p := rightAct x (imag3 v)
  have hx : OnSphere x := quaternionicBaseXUnit _
  have hp : Tangent x p := by
    change dot x (rightAct x (imag3 v))=0
    rw [←qHermRealPart,qHermRightActionActual,qHermUnitFromSphere x hx,Q4.oneMul]
    rfl
  have hp1 : dot p p=1 := by
    unfold p
    rw [realRightActionNorm,show dot x x=1 from hx,one_mul,imag3Norm,hv]
  have hpne : p≠0 := by intro h; rw [h] at hp1; simp [dot] at hp1
  let h := bodySupport F v
  have hh : 0<h := supportPositiveAtTangent F x p hx hp hpne
    (supportSetsBounded F x p hx hp hpne p)
  obtain ⟨y,hyT,hy1,hmax⟩ := actualSupportMax F x p hx hp hpne
  have hs := (actualAmbientSupportSmooth F x p hx hp hpne).differentiableAt (by simp)
  have hy : DualVelocity F x p y := ⟨hyT,hy1,fun u hu =>
    (supportDifferentialAtActualMax F x p y hx hp hpne hyT hy1.le hmax hs u).trans
      (dotSwapActual u y)⟩
  obtain ⟨γ,hγ,hγ0,hγd⟩ := actualGlobalUnitGeodesic F hAtlas x y hx hyT hy1
  have hN0 : roundUnitMomentum F (γ 0) (deriv γ 0)=p := by
    rw [hγ0,hγd]
    exact actualRoundMomentumOfDualVelocity F x p y hx hp hp1 hy
  have hv0 : imagCoordinates (Q4.mul (Q4.conj (getQ1 (γ 0)))
      (getQ1 (roundUnitMomentum F (γ 0) (deriv γ 0))))=v := by
    rw [hN0,hγ0]
    unfold p
    rw [getQ1RightAction]
    unfold x
    rw [getQ1Base,←Q4.mulAssoc]
    have h1 : Q4.conj Q4.one=Q4.one := by apply Q4.extCoordinates <;> simp [Q4.conj,Q4.one]
    rw [h1,Q4.oneMul,Q4.oneMul]
    funext i
    fin_cases i <;> simp [imagCoordinates,imag3]
  have hphase := actualSU2CriticalGeodesicPhase F hF hAtlas γ hγ hγ0
    (by rw [hv0]; exact hcrit)
  have hphase' : ∀ t, getQ1 (γ t)=qUnitPhase (imag3 v) (h*t) := by
    intro t
    have hs := hphase t
    rwa [hv0] at hs
  obtain ⟨hγπ,hnoReturn⟩ := hEnd γ hγ hγ0
  have hh2 : h<2 := by
    by_contra! hge
    let t := 2*Real.pi/h
    have ht : 0<t := div_pos (by positivity) hh
    have htπ : t≤Real.pi := by
      apply (div_le_iff₀ hh).mpr
      nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hge)]
    have hht : h*t=2*Real.pi := by unfold t; field_simp [ne_of_gt hh]
    have hq := hphase' t
    rw [hht] at hq
    have he : qUnitPhase (imag3 v) (2*Real.pi)=Q4.one := by
      apply Q4.extCoordinates <;> simp [qUnitPhase,Q4.realQ,Q4.add,Q4.scale,Q4.one,
        Real.cos_two_pi,Real.sin_two_pi]
    rw [he] at hq
    apply hnoReturn t ht htπ
    apply (Function.LeftInverse.injective putGetQ1)
    rwa [getQ1Base]
  refine ⟨hh,hh2,?_⟩
  have hπ := hphase' Real.pi
  rw [hγπ,mul_comm] at hπ
  exact hπ.symm

theorem su2CriticalAntipodalSupportOne (v : Vec (Fin 3)) (h : ℝ)
    (hv : dot v v=1) (hh : 0<h) (hh2 : h<2)
    (he : qUnitPhase (imag3 v) (Real.pi*h)=Q4.neg Q4.one) : h=1 := by
  have hcos := congrArg Q4.r he
  have _ := imag3Norm v |>.trans hv
  simp [qUnitPhase,Q4.add,Q4.realQ,Q4.scale,imag3,Q4.neg,Q4.one] at hcos
  have hs : Real.sin (Real.pi*h)=0 := by
    have htr := Real.sin_sq_add_cos_sq (Real.pi*h)
    rw [hcos] at htr
    nlinarith
  obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp hs
  have heq : (k:ℝ)=h := by
    apply mul_left_cancel₀ (ne_of_gt Real.pi_pos)
    simpa [mul_comm] using hk
  have hk0 : 0<k := by exact_mod_cast (show (0:ℝ)<(k:ℝ) by rwa [heq])
  have hk2 : k<2 := by exact_mod_cast (show (k:ℝ)<2 by rwa [heq])
  have hk1 : k=1 := by omega
  rw [hk1,Int.cast_one] at heq
  exact heq.symm

end
end HomogeneousRanders
