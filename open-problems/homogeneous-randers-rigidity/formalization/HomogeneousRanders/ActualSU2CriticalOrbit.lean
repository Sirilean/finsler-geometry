import HomogeneousRanders.SU2CylinderHamiltonian

/-! Critical body directions give actual constant-body solutions.
Uniqueness follows from the true smooth support gradient near
unit directions. The canonical geodesic is consequently an
explicit quaternionic great-circle phase at its body support speed. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ContDiff

def su2BodyField (F : SphereMetric (QIndex 1)) (v : Vec (Fin 3)) : Vec (Fin 3) :=
  (2:ℝ) • su2BodyCross v (su2BodySphericalGrad F v)

theorem su2BodyFieldSmoothAtUnit (F : SphereMetric (QIndex 1))
    (v : Vec (Fin 3)) (hv : dot v v=1) : ContDiffAt ℝ ∞ (su2BodyField F) v := by
  have h := actualSU2BodySupportSmooth F v hv
  have hg : ContDiffAt ℝ ∞ (su2BodyGrad F) v :=
    (roundGradientLinear (ι:=Fin 3)).toContinuousLinearMap.contDiff.contDiffAt.comp v
      (h.fderiv_right (by simp))
  have hd : ContDiffAt ℝ ∞ (fun u => dot u (su2BodyGrad F u)) v := by unfold dot; fun_prop
  have hs : ContDiffAt ℝ ∞ (su2BodySphericalGrad F) v :=
    hg.sub (hd.smul contDiffAt_id)
  unfold su2BodyField su2BodyCross imagCoordinates Q4.cross imag3
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp [Pi.smul_apply] <;> fun_prop

theorem actualSU2CriticalBodyStationary (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (γ : ℝ → Vec (QIndex 1)) (hγ : UnitGeodesic 3 F γ)
    (hcrit : let v := imagCoordinates (Q4.mul (Q4.conj (getQ1 (γ 0)))
      (getQ1 (roundUnitMomentum F (γ 0) (deriv γ 0))))
      su2BodySphericalGrad F v=0) :
    let v := fun t => imagCoordinates (Q4.mul (Q4.conj (getQ1 (γ t)))
      (getQ1 (roundUnitMomentum F (γ t) (deriv γ t))))
    ∀ t, v t=v 0 := by
  let v := fun t => imagCoordinates (Q4.mul (Q4.conj (getQ1 (γ t)))
      (getQ1 (roundUnitMomentum F (γ t) (deriv γ t))))
  let A := su2BodyField F
  have h := actualSU2BodyEuler F hF hAtlas γ hγ
  have hder : ∀ t, HasDerivAt v (A (v t)) t := fun t => (h t).2
  have hv1 : dot (v 0) (v 0)=1 := (h 0).1
  have hA0 : A (v 0)=0 := by
    unfold A su2BodyField
    rw [hcrit]
    funext i
    fin_cases i <;> simp [su2BodyCross,imagCoordinates,Q4.cross,imag3]
  have hvc : Continuous v := continuous_iff_continuousAt.mpr (fun t => (hder t).continuousAt)
  let S := {t : ℝ | v t=v 0}
  have hclosed : IsClosed S := isClosed_eq hvc continuous_const
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨K,U,hU,hLip⟩ := ((su2BodyFieldSmoothAtUnit F (v 0) hv1).of_le
      (by simp : (1:WithTop ℕ∞)≤∞)).exists_lipschitzOnWith
    have hvt : v t=v 0 := ht
    have hvU : ∀ᶠ r in nhds t, v r∈U := by
      apply hvc.continuousAt.eventually
      rwa [hvt]
    have hu0 : v 0∈U := mem_of_mem_nhds hU
    have hf : ∀ᶠ r in nhds t, HasDerivAt v (A (v r)) r ∧ v r∈U := by
      filter_upwards [hvU] with r hr
      exact ⟨hder r,hr⟩
    have hg : ∀ᶠ r in nhds t, HasDerivAt (fun _ => v 0) (A (v 0)) r ∧ v 0∈U :=
      Eventually.of_forall (fun r => ⟨by rw [hA0]; exact hasDerivAt_const r _,hu0⟩)
    exact ODE_solution_unique_of_eventually (v:=fun (_:ℝ) => A) (s:=fun _ => U)
      (Eventually.of_forall (fun _ => hLip)) hf hg hvt
  have hS : S=Set.univ := IsClopen.eq_univ ⟨hclosed,hopen⟩ ⟨0,rfl⟩
  dsimp only
  intro t
  have ht : t∈S := by rw [hS]; trivial
  exact ht

theorem actualSU2CriticalGeodesicPhase (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (γ : ℝ → Vec (QIndex 1)) (hγ : UnitGeodesic 3 F γ)
    (hγ0 : γ 0=baseX (by decide : 1≤1))
    (hcrit : let v := imagCoordinates (Q4.mul (Q4.conj (getQ1 (γ 0)))
      (getQ1 (roundUnitMomentum F (γ 0) (deriv γ 0))))
      su2BodySphericalGrad F v=0) :
    let v := imagCoordinates (Q4.mul (Q4.conj (getQ1 (γ 0)))
      (getQ1 (roundUnitMomentum F (γ 0) (deriv γ 0))))
    ∀ t, getQ1 (γ t)=qUnitPhase (imag3 v) (bodySupport F v*t) := by
  let X := fun t => getQ1 (γ t)
  let Y := fun t => Q4.mul (Q4.conj (X t)) (getQ1 (deriv γ t))
  let v := fun t => imagCoordinates (Q4.mul (Q4.conj (X t))
    (getQ1 (roundUnitMomentum F (γ t) (deriv γ t))))
  let h := bodySupport F (v 0)
  let ξ := imag3 (v 0)
  let b := Q4.scale h ξ
  have hv := actualSU2CriticalBodyStationary F hF hAtlas γ hγ hcrit
  change ∀ t, v t=v 0 at hv
  have hv1 : dot (v 0) (v 0)=1 := (actualSU2BodyEuler F hF hAtlas γ hγ 0).1
  have hξ : Q4.Imaginary ξ := imag3Imaginary _
  have hξ1 : Q4.sqNorm ξ=1 := by rw [imag3Norm,hv1]
  have hY : ∀ t, Y t=b := by
    intro t
    obtain ⟨hx,hy,hu⟩ := hγ.2.1 t
    have he := actualSU2BodyVelocityGradient F hF (γ t) (deriv γ t) hx hy hu
    have hgrad : su2BodyGrad F (v 0)=h • v 0 := by
      have he0 := actualSU2BodyVelocityGradient F hF (γ 0) (deriv γ 0)
        (hγ.2.1 0).1 (hγ.2.1 0).2.1 (hγ.2.1 0).2.2
      unfold su2BodySphericalGrad at hcrit
      change su2BodyGrad F (v 0)-(dot (v 0) (su2BodyGrad F (v 0))) • v 0=0 at hcrit
      rw [he0.2.2.2.2] at hcrit
      exact sub_eq_zero.mp hcrit
    have hread := he.2.2.2.1
    change imag3 (su2BodyGrad F (v t))=Y t at hread
    rw [hv t,hgrad] at hread
    have hh : imag3 (h • v 0)=b := by
      apply Q4.extCoordinates <;> simp [imag3,b,ξ,Q4.scale,Pi.smul_apply,smul_eq_mul]
    exact hread.symm.trans hh
  have hXinv : ∀ t, Q4.mul (X t) (Q4.conj (X t))=Q4.one := by
    intro t
    have hX : Q4.sqNorm (X t)=1 := by unfold X; rw [getQ1Norm]; exact (hγ.2.1 t).1
    rw [Q4.mulConj,hX]
    apply Q4.extCoordinates <;> simp [Q4.scale,Q4.one]
  have hXd : ∀ t, HasQDerivAt X (Q4.mul (X t) b) t := by
    intro t
    have he : Q4.mul (X t) b=getQ1 (deriv γ t) := by
      rw [←hY t]
      unfold Y
      rw [←Q4.mulAssoc,hXinv t,Q4.oneMul]
    rw [he]
    exact getQ1CurveDerivative γ _ t ((hγ.1.differentiable (by simp) t).hasDerivAt)
  let Q := fun t => qUnitPhase ξ (h*t)
  have hQd : ∀ t, HasQDerivAt Q (Q4.mul (Q t) b) t :=
    fun t => qUnitPhaseDerivativeScaled ξ hξ hξ1 h t
  have hb : Q4.Imaginary b := by change h*ξ.r=0; rw [hξ,mul_zero]
  let W := fun t => Q4.mul (X t) (Q4.conj (Q t))
  have hd : ∀ t, HasQDerivAt W Q4.zero t := by
    intro t
    have hh := qDerivativeMul X (fun r => Q4.conj (Q r)) _ _ t (hXd t)
      (qConjugatePhaseDerivative Q (fun _ => b) t hb (hQd t))
    have he : Q4.add (Q4.mul (Q4.mul (X t) b) (Q4.conj (Q t)))
        (Q4.mul (X t) (Q4.neg (Q4.mul b (Q4.conj (Q t)))))=Q4.zero := by
      apply Q4.extCoordinates <;> simp [Q4.mul,Q4.add,Q4.neg,Q4.zero] <;> ring
    rwa [he] at hh
  have hW0 : W 0=Q4.one := by
    unfold W X Q
    rw [hγ0,getQ1Base,mul_zero,qUnitPhaseZero,Q4.oneMul]
    apply Q4.extCoordinates <;> simp [Q4.conj,Q4.one]
  dsimp only
  intro t
  have hW := (qDerivativeZeroGlobal W hd t).trans hW0
  have hQn := qUnitPhaseNorm ξ hξ hξ1 (h*t)
  have he := congrArg (fun z => Q4.mul z (Q t)) hW
  change Q4.mul (Q4.mul (X t) (Q4.conj (Q t))) (Q t)=Q4.mul Q4.one (Q t) at he
  rw [Q4.mulAssoc,Q4.conjMulSelf,hQn,Q4.oneMul] at he
  have h1 : Q4.scale 1 Q4.one=Q4.one := by apply Q4.extCoordinates <;> simp [Q4.scale,Q4.one]
  rwa [h1,Q4.mulOne] at he

end
end HomogeneousRanders
