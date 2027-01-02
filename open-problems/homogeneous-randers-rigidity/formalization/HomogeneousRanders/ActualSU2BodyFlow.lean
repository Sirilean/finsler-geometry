import HomogeneousRanders.ActualSU2ReciprocalAreaBridge
import HomogeneousRanders.ActualSU2CriticalEndpoint

/-! Construct the true Hamiltonian body flow from the original
complete canonical geodesics. Every unit initial direction is
realized by the true dual maximizer; uniqueness is the actual
local smooth vector-field uniqueness on the unit body sphere.
The flow law and support conservation follow, not an extra axiom. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

abbrev SU2BodySphere := {v : Vec (Fin 3) // dot v v=1}

theorem actualSU2InitialBodyGeodesic (F : SphereMetric (QIndex 1))
    (hAtlas : HasAtlas (ι:=QIndex 1) 3) (n : SU2BodySphere) :
    ∃ γ : ℝ → Vec (QIndex 1), UnitGeodesic 3 F γ ∧
      γ 0=baseX (by decide : 1≤1) ∧
      roundUnitMomentum F (γ 0) (deriv γ 0)=su2BodyRightLinear (γ 0) n.val := by
  let x := baseX (by decide : 1≤1)
  let p := su2BodyRightLinear x n.val
  have hx : OnSphere x := quaternionicBaseXUnit _
  have hp := su2RightLinearTangent x hx n.val
  have hp1 : dot p p=1 := (su2RightLinearNorm x hx n.val).trans n.property
  have hpne : p≠0 := by intro h;rw [h] at hp1;simp [dot] at hp1
  obtain ⟨y,hyT,hy1,hmax⟩ := actualSupportMax F x p hx hp hpne
  have hs := (actualAmbientSupportSmooth F x p hx hp hpne).differentiableAt (by simp)
  have hy : DualVelocity F x p y := ⟨hyT,hy1,fun u hu =>
    (supportDifferentialAtActualMax F x p y hx hp hpne hyT hy1.le hmax hs u).trans
      (dotSwapActual u y)⟩
  obtain ⟨γ,hγ,hγ0,hγd⟩ := actualGlobalUnitGeodesic F hAtlas x y hx hyT hy1
  refine ⟨γ,hγ,hγ0,?_⟩
  rw [hγ0,hγd]
  exact actualRoundMomentumOfDualVelocity F x p y hx hp hp1 hy

theorem actualSU2BodyOrbitExists (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3) (n : SU2BodySphere) :
    ∃ v : ℝ → Vec (Fin 3), v 0=n.val ∧
      (∀ t, dot (v t) (v t)=1) ∧
      (∀ t, HasDerivAt v (su2BodyField F (v t)) t) ∧
      (∀ t, bodySupport F (v t)=bodySupport F n.val) := by
  obtain ⟨γ,hγ,hγ0,hN0⟩ := actualSU2InitialBodyGeodesic F hAtlas n
  let v := fun t => imagCoordinates (Q4.mul (Q4.conj (getQ1 (γ t)))
    (getQ1 (roundUnitMomentum F (γ t) (deriv γ t))))
  have hv0 : v 0=n.val := by
    unfold v
    rw [hN0]
    change imagCoordinates (Q4.mul (Q4.conj (getQ1 (γ 0)))
      (getQ1 (rightAct (γ 0) (imag3 n.val))))=n.val
    rw [getQ1RightAction,hγ0,getQ1Base,Q4.oneMul]
    have h1 : Q4.conj Q4.one=Q4.one := by apply Q4.extCoordinates <;> simp [Q4.conj,Q4.one]
    rw [h1,Q4.oneMul]
    funext i
    fin_cases i <;> simp [imagCoordinates,imag3]
  have h := actualSU2BodyEuler F hF hAtlas γ hγ
  have hH := (actualSU2BodyMomentumConservedNorm F hF hAtlas γ hγ).2.2
  refine ⟨v,hv0,fun t => (h t).1,fun t => (h t).2,?_⟩
  intro t
  rw [←hv0]
  exact (hH t).trans (hH 0).symm

theorem actualSU2BodyOrbitUnique (F : SphereMetric (QIndex 1))
    (v w : ℝ → Vec (Fin 3)) (hvw : v 0=w 0)
    (hv1 : ∀ t, dot (v t) (v t)=1) (hw1 : ∀ t, dot (w t) (w t)=1)
    (hv : ∀ t, HasDerivAt v (su2BodyField F (v t)) t)
    (hw : ∀ t, HasDerivAt w (su2BodyField F (w t)) t) :
    ∀ t, v t=w t := by
  have _ := hw1 0
  have hvc : Continuous v := continuous_iff_continuousAt.mpr (fun t => (hv t).continuousAt)
  have hwc : Continuous w := continuous_iff_continuousAt.mpr (fun t => (hw t).continuousAt)
  let S := {t : ℝ | v t=w t}
  have hclosed : IsClosed S := isClosed_eq hvc hwc
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨K,U,hU,hLip⟩ := ((su2BodyFieldSmoothAtUnit F (v t) (hv1 t)).of_le
      (by simp : (1:WithTop ℕ∞)≤∞)).exists_lipschitzOnWith
    have hvt : v t=w t := ht
    have hvU : ∀ᶠ r in nhds t, v r∈U := hvc.continuousAt.eventually hU
    have hwU : ∀ᶠ r in nhds t, w r∈U := hwc.continuousAt.eventually (by rwa [←hvt])
    have hf : ∀ᶠ r in nhds t, HasDerivAt v (su2BodyField F (v r)) r ∧ v r∈U := by
      filter_upwards [hvU] with r hr
      exact ⟨hv r,hr⟩
    have hg : ∀ᶠ r in nhds t, HasDerivAt w (su2BodyField F (w r)) r ∧ w r∈U := by
      filter_upwards [hwU] with r hr
      exact ⟨hw r,hr⟩
    exact ODE_solution_unique_of_eventually (v:=fun (_:ℝ) => su2BodyField F) (s:=fun _ => U)
      (Eventually.of_forall (fun _ => hLip)) hf hg hvt
  have hS : S=Set.univ := IsClopen.eq_univ ⟨hclosed,hopen⟩ ⟨0,hvw⟩
  intro t
  have ht : t∈S := by rw [hS];trivial
  exact ht

def actualSU2BodyOrbit (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3) (n : SU2BodySphere) : ℝ → Vec (Fin 3) :=
  Classical.choose (actualSU2BodyOrbitExists F hF hAtlas n)

theorem actualSU2BodyOrbitSpec (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3) (n : SU2BodySphere) :
    let v := actualSU2BodyOrbit F hF hAtlas n
    v 0=n.val ∧ (∀ t, dot (v t) (v t)=1) ∧
      (∀ t, HasDerivAt v (su2BodyField F (v t)) t) ∧
      (∀ t, bodySupport F (v t)=bodySupport F n.val) :=
  Classical.choose_spec (actualSU2BodyOrbitExists F hF hAtlas n)

def actualSU2BodyFlow (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3) (t : ℝ) (n : SU2BodySphere) : SU2BodySphere :=
  ⟨actualSU2BodyOrbit F hF hAtlas n t,(actualSU2BodyOrbitSpec F hF hAtlas n).2.1 t⟩

theorem actualSU2BodyFlowZero (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3) (n : SU2BodySphere) :
    actualSU2BodyFlow F hF hAtlas 0 n=n := Subtype.ext (actualSU2BodyOrbitSpec F hF hAtlas n).1

theorem actualSU2BodyFlowAdd (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3) (s t : ℝ) (n : SU2BodySphere) :
    actualSU2BodyFlow F hF hAtlas (s+t) n=
      actualSU2BodyFlow F hF hAtlas t (actualSU2BodyFlow F hF hAtlas s n) := by
  let v := actualSU2BodyOrbit F hF hAtlas n
  let w := actualSU2BodyOrbit F hF hAtlas (actualSU2BodyFlow F hF hAtlas s n)
  have hv := actualSU2BodyOrbitSpec F hF hAtlas n
  have hw := actualSU2BodyOrbitSpec F hF hAtlas (actualSU2BodyFlow F hF hAtlas s n)
  have hshift : ∀ r, HasDerivAt (fun p => v (s+p)) (su2BodyField F (v (s+r))) r := by
    intro r
    have hline : HasDerivAt (fun p : ℝ => s+p) 1 r := (hasDerivAt_id r).const_add s
    simpa [Function.comp_def,v] using ((hv.2.2.1 (s+r)).scomp r hline)
  have h := actualSU2BodyOrbitUnique F (fun p => v (s+p)) w
    (by simpa [v,w,actualSU2BodyFlow] using hw.1.symm)
    (fun r => hv.2.1 (s+r)) hw.2.1 hshift hw.2.2.1 t
  exact Subtype.ext h

theorem actualSU2BodyFlowSupportInvariant (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (t : ℝ) (n : SU2BodySphere) :
    bodySupport F (actualSU2BodyFlow F hF hAtlas t n).val=bodySupport F n.val :=
  (actualSU2BodyOrbitSpec F hF hAtlas n).2.2.2 t

theorem actualSU2BodyFlowCriticalFixed (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (n : SU2BodySphere) (hcrit : su2BodySphericalGrad F n.val=0) (t : ℝ) :
    actualSU2BodyFlow F hF hAtlas t n=n := by
  let v := actualSU2BodyOrbit F hF hAtlas n
  have hv := actualSU2BodyOrbitSpec F hF hAtlas n
  have hA : su2BodyField F n.val=0 := by
    unfold su2BodyField
    rw [hcrit]
    funext i
    fin_cases i <;> simp [su2BodyCross,imagCoordinates,Q4.cross,imag3]
  have hconst : ∀ r, HasDerivAt (fun _ : ℝ => n.val) (su2BodyField F n.val) r := by
    intro r
    rw [hA]
    exact hasDerivAt_const r _
  exact Subtype.ext (actualSU2BodyOrbitUnique F v (fun _ => n.val) hv.1 hv.2.1
    (fun _ => n.property) hv.2.2.1 hconst t)

end
end HomogeneousRanders
