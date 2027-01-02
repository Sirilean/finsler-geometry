import HomogeneousRanders.ActualSU2RotatedMeanIntegrals
import HomogeneousRanders.SU2GlobalCylinderLift
import HomogeneousRanders.SU2GlobalAreaExceptional

/-! The nonantipodal endpoint is a specific unit quaternion phase
about the actual minimum direction, not an arbitrary circle map.
Its conjugation is the genuine fixed longitude rotation in the
oriented extremal-axis coordinates. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff BigOperators

theorem su2PhaseConjugationRodrigues (n v : Vec (Fin 3)) (hn : dot n n=1) (a : ℝ) :
    mixedConjugation (qUnitPhase (imag3 n) a) v=
      (Real.cos a^2-Real.sin a^2) • v-
      (2*Real.sin a*Real.cos a) • su2BodyCross n v+
      (2*Real.sin a^2*dot n v) • n := by
  have hu : n 0^2+n 1^2+n 2^2=1 := by simpa [dot,Fin.sum_univ_succ,pow_two,add_assoc] using hn
  funext i
  fin_cases i <;>
    simp [mixedConjugation,qUnitPhase,imagCoordinates,imag3,Q4.mul,Q4.conj,
      Q4.one,Q4.realQ,Q4.add,Q4.scale,su2BodyCross,Q4.cross,dot,Fin.sum_univ_succ,
      Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul] <;>
    nlinarith [congrArg (fun x => Real.sin a^2*v 0*x) hu,
      congrArg (fun x => Real.sin a^2*v 1*x) hu,
      congrArg (fun x => Real.sin a^2*v 2*x) hu]

theorem su2NorthPhaseLongitude (θ z a : ℝ) :
    mixedConjugation (qUnitPhase (imag3 su2North) a) (bodyDirection θ z)=
      bodyDirection (θ-2*a) z := by
  rw [su2PhaseConjugationRodrigues su2North _ su2NorthUnit]
  funext i
  fin_cases i <;>
    simp [su2North,bodyDirection,su2BodyCross,imagCoordinates,imag3,Q4.cross,
      dot,Fin.sum_univ_succ,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul,
      Real.cos_sub,Real.sin_sub,Real.cos_two_mul',Real.sin_two_mul] <;>
    nlinarith [congrArg (fun x => z*x) (Real.sin_sq_add_cos_sq a)]

theorem su2RotatedPhaseLongitude (e f n : Vec (Fin 3))
    (he : dot e e=1) (hf : dot f f=1) (hn : dot n n=1)
    (hef : dot e f=0) (hne : dot n e=0) (hnf : dot n f=0)
    (hor : su2BodyCross e f=n)
    (θ z a : ℝ) :
    mixedConjugation (qUnitPhase (imag3 n) a)
        (su2FrameRotation e f n (bodyDirection θ z))=
      su2FrameRotation e f n (bodyDirection (θ-2*a) z) := by
  let R := su2FrameRotation e f n
  have hN : R su2North=n := su2FrameRotationNorth e f n
  have hpair := su2FrameRotationPair e f n he hf hn hef hne hnf su2North (bodyDirection θ z)
  have hcross := su2FrameRotationCross e f n he hf hef hor su2North (bodyDirection θ z)
  rw [←su2NorthPhaseLongitude θ z a,su2PhaseConjugationRodrigues n _ hn,
    su2PhaseConjugationRodrigues su2North _ su2NorthUnit]
  change _=R _
  rw [map_add,map_sub,map_smul,map_smul,map_smul,hN,←hcross,hN,←hpair,hN]

theorem actualSU2CriticalAxisEndpointRotation (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (a : Vec (QIndex 1))
    (hEnd : ∀ γ, UnitGeodesic 3 F γ →
      γ 0=baseX (by decide : 1≤1) → γ Real.pi=a ∧
      ∀ t, 0<t → t≤Real.pi → γ t≠baseX (by decide : 1≤1))
    (e f n : Vec (Fin 3)) (he : dot e e=1) (hf : dot f f=1) (hn : dot n n=1)
    (hef : dot e f=0) (hne : dot n e=0) (hnf : dot n f=0)
    (hor : su2BodyCross e f=n) (hcrit : su2BodySphericalGrad F n=0)
    (θ z : ℝ) (hz : -1≤z) (hz' : z≤1) :
    let R := su2FrameRotation e f n
    let v : SU2BodySphere :=
      ⟨R (bodyDirection θ z),(su2FrameRotationPair e f n he hf hn hef hne hnf _ _).trans
        (su2BodyDirectionUnitClosed θ z hz hz')⟩
    (actualSU2BodyFlow F hF hAtlas Real.pi v).val=
      R (bodyDirection (θ-2*Real.pi*bodySupport F n) z) := by
  let R := su2FrameRotation e f n
  obtain ⟨_,_,hp⟩ := actualSU2CriticalEndpoint F hF hAtlas a hEnd n hn hcrit
  dsimp only
  rw [actualSU2BodyFlowCommonEndpoint F hF hAtlas a (fun γ hγ hγ0 => (hEnd γ hγ hγ0).1),
    ←hp]
  have h := su2RotatedPhaseLongitude e f n he hf hn hef hne hnf hor θ z
    (Real.pi*bodySupport F n)
  rw [mul_assoc 2 Real.pi (bodySupport F n)]
  exact h

end
end HomogeneousRanders
