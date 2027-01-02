import HomogeneousRanders.ActualTerminalIndicatrixOpen

/-! Compactness and connectedness of true indicatrices turn the
actual terminal locally onto map into a bijection. The inverse
time flow then gives the common backward endpoint required by
the collapsed boundary collar. This works for nonreversible F. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set Function

theorem actualBoundaryIndicatrixCompact {n : ℕ} (F : SphereMetric (Fin (n+1)))
    (x : Vec (Fin (n+1))) (hx : OnSphere x) :
    CompactSpace (BoundaryUnitIndicatrix F x) := by
  let S := finslerUnitTangentLocus F∩{p | p.1=x}
  have hc : IsCompact S := (actualFinslerUnitTangentCompact F).inter_right
    (isClosed_eq continuous_fst continuous_const)
  have he : Prod.snd '' S={v : Vec (Fin (n+1)) | Tangent x v ∧ F.F x v=1} := by
    ext v
    constructor
    · rintro ⟨p,⟨hp,hpx⟩,rfl⟩
      exact hpx ▸ hp.2
    · intro hv
      exact ⟨(x,v),⟨⟨hx,hv.1,hv.2⟩,rfl⟩,rfl⟩
  have hh := hc.image continuous_snd
  rw [he] at hh
  exact isCompact_iff_compactSpace.mp hh

theorem actualCommonTerminalVelocityBijection {n : ℕ} (hn : 2≤n)
    (F : SphereMetric (Fin (n+1))) (hflag : ScalarFlag n F)
    (P : ActualUnitFlowFamily F hflag.1) (x z : Vec (Fin (n+1)))
    (hx : OnSphere x) (hz : OnSphere z) (T : ℝ)
    (hCommon : ∀ u : BoundaryUnitIndicatrix F x,
      FirstConjugateAt n F (fun r=>(P.flow (x,u.val) r).1) T ∧ (P.flow (x,u.val) T).1=z) :
    let terminal := actualBoundaryTerminalVelocity F x z hx T P.flow P.unitInvariant (fun u=>(hCommon u).2)
    Function.Bijective terminal ∧ ∀ w : BoundaryUnitIndicatrix F z,(P.flow (z,w.val) (-T)).1=x := by
  let terminal := actualBoundaryTerminalVelocity F x z hx T P.flow P.unitInvariant (fun u=>(hCommon u).2)
  letI := actualBoundaryIndicatrixCompact F x hx
  letI := actualBoundaryIndicatrixConnected (by omega : 2≤n) F hflag.1 z hz
  have hc : Continuous terminal := Continuous.subtype_mk
    (continuous_snd.comp ((P.initialSmooth T).continuous.comp (continuous_const.prodMk continuous_subtype_val))) _
  have hrC : IsClosed (Set.range terminal) := isCompact_range hc |>.isClosed
  have hrO : IsOpen (Set.range terminal) := by
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨u,rfl⟩
    exact actualTerminalVelocityLocallyOnto hn F hflag P x z hx hz T hCommon u
  have hR : Set.range terminal=Set.univ := by
    rcases isClopen_iff.mp (show IsClopen (Set.range terminal) from ⟨hrC,hrO⟩) with h|h
    · letI := boundaryIndicatrixNonempty (by omega : 1≤n) F hflag.1 x hx
      let u : BoundaryUnitIndicatrix F x := Classical.choice inferInstance
      have he : terminal u∈Set.range terminal := ⟨u,rfl⟩
      rw [h] at he
      exact False.elim he
    · exact h
  have hs : Function.Surjective terminal := fun w=>by
    have hw : w∈Set.range terminal := by rw [hR];exact mem_univ _
    exact hw
  obtain ⟨L,hLip⟩ := P.smoothA.lipschitzWith_of_hasCompactSupport P.compactA (by simp)
  have hgroup := boundaryActualFlowGroupLaw P.A L hLip P.flow P.initial P.solution
  have hback : ∀ w : BoundaryUnitIndicatrix F z,(P.flow (z,w.val) (-T)).1=x := by
    intro w
    obtain ⟨u,hu⟩ := hs w
    have hp := actualBoundaryTerminalPair F x z hx T P.flow P.unitInvariant (fun u=>(hCommon u).2) u
    change P.flow (x,u.val) T=(z,(terminal u).val) at hp
    rw [hu] at hp
    have he := congrArg (fun p=>P.flow p (-T)) hp
    change P.flow (P.flow (x,u.val) T) (-T)=P.flow (z,w.val) (-T) at he
    rw [hgroup,add_neg_cancel,P.initial] at he
    exact (congrArg Prod.fst he).symm
  exact ⟨actualBoundaryTerminalVelocityBijective F x z hx hz T P.flow P.unitInvariant
    P.initial hgroup (fun u=>(hCommon u).2) hback,hback⟩

end
end HomogeneousRanders
