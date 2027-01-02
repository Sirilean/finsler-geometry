import HomogeneousRanders.ActualSphereActionCircleSubgroup

/-! Every compact simply connected group continuously and
faithfully represented inside the unit complex numbers is
trivial. Any nontrivial point would give a full circle image,
whose once-around loop lifts continuously by compactness;
its contraction contradicts the explicit winding obstruction. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
variable {G:Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [SimplyConnectedSpace G]

theorem actualCompactSimplyConnectedCircleSubgroup_trivial (f:G→*ℂˣ)
    (hf:Continuous (fun g:G=>(f g).val))
    (hfi:Function.Injective f)
    (hu:∀ g,‖(f g).val‖=1):∀ g:G,g=1:=by
  intro g
  by_contra hg
  have hne:(f g).val≠1:=fun he=>hg (hfi (Units.ext (by simpa using he)))
  have hAll:=actualCircleSubgroup_allPhases f hf hu g hne
  have hEmb:Function.Injective (fun g:G=>(f g).val):=
    fun g h he=>hfi (Units.ext he)
  have hInd:IsInducing (fun g:G=>(f g).val):=
    (hf.isClosedEmbedding hEmb).toIsEmbedding.isInducing
  have hLoop:∀ t:unitInterval,∃ h:G,(f h).val=actualCircleLoop t:=by
    intro t
    simpa [actualCircleLoop,actualCircleLoopLog,actualUnitPhase,Complex.ofReal_mul] using
      hAll (2*Real.pi*t.val)
  let p:=fun t:unitInterval=>Classical.choose (hLoop t)
  have hp:∀ t,(f (p t)).val=actualCircleLoop t:=fun t=>Classical.choose_spec (hLoop t)
  have hpc:Continuous p:=hInd.continuous_iff.mpr (by
    have he:(fun t:unitInterval=>(f (p t)).val)=actualCircleLoop:=funext hp
    change Continuous (fun t:unitInterval=>(f (p t)).val)
    rw [he]
    exact Complex.continuous_exp.comp actualCircleLoopLog_continuous)
  have hp0:p 0=1:=by
    apply hEmb
    change (f (p 0)).val=(f 1).val
    rw [hp,actualCircleLoop_at_zero,map_one]
    rfl
  have hp1:p 1=1:=by
    apply hEmb
    change (f (p 1)).val=(f 1).val
    rw [hp,actualCircleLoop_at_one,map_one]
    rfl
  let P:Path (1:G) 1:={toFun:=p,continuous_toFun:=hpc,source':=hp0,target':=hp1}
  obtain ⟨H⟩:=SimplyConnectedSpace.paths_homotopic P (Path.refl (1:G))
  let F:=fun q:unitInterval×unitInterval=>(f (H q)).val
  apply actualCircleLoop_no_nonzero_contraction F (hf.comp H.continuous)
    (fun _=>Units.ne_zero _)
  · intro t
    change (f (H (0,t))).val=actualCircleLoop t
    rw [show H (0,t)=p t from H.map_zero_left t]
    exact hp t
  · intro t
    change (f (H (1,t))).val=1
    rw [show H (1,t)=1 from H.map_one_left t]
    simp
  · intro s
    change (f (H (s,0))).val=1
    rw [show H (s,0)=p 0 from H.prop' s 0 (Or.inl rfl)]
    simp [hp0]
  · intro s
    change (f (H (s,1))).val=1
    rw [show H (s,1)=p 1 from H.prop' s 1 (Or.inr rfl)]
    simp [hp1]

end
end HomogeneousRanders
