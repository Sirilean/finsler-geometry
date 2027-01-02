import HomogeneousRanders.SphereCoveringNoReturn

/-!
# Based lifts and the deck group of a simply connected covering

The actual path transport and the homotopy rectangle argument are used
to construct the lift, rather than postulating a lift of each map.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Topology
open scoped ContinuousMap

def ActualLocalPathBasis (Y : Type*) [TopologicalSpace Y] : Prop :=
  ∀ (U : Set Y), IsOpen U → ∀ y∈U, ∃ V : Set Y,
    IsOpen V ∧ y∈V ∧ V ⊆ U ∧
      ∀ z∈V, ∃ p : Path y z, ∀ t,p t∈U

theorem actualLocalPathBasisChart {n : ℕ} {Y : Type*} [TopologicalSpace Y]
    {U : Set Y} (hU : IsOpen U) (e : U ≃ₜ Vec (Fin n))
    (W : Set Y) (hW : IsOpen W) (y : Y) (hy : y∈U) (hyW : y∈W) :
    ∃ V : Set Y, IsOpen V ∧ y∈V ∧ V⊆W ∧
      ∀ z∈V, ∃ p : Path y z, ∀ t,p t∈W := by
  let yU : U := ⟨y,hy⟩
  let O := (fun v : Vec (Fin n) => (e.symm v).val) ⁻¹' W
  have hO : IsOpen O := hW.preimage (continuous_subtype_val.comp e.symm.continuous)
  have hyO : e yU∈O := by simpa [O] using hyW
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hyO)
  let B := e ⁻¹' Metric.ball (e yU) r
  let V : Set Y := Subtype.val '' B
  have hV : IsOpen V := hU.isOpenMap_subtype_val B
    (Metric.isOpen_ball.preimage e.continuous)
  refine ⟨V,hV,⟨yU,Metric.mem_ball_self hr,rfl⟩,?_,?_⟩
  · rintro z ⟨zU,hz,rfl⟩
    have hh := hball hz
    simpa [O] using hh
  · rintro z ⟨zU,hz,rfl⟩
    let J := ((convex_ball (e yU) r).isPathConnected
      ⟨e yU,Metric.mem_ball_self hr⟩).joinedIn
      (e yU) (Metric.mem_ball_self hr) (e zU) hz
    let p : Path y zU.val := (J.somePath.map (continuous_subtype_val.comp e.symm.continuous)).cast
      (by simp [yU]) (by simp)
    refine ⟨p,?_⟩
    intro t
    exact hball (J.somePath_mem t)

theorem actualSphereLocalPathBasis (n : ℕ) : ActualLocalPathBasis (RoundSphereType n) := by
  intro W hW y hy
  have hmem : y∈sphereNorthOpen n ∪ sphereSouthOpen n := by
    rw [spherePoleCover]; trivial
  rcases hmem with hn | hs
  · exact actualLocalPathBasisChart (sphereNorthOpen_isOpen n)
      (sphereNorthHomeo n) W hW y hn hy
  · exact actualLocalPathBasisChart (sphereSouthOpen_isOpen n)
      (sphereSouthHomeo n) W hW y hs hy

section Lift
variable {E X Y : Type*} [TopologicalSpace E] [TopologicalSpace X]
  [TopologicalSpace Y] [SimplyConnectedSpace Y]
  {f : E → X} (hf : IsCoveringMap f)
  (g : C(Y,X)) (y₀ : Y) (a : CoverFiber f (g y₀))

def actualBasedCoverLiftFiber (y : Y) : CoverFiber f (g y) :=
  coveringTransport hf ((PathConnectedSpace.somePath y₀ y).map g.continuous) a

theorem actualBasedCoverLiftVia {y : Y} (p : Path y₀ y) :
    actualBasedCoverLiftFiber hf g y₀ a y =
      coveringTransport hf (p.map g.continuous) a := by
  unfold actualBasedCoverLiftFiber
  exact coveringTransportHomotopic hf
    ((SimplyConnectedSpace.paths_homotopic (PathConnectedSpace.somePath y₀ y) p).map g) a

theorem actualBasedCoverLiftAlong {y z : Y} (p : Path y z) :
    actualBasedCoverLiftFiber hf g y₀ a z =
      coveringTransport hf (p.map g.continuous) (actualBasedCoverLiftFiber hf g y₀ a y) := by
  let q := PathConnectedSpace.somePath y₀ y
  rw [actualBasedCoverLiftVia hf g y₀ a (q.trans p)]
  have he : (q.trans p).map g.continuous = (q.map g.continuous).trans (p.map g.continuous) := by
    exact Path.map_trans q p g.continuous
  rw [he,coveringTransportTrans]
  rfl

def actualBasedCoverLift (y : Y) : E :=
  (actualBasedCoverLiftFiber hf g y₀ a y).val

theorem actualBasedCoverLiftOver (y : Y) :
    f (actualBasedCoverLift hf g y₀ a y)=g y :=
  mem_singleton_iff.mp (actualBasedCoverLiftFiber hf g y₀ a y).property

theorem actualBasedCoverLiftAtBase : actualBasedCoverLift hf g y₀ a y₀=a.val := by
  unfold actualBasedCoverLift
  rw [actualBasedCoverLiftVia hf g y₀ a (Path.refl y₀)]
  have he : (Path.refl y₀).map g.continuous = Path.refl (g y₀) := by ext t; rfl
  rw [he,coveringTransportRefl]

/-- In a small path neighbourhood, the actual lift has constant sheet
label and is therefore exactly one of the continuous chart branches. -/
theorem actualBasedCoverLiftContinuous (hY : ActualLocalPathBasis Y) :
    Continuous (actualBasedCoverLift hf g y₀ a) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  let C := coverChart hf (g y)
  let W := g ⁻¹' C.U
  have hW : IsOpen W := C.openU.preimage g.continuous
  obtain ⟨V,hV,hyV,hVW,hpath⟩ := hY W hW y C.memU
  let label := coverChartLabel C C.memU (actualBasedCoverLiftFiber hf g y₀ a y)
  have hbranch : ∀ z : V,
      actualBasedCoverLift hf g y₀ a z.val =
        (C.homeo.symm (⟨g z.val,hVW z.property⟩,label)).val := by
    intro z
    obtain ⟨p,hp⟩ := hpath z.val z.property
    have hlabel := coveringTransportLabel hf C (p.map g.continuous)
      C.memU (hVW z.property) hp (actualBasedCoverLiftFiber hf g y₀ a y)
    rw [←actualBasedCoverLiftAlong hf g y₀ a p] at hlabel
    let u := actualBasedCoverLiftFiber hf g y₀ a z.val
    let uU : f ⁻¹' C.U := ⟨u.val,by change f u.val ∈ C.U; rw [mem_singleton_iff.mp u.property]; exact hVW z.property⟩
    have he : C.homeo uU = (⟨g z.val,hVW z.property⟩,label) := by
      apply Prod.ext
      · apply Subtype.ext
        rw [C.proj_eq]
        exact mem_singleton_iff.mp u.property
      · exact hlabel
    have hi := congrArg C.homeo.symm he
    rw [C.homeo.symm_apply_apply] at hi
    exact congrArg Subtype.val hi
  have hC : Continuous (fun z : V =>
      (C.homeo.symm (⟨g z.val,hVW z.property⟩,label)).val) :=
    continuous_subtype_val.comp (C.homeo.symm.continuous.comp
      (((g.continuous.comp continuous_subtype_val).subtype_mk _).prodMk continuous_const))
  have hR : Continuous (V.restrict (actualBasedCoverLift hf g y₀ a)) := by
    convert hC using 1
    funext z
    exact hbranch z
  exact (continuousOn_iff_continuous_restrict.mpr hR).continuousAt (hV.mem_nhds hyV)

end Lift

section Uniqueness
variable {E X Y : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]
  [PathConnectedSpace Y] {f : E → X}

theorem actualCoverLiftUnique (hf : IsCoveringMap f) {u v : Y → E}
    (hu : Continuous u) (hv : Continuous v) (h : ∀ y,f (u y)=f (v y))
    (y₀ : Y) (he : u y₀=v y₀) : u=v := by
  funext y
  let p := PathConnectedSpace.somePath y₀ y
  have hh := hf.eq_of_comp_eq (hu.comp p.continuous) (hv.comp p.continuous)
    (funext fun t => h (p t)) 0 (by simpa using he)
  simpa using congrFun hh 1

end Uniqueness

end
end HomogeneousRanders
