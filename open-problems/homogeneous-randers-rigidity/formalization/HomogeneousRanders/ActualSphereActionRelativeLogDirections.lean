import HomogeneousRanders.ActualSphereActionClosedFactorDirections

/-! Uniformly near the identity, the genuine ambient local
logarithm maps exactly the closed matrix subgroup into its
actual exponential direction space. This follows from the
already constructed subgroup chart and uniqueness of the
ambient local exponential inverse. It is the local ingredient
for relative charts of a closed subgroup in a compact group. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology

variable {A:Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]

theorem actualMatrixGroupLog_near_one_memDirections (H:Subgroup Aˣ)
    (hH:IsClosed (actualMatrixSubgroupValues H)):
    ∀ᶠ a in 𝓝 (1:A),a∈actualMatrixSubgroupValues H→
      actualMatrixLogGerm a∈actualMatrixIdentityDirections H hH:=by
  let L:=actualMatrixIdentityDirections H hH
  obtain ⟨M,hM⟩:=Submodule.exists_isCompl L
  obtain ⟨e,U,h0,hU,hSub,hForward,hInv,hSlice⟩:=actualMatrixSubgroup_expProductChart_regular H hH M hM
  have hE0:e 0=1:=by rw [hForward];simp [actualMatrixComplementExponential,NormedSpace.exp_zero]
  have h0src:(0:L×M)∈e.source:=hSub h0
  have h1tgt:(1:A)∈e.target:=by simpa [hE0] using e.map_source h0src
  have hInv0:e.symm (1:A)=0:=by rw [←hE0,e.left_inv h0src]
  have hC:ContinuousAt e.symm (1:A):=
    e.continuousOn_symm.continuousAt (e.open_target.mem_nhds h1tgt)
  have hNear1:Tendsto (fun a:A=>(e.symm a).1.val) (𝓝 1) (𝓝 0):=by
    have h:=((continuous_subtype_val.comp continuous_fst).continuousAt.comp hC).tendsto
    simpa [hInv0] using h
  have hImage:IsOpen (e '' U):=e.isOpen_image_of_subset_source hU hSub
  have h1Image:(1:A)∈e '' U:=⟨0,h0,hE0⟩
  have hNearLog:∀ᶠ a in 𝓝 (1:A),
      actualMatrixLogGerm (NormedSpace.exp ℝ (e.symm a).1.val)=(e.symm a).1.val:=
    hNear1.eventually actualMatrixLogExp_eventually
  filter_upwards [hImage.mem_nhds h1Image,hNearLog] with a ha hLog hGa
  obtain ⟨p,hp,he⟩:=ha
  have hEp:e.symm a=p:=by rw [←he,e.left_inv (hSub hp)]
  have hp0:p.2=0:=(hSlice p hp).mp (he.symm ▸ hGa)
  have hExp: a=NormedSpace.exp ℝ (e.symm a).1.val:=by
    rw [hEp,←he,hForward]
    simp [actualMatrixComplementExponential,hp0,NormedSpace.exp_zero]
  rw [hExp,hLog]
  exact (e.symm a).1.property

theorem actualMatrixGroupExp_near_zero_iffDirections (H:Subgroup Aˣ)
    (hH:IsClosed (actualMatrixSubgroupValues H)):
    ∀ᶠ x in 𝓝 (0:A),NormedSpace.exp ℝ x∈actualMatrixSubgroupValues H↔
      x∈actualMatrixIdentityDirections H hH:=by
  have hExp:Tendsto (NormedSpace.exp ℝ:A→A) (𝓝 0) (𝓝 1):=by
    simpa [NormedSpace.exp_zero] using
      ((NormedSpace.exp_continuous : Continuous (NormedSpace.exp ℝ : A → A)).continuousAt (x:=(0:A))).tendsto
  have hNear:=hExp.eventually (actualMatrixGroupLog_near_one_memDirections H hH)
  filter_upwards [hNear,actualMatrixLogExp_eventually (A:=A)] with x hx hLog
  constructor
  · intro h
    simpa only [hLog] using hx h
  · intro h
    simpa using h (1:ℝ)

end
end HomogeneousRanders
