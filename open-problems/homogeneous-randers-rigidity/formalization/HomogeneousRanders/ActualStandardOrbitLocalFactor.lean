import HomogeneousRanders.ActualStandardOrbitStabilizerExponential

/-! A genuine closed compact matrix group can be locally
factored by any complementary linear subspaces of its actual
Lie algebra. The third complementary ambient factor is
excluded by the proved closed-subgroup exponential chart.
This supplies the orbit-neighborhood statement required for
the actual local rank argument. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]

private theorem actualOrbitTripleExpDerivative
    {Q A : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (P K M : Q→L[ℝ]A) :
    HasFDerivAt (fun z : Q=>NormedSpace.exp ℝ (P z)*
      NormedSpace.exp ℝ (K z)*NormedSpace.exp ℝ (M z)) (P+K+M) 0 := by
  have hd (L : Q→L[ℝ]A) : HasFDerivAt (fun z : Q=>NormedSpace.exp ℝ (L z)) L 0 := by
    have he : HasFDerivAt (NormedSpace.exp ℝ : A→A) (1:A→L[ℝ]A) (L 0) := by
      rw [map_zero]
      exact hasFDerivAt_exp_zero
    have h := he.comp (0:Q) L.hasFDerivAt
    apply h.congr_fderiv
    ext z
    rfl
  have h := ((hd P).fun_mul' (hd K)).fun_mul' (hd M)
  apply h.congr_fderiv
  ext z
  simp [NormedSpace.exp_zero]
  abel

private theorem actualOrbitTripleExpChart
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]
    (L M : Submodule ℝ A) (P K : Submodule ℝ L)
    (hPK : IsCompl P K) (hM : IsCompl L M) :
    ∃ k : OpenPartialHomeomorph ((P×K)×M) A,
      (k : (P×K)×M→A)=(fun z=>
        NormedSpace.exp ℝ z.1.1.val.val*NormedSpace.exp ℝ z.1.2.val.val*
          NormedSpace.exp ℝ z.2.val) ∧ (0:(P×K)×M)∈k.source := by
  let Q := (P×K)×M
  let f := fun z : Q=>NormedSpace.exp ℝ z.1.1.val.val*
    NormedSpace.exp ℝ z.1.2.val.val*NormedSpace.exp ℝ z.2.val
  let B₁ : (P×K)≃L[ℝ]L := (Submodule.prodEquivOfIsCompl P K hPK).toContinuousLinearEquiv
  let B₂ : (L×M)≃L[ℝ]A := (Submodule.prodEquivOfIsCompl L M hM).toContinuousLinearEquiv
  let B : Q≃L[ℝ]A := (B₁.prodCongr (ContinuousLinearEquiv.refl ℝ M)).trans B₂
  let T₁ : Q→L[ℝ]A := L.subtypeL.comp (P.subtypeL.comp
    ((ContinuousLinearMap.fst ℝ P K).comp (ContinuousLinearMap.fst ℝ (P×K) M)))
  let T₂ : Q→L[ℝ]A := L.subtypeL.comp (K.subtypeL.comp
    ((ContinuousLinearMap.snd ℝ P K).comp (ContinuousLinearMap.fst ℝ (P×K) M)))
  let T₃ : Q→L[ℝ]A := M.subtypeL.comp (ContinuousLinearMap.snd ℝ (P×K) M)
  have hf : ContDiffAt ℝ ∞ f 0 := by
    have h₁ : ContDiff ℝ ∞ (fun z : Q=>NormedSpace.exp ℝ (T₁ z)) :=
      actualMatrixExp_smooth.comp T₁.contDiff
    have h₂ : ContDiff ℝ ∞ (fun z : Q=>NormedSpace.exp ℝ (T₂ z)) :=
      actualMatrixExp_smooth.comp T₂.contDiff
    have h₃ : ContDiff ℝ ∞ (fun z : Q=>NormedSpace.exp ℝ (T₃ z)) :=
      actualMatrixExp_smooth.comp T₃.contDiff
    exact ((h₁.mul h₂).mul h₃).contDiffAt
  have hD : HasFDerivAt f (B : Q→L[ℝ]A) 0 := by
    have h : HasFDerivAt f (T₁+T₂+T₃) 0 := actualOrbitTripleExpDerivative T₁ T₂ T₃
    apply h.congr_fderiv
    apply ContinuousLinearMap.ext
    intro z
    change z.1.1.val.val + z.1.2.val.val + z.2.val = B₂ (B₁ z.1,z.2)
    have hB₁ : B₁ z.1 = z.1.1.val+z.1.2.val := rfl
    calc
      z.1.1.val.val + z.1.2.val.val + z.2.val =
        (z.1.1.val+z.1.2.val).val + z.2.val := rfl
      _ = (B₁ z.1).val + z.2.val :=
        congrArg (fun p : L => p.val+z.2.val) hB₁.symm
      _ = B₂ (B₁ z.1,z.2) := rfl
  let k := hf.toOpenPartialHomeomorph f hD (by simp)
  have hk : (k:Q→A)=f := hf.toOpenPartialHomeomorph_coe hD (by simp)
  have hks : (0:Q)∈k.source := hf.mem_toOpenPartialHomeomorph_source hD (by simp)
  exact ⟨k,hk,hks⟩

theorem actualMatrixGroupLocalComplementFactor
    (D : ActualFiniteMatrixEmbedding G)
    (P K : Submodule ℝ (actualMatrixGroupDirections D)) (hPK : IsCompl P K)
    (U : Set P) (hU : U∈nhds 0) :
    ∃ W∈nhds (1:G),∀ g∈W,∃ u∈U,∃ v : K,
      g=actualMatrixGroupExp D u.val*actualMatrixGroupExp D v.val := by
  let L := actualMatrixGroupDirections D
  obtain ⟨M,hM⟩ := Submodule.exists_isCompl L
  obtain ⟨e,O,hO0,hOo,hOs,he,hInv,hSlice⟩ :=
    actualMatrixSubgroup_expProductChart_regular D.φ.range (actualFiniteMatrixEmbedding_valueClosed D) M hM
  let Q := (P×K)×M
  let f := fun z : Q=>NormedSpace.exp ℝ z.1.1.val.val*
    NormedSpace.exp ℝ z.1.2.val.val*NormedSpace.exp ℝ z.2.val
  obtain ⟨k,hk,hks⟩ := actualOrbitTripleExpChart L M P K hPK hM
  change (k:Q→D.A)=f at hk
  have hkt : (1:D.A)∈k.target := by
    have h := k.map_source hks
    rw [hk] at h
    simpa [f,NormedSpace.exp_zero] using h
  have hInvK : ContinuousAt k.symm (1:D.A) :=
    (k.continuousOn_invFun _ hkt).continuousAt (k.open_target.mem_nhds hkt)
  have h0 : k.symm (1:D.A)=0 := by
    have he0 : k 0=1 := by rw [hk];simp [f,NormedSpace.exp_zero]
    rw [←he0,k.left_inv hks]
  have hPmap : Continuous (fun z : Q=>z.1.1) :=
    continuous_fst.comp continuous_fst
  have hOmap : Continuous (fun z : Q=>((0:L),z.2)) :=
    continuous_const.prodMk continuous_snd
  have hPcont : ContinuousAt (fun z : D.A=>(k.symm z).1.1) 1 :=
    hPmap.continuousAt.comp hInvK
  have hOcont : ContinuousAt (fun z : D.A=>((0:L),(k.symm z).2)) 1 :=
    hOmap.continuousAt.comp hInvK
  have hPU : ∀ᶠ z : P in nhds ((k.symm 1).1.1),z∈U := by
    rw [h0]
    exact hU
  have hOO : ∀ᶠ z : L×M in nhds ((0:L),(k.symm 1).2),z∈O := by
    rw [h0]
    exact hOo.mem_nhds hO0
  have hNear : ∀ᶠ z : D.A in nhds 1,z∈k.target ∧
      (k.symm z).1.1∈U ∧ ((0:L),(k.symm z).2)∈O := by
    filter_upwards [k.open_target.mem_nhds hkt,hPcont.eventually hPU,
      hOcont.eventually hOO] with z hz hu hv
    exact ⟨hz,hu,hv⟩
  have hcont : ContinuousAt (fun g : G=>(D.φ g).val) 1 :=
    (Units.continuous_val.comp D.continuousφ).continuousAt
  have hNear' : ∀ᶠ z : D.A in nhds ((D.φ (1:G)).val),z∈k.target ∧
      (k.symm z).1.1∈U ∧ ((0:L),(k.symm z).2)∈O := by
    rw [map_one]
    exact hNear
  have hNearG : ∀ᶠ g : G in nhds 1,(D.φ g).val∈k.target ∧
      (k.symm (D.φ g).val).1.1∈U ∧ ((0:L),(k.symm (D.φ g).val).2)∈O :=
    hcont.eventually hNear'
  refine ⟨{g | (D.φ g).val∈k.target ∧ (k.symm (D.φ g).val).1.1∈U ∧
    ((0:L),(k.symm (D.φ g).val).2)∈O},hNearG,?_⟩
  intro g hg
  let z := k.symm (D.φ g).val
  let u := z.1.1
  let v := z.1.2
  let m := z.2
  have hProduct : f z=(D.φ g).val := by rw [←hk];exact k.right_inv hg.1
  have hExpM : NormedSpace.exp ℝ m.val∈actualMatrixSubgroupValues D.φ.range := by
    let a := actualMatrixGroupExp D u.val*actualMatrixGroupExp D v.val
    refine ⟨⟨D.φ (a⁻¹*g),⟨_,rfl⟩⟩,?_⟩
    have heA : (D.φ a).val=NormedSpace.exp ℝ u.val.val*NormedSpace.exp ℝ v.val.val := by
      change (D.φ (actualMatrixGroupExp D u.val*actualMatrixGroupExp D v.val)).val=_
      rw [map_mul]
      exact congrArg₂ (· * ·) (actualMatrixGroupExp_value D u.val)
        (actualMatrixGroupExp_value D v.val)
    change (D.φ (a⁻¹*g)).val = NormedSpace.exp ℝ m.val
    rw [map_mul,map_inv]
    change ((D.φ a)⁻¹).val * (D.φ g).val = NormedSpace.exp ℝ m.val
    rw [←hProduct]
    change ((D.φ a)⁻¹).val*(NormedSpace.exp ℝ u.val.val*NormedSpace.exp ℝ v.val.val*
      NormedSpace.exp ℝ m.val)=_
    have hInvA : ((D.φ a)⁻¹).val*(D.φ a).val=1 :=
      congrArg (fun b : D.Aˣ=>b.val) (inv_mul_cancel (D.φ a))
    rw [←heA,←mul_assoc,hInvA,one_mul]
  have hm : m=0 := by
    have h := (hSlice ((0:L),m) hg.2.2)
    apply h.mp
    rw [he]
    simpa [actualMatrixComplementExponential,NormedSpace.exp_zero] using hExpM
  refine ⟨u,hg.2.1,v,?_⟩
  apply D.injectiveφ
  apply Units.ext
  rw [←hProduct,map_mul]
  unfold f
  rw [show z.2=0 from hm,Submodule.coe_zero,NormedSpace.exp_zero,mul_one]
  exact (congrArg₂ (· * ·) (actualMatrixGroupExp_value D u.val)
    (actualMatrixGroupExp_value D v.val)).symm

end
end HomogeneousRanders
