import HomogeneousRanders.ActualSphereActionRelativeSubgroupDirection

/-! Relative exponential-product coordinates for a closed
subgroup. Choose a vector complement inside the genuine
compact group's Lie directions. The derivative of the
projected ambient logarithm of exp(m)exp(h) is the complement
addition isomorphism, so the ordinary inverse function theorem gives
a real local product chart. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff

def actualVectorComplementAddition {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (M N:Submodule ℝ V):M×N→L[ℝ]V:=M.subtypeL.coprod N.subtypeL

theorem actualVectorComplementAddition_bijective {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (M N:Submodule ℝ V) (hMN:IsCompl M N):Function.Bijective (actualVectorComplementAddition M N):=by
  constructor
  · intro x y h
    have he:x.1.val+x.2.val=y.1.val+y.2.val:=h
    have hdiff:x.1.val-y.1.val=y.2.val-x.2.val:=by
      calc
        x.1.val-y.1.val=(x.1.val+x.2.val)-(y.1.val+x.2.val):=by abel
        _=(y.1.val+y.2.val)-(y.1.val+x.2.val):=by rw [he]
        _=y.2.val-x.2.val:=by abel
    have hzero:x.1.val-y.1.val=0:=Submodule.disjoint_def.mp hMN.disjoint _
      (M.sub_mem x.1.property y.1.property)
      (by rw [hdiff];exact N.sub_mem y.2.property x.2.property)
    have h1:x.1=y.1:=Subtype.ext (sub_eq_zero.mp hzero)
    have h2:y.2=x.2:=Subtype.ext (sub_eq_zero.mp (hdiff.symm.trans hzero))
    exact Prod.ext h1 h2.symm
  · intro z
    have h:z∈M⊔N:=by rw [hMN.sup_eq_top];exact Submodule.mem_top
    obtain ⟨x,hx,y,hy,he⟩:=Submodule.mem_sup.mp h
    exact ⟨(⟨x,hx⟩,⟨y,hy⟩),he⟩

theorem actualMatrixGroupDirectionProjection_exists {G:Type*} [Group G]
    [TopologicalSpace G] [CompactSpace G] (D:ActualFiniteMatrixEmbedding G):
    ∃ P:D.A→L[ℝ]actualMatrixGroupDirections D,
      ∀ x:actualMatrixGroupDirections D,P x.val=x:=by
  let L:=actualMatrixGroupDirections D
  obtain ⟨N,hN⟩:=Submodule.exists_isCompl L
  let E: (L×N)≃L[ℝ]D.A:=(LinearEquiv.ofBijective (actualVectorComplementAddition L N).toLinearMap
    (actualVectorComplementAddition_bijective L N hN)).toContinuousLinearEquiv
  let P:D.A→L[ℝ]L:=(ContinuousLinearMap.fst ℝ L N).comp E.symm.toContinuousLinearMap
  refine ⟨P,?_⟩
  intro x
  have he:E (x,0)=x.val:=by simp [E,actualVectorComplementAddition]
  change (E.symm x.val).1=x
  rw [←he,E.symm_apply_apply]

variable {G:Type*} [Group G] [TopologicalSpace G] [CompactSpace G]

def actualRelativeExpProductLog (D:ActualFiniteMatrixEmbedding G)
    {M N:Submodule ℝ (actualMatrixGroupDirections D)}
    (P:D.A→L[ℝ]actualMatrixGroupDirections D) (p:M×N):actualMatrixGroupDirections D:=
  P (actualMatrixLogGerm (NormedSpace.exp ℝ p.1.val.val*NormedSpace.exp ℝ p.2.val.val))

theorem actualRelativeExpProductLog_zero (D:ActualFiniteMatrixEmbedding G)
    {M N:Submodule ℝ (actualMatrixGroupDirections D)}
    (P:D.A→L[ℝ]actualMatrixGroupDirections D):
    actualRelativeExpProductLog D P (0:M×N)=0:=by
  simp [actualRelativeExpProductLog,NormedSpace.exp_zero,actualMatrixLogGerm_one]

theorem actualRelativeExpProductLog_smoothAt (D:ActualFiniteMatrixEmbedding G)
    {M N:Submodule ℝ (actualMatrixGroupDirections D)}
    (P:D.A→L[ℝ]actualMatrixGroupDirections D):
    ContDiffAt ℝ ∞ (actualRelativeExpProductLog D (M:=M) (N:=N) P) 0:=by
  let L:=actualMatrixGroupDirections D
  have h1:ContDiff ℝ ∞ (fun p:M×N=>NormedSpace.exp ℝ p.1.val.val):=
    actualMatrixExp_smooth.comp (L.subtypeL.contDiff.comp (M.subtypeL.contDiff.comp contDiff_fst))
  have h2:ContDiff ℝ ∞ (fun p:M×N=>NormedSpace.exp ℝ p.2.val.val):=
    actualMatrixExp_smooth.comp (L.subtypeL.contDiff.comp (N.subtypeL.contDiff.comp contDiff_snd))
  have hL:ContDiffAt ℝ ∞ actualMatrixLogGerm
      (NormedSpace.exp ℝ ((0:M×N).1.val.val)*NormedSpace.exp ℝ ((0:M×N).2.val.val)):=
    by simpa [NormedSpace.exp_zero] using (actualMatrixLogGerm_smoothAt (A:=D.A))
  exact P.contDiff.contDiffAt.comp 0 (hL.comp 0 (h1.mul h2).contDiffAt)

theorem actualRelativeExpProductLog_derivative (D:ActualFiniteMatrixEmbedding G)
    {M N:Submodule ℝ (actualMatrixGroupDirections D)}
    (P:D.A→L[ℝ]actualMatrixGroupDirections D)
    (hP:∀ x:actualMatrixGroupDirections D,P x.val=x):
    HasFDerivAt (actualRelativeExpProductLog D (M:=M) (N:=N) P)
      (actualVectorComplementAddition M N) 0:=by
  let L:=actualMatrixGroupDirections D
  let A1:=L.subtypeL.comp (M.subtypeL.comp (ContinuousLinearMap.fst ℝ M N))
  let A2:=L.subtypeL.comp (N.subtypeL.comp (ContinuousLinearMap.snd ℝ M N))
  have h1:HasFDerivAt (fun p:M×N=>NormedSpace.exp ℝ p.1.val.val) A1 0:=by
    have h:HasFDerivAt (NormedSpace.exp ℝ:D.A→D.A) (ContinuousLinearMap.id ℝ D.A) 0:=
      hasFDerivAt_exp_zero
    simpa [A1] using h.comp (0:M×N) A1.hasFDerivAt
  have h2:HasFDerivAt (fun p:M×N=>NormedSpace.exp ℝ p.2.val.val) A2 0:=by
    have h:HasFDerivAt (NormedSpace.exp ℝ:D.A→D.A) (ContinuousLinearMap.id ℝ D.A) 0:=
      hasFDerivAt_exp_zero
    simpa [A2] using h.comp (0:M×N) A2.hasFDerivAt
  have hp:HasFDerivAt (fun p:M×N=>NormedSpace.exp ℝ p.1.val.val*NormedSpace.exp ℝ p.2.val.val)
      (A1+A2) 0:=by
    simpa [NormedSpace.exp_zero,add_comm] using h1.fun_mul' h2
  have hlog:HasFDerivAt (fun p:M×N=>actualMatrixLogGerm
    (NormedSpace.exp ℝ p.1.val.val*NormedSpace.exp ℝ p.2.val.val)) (A1+A2) 0:=by
    have hl : HasFDerivAt actualMatrixLogGerm (ContinuousLinearMap.id ℝ D.A)
        (NormedSpace.exp ℝ ((0:M×N).1.val.val)*NormedSpace.exp ℝ ((0:M×N).2.val.val)) := by
      simpa [NormedSpace.exp_zero] using (actualMatrixLogGerm_derivative (A:=D.A))
    exact hl.comp (0:M×N) hp
  have h:=P.hasFDerivAt.comp (0:M×N) hlog
  have he : P.comp (A1+A2) = actualVectorComplementAddition M N := by
    apply ContinuousLinearMap.ext
    intro p
    exact hP (p.1.val+p.2.val)
  rw [he] at h
  exact h

theorem actualRelativeExpProductLog_eventually_correct (D:ActualFiniteMatrixEmbedding G)
    {M N:Submodule ℝ (actualMatrixGroupDirections D)}
    (P:D.A→L[ℝ]actualMatrixGroupDirections D)
    (hP:∀ x:actualMatrixGroupDirections D,P x.val=x):
    ∀ᶠ p in 𝓝 (0:M×N),
      actualMatrixGroupExp D (actualRelativeExpProductLog D P p)=
        actualMatrixGroupExp D p.1.val*actualMatrixGroupExp D p.2.val:=by
  let F:=fun p:M×N=>NormedSpace.exp ℝ p.1.val.val*NormedSpace.exp ℝ p.2.val.val
  have hF:Continuous F:=(NormedSpace.exp_continuous.comp
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))).mul
    (NormedSpace.exp_continuous.comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
  have hFt:Tendsto F (𝓝 0) (𝓝 (1:D.A)):=by
    simpa [F,NormedSpace.exp_zero] using (hF.continuousAt (x:=(0:M×N))).tendsto
  have hMem:=hFt.eventually (actualMatrixGroupLog_near_one_memDirections D.φ.range
    (actualFiniteMatrixEmbedding_valueClosed D))
  have hInv:=hFt.eventually (actualMatrixExpLog_eventually (A:=D.A))
  filter_upwards [hMem,hInv] with p hp hInvp
  have hVal:F p=(D.φ (actualMatrixGroupExp D p.1.val*actualMatrixGroupExp D p.2.val)).val:=by
    simp [F,actualMatrixGroupExp_value]
  have hG:F p∈actualMatrixSubgroupValues D.φ.range:=by
    rw [hVal]
    exact ⟨⟨_,⟨_,rfl⟩⟩,rfl⟩
  let v:actualMatrixGroupDirections D:=⟨actualMatrixLogGerm (F p),hp hG⟩
  have hEq:actualRelativeExpProductLog D P p=v:=hP v
  apply D.injectiveφ
  apply Units.ext
  rw [hEq,actualMatrixGroupExp_value]
  exact hInvp.trans hVal

theorem actualRelativeExpProduct_localChart (D:ActualFiniteMatrixEmbedding G)
    (M N:Submodule ℝ (actualMatrixGroupDirections D)) (hMN:IsCompl M N):
    ∃ (e:OpenPartialHomeomorph (M×N) (actualMatrixGroupDirections D)) (U:Set (M×N)),
      0∈U ∧ IsOpen U ∧ U⊆e.source ∧ e 0=0 ∧
      ∀ p∈U,actualMatrixGroupExp D (e p)=
        actualMatrixGroupExp D p.1.val*actualMatrixGroupExp D p.2.val:=by
  obtain ⟨P,hP⟩:=actualMatrixGroupDirectionProjection_exists D
  let f:=actualRelativeExpProductLog D (M:=M) (N:=N) P
  let C:(M×N)≃L[ℝ]actualMatrixGroupDirections D:=(LinearEquiv.ofBijective
    (actualVectorComplementAddition M N).toLinearMap (actualVectorComplementAddition_bijective M N hMN)).toContinuousLinearEquiv
  have hf:ContDiffAt ℝ ∞ f 0:=actualRelativeExpProductLog_smoothAt D P
  have hd:HasFDerivAt f C.toContinuousLinearMap 0:=actualRelativeExpProductLog_derivative D (M:=M) (N:=N) P hP
  let e:=hf.toOpenPartialHomeomorph f hd (by simp)
  have he:(e:M×N→actualMatrixGroupDirections D)=f:=hf.toOpenPartialHomeomorph_coe hd (by simp)
  have h0:0∈e.source:=hf.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hEv:=actualRelativeExpProductLog_eventually_correct D (M:=M) (N:=N) P hP
  obtain ⟨V,hVsub,hVopen,hV0⟩:=mem_nhds_iff.mp hEv
  let U:=V∩e.source
  refine ⟨e,U,⟨hV0,h0⟩,hVopen.inter e.open_source,fun _ h=>h.2,?_,?_⟩
  · rw [he]; exact actualRelativeExpProductLog_zero D P
  · intro p hp
    rw [he]
    exact hVsub hp.1

end
end HomogeneousRanders
