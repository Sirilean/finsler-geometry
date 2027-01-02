import HomogeneousRanders.AbstractRoundAtlasSmoothUpgrade

/-! A smooth chart germ of an equivariant topological
conjugacy propagates by actual smooth isometries and the actual
linear sphere action. This uses only genuine coordinate maps,
not smoothness of a topological sphere identification. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v z
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  {K : Type z} [Group K]
  (σ : K→AbstractAtlasIsometry A)
  (ρ : K→* (Vec (Fin (n+1))→L[ℝ]Vec (Fin (n+1))))
  (C : M≃ₜ RoundSphereType n)

theorem abstractActualRoundToAtlasSmoothTransfer
    (hEq : ∀ g x,(C ((σ g).base x)).val=ρ g (C x).val)
    (hTrans : ∀ x y : M,∃ g,(σ g).base x=y)
    (s₀ : ℝ) (hs₀ : s₀*s₀=1) (i₀ : I) (q₀ : Vec (Fin n))
    (h₀ : C.symm (actualStereoPointMap s₀ hs₀ q₀)∈(A.chart i₀).source)
    (hSmooth : ContDiffAt ℝ ∞ (abstractRoundAtlasCoordinate A C.symm s₀ hs₀ i₀) q₀) :
    AbstractRoundToAtlasSmooth A C.symm := by
  have _t2 : T2Space M := inferInstance
  intro s hs j q hj
  let x₀ := C.symm (actualStereoPointMap s₀ hs₀ q₀)
  let x := C.symm (actualStereoPointMap s hs q)
  obtain ⟨g,hg⟩ := hTrans x₀ x
  let a := fun z=>actualStereoY s₀ (ρ g⁻¹ (actualStereoX s z))
  have hρg : ρ g⁻¹ (ρ g (C x₀).val)=(C x₀).val := by
    rw [←ContinuousLinearMap.mul_apply,←map_mul,inv_mul_cancel,map_one];rfl
  have hEq0 : ρ g⁻¹ (actualStereoX s q)=actualStereoX s₀ q₀ := by
    have he := hEq g x₀
    rw [hg] at he
    simp only [x,x₀,C.apply_symm_apply] at he
    change (actualStereoX s q)=ρ g (actualStereoX s₀ q₀) at he
    rw [he]
    simpa [x₀] using hρg
  have ha0 : a q=q₀ := by
    unfold a
    rw [hEq0,actualStereoLeftInverse s₀ hs₀]
  have hAs : ρ g⁻¹ (actualStereoX s q)∈actualStereoDomain s₀ := by
    rw [hEq0];exact actualStereoXDomain s₀ hs₀ q₀
  have ha : ContDiffAt ℝ ∞ a q := by
    have hh := (actualStereoYSmoothAt s₀ _ hAs).comp q
      ((ρ g⁻¹).contDiff.contDiffAt.comp q (actualStereoXSmooth s).contDiffAt)
    exact hh
  let b := abstractRoundAtlasCoordinate A C.symm s₀ hs₀ i₀
  let d := abstractIsometryCoordinateMap A (σ g).base i₀ j
  have hb0 : b q₀=A.chart i₀ x₀ := rfl
  have hb : ContDiffAt ℝ ∞ (b∘a) q := by rw [←ha0] at hSmooth;exact hSmooth.comp q ha
  have hd : ContDiffAt ℝ ∞ d (b q₀) := by
    rw [hb0]
    apply (σ g).smoothF
    · exact (A.chart i₀).map_source h₀
    · rw [(A.chart i₀).left_inv h₀,hg];exact hj
  have hC : ContDiffAt ℝ ∞ (d∘b∘a) q := by
    rw [←ha0] at hd
    exact hd.comp q hb
  have hNear1 : ∀ᶠ z in nhds q,ρ g⁻¹ (actualStereoX s z)∈actualStereoDomain s₀ :=
    ((ρ g⁻¹).continuous.continuousAt.comp (actualStereoXSmooth s).continuous.continuousAt).eventually
      ((actualStereoDomainOpen s₀).mem_nhds hAs)
  have hNear2 : ∀ᶠ z in nhds q,C.symm (actualStereoPointMap s₀ hs₀ (a z))∈(A.chart i₀).source :=
    ((C.symm.continuous.continuousAt.comp ((actualStereoPointMap_openEmbedding s₀ hs₀).continuous.continuousAt.comp
      ha.continuousAt))).eventually (by simp only [Function.comp_apply];rw [ha0];exact (A.chart i₀).open_source.mem_nhds h₀)
  apply hC.congr_of_eventuallyEq
  filter_upwards [hNear1,hNear2] with z hz hz'
  have hZ : ρ g⁻¹ (actualStereoX s z) =
      (actualStereoPointMap s₀ hs₀ (a z)).val := by
    have hS : OnSphere (ρ g⁻¹ (actualStereoX s z)) := by
      let p := C.symm (actualStereoPointMap s hs z)
      have he := hEq g ((σ g).base.symm p)
      rw [(σ g).base.apply_symm_apply] at he
      have h := congrArg (ρ g⁻¹) he
      rw [←ContinuousLinearMap.mul_apply,←map_mul,inv_mul_cancel,map_one] at h
      simp only [p,C.apply_symm_apply] at h
      change ρ g⁻¹ (actualStereoX s z)=(C ((σ g).base.symm p)).val at h
      rw [h]
      exact (C ((σ g).base.symm p)).property
    exact (actualStereoRightInverse s₀ hs₀ _ hS hz).symm
  have heq : (σ g).base (C.symm (actualStereoPointMap s₀ hs₀ (a z)))=
      C.symm (actualStereoPointMap s hs z) := by
    apply C.injective
    apply Subtype.ext
    rw [hEq,C.apply_symm_apply,C.apply_symm_apply,←hZ,
      ←ContinuousLinearMap.mul_apply,←map_mul,mul_inv_cancel,map_one]
    rfl
  symm
  change A.chart j ((σ g).base ((A.chart i₀).symm
    (A.chart i₀ (C.symm (actualStereoPointMap s₀ hs₀ (a z))))))=
      A.chart j (C.symm (actualStereoPointMap s hs z))
  rw [(A.chart i₀).left_inv hz',heq]

theorem abstractActualAtlasToRoundSmoothTransfer
    (hEq : ∀ g x,(C ((σ g).base x)).val=ρ g (C x).val)
    (hTrans : ∀ x y : M,∃ g,(σ g).base x=y)
    (i₀ : I) (q₀ : Vec (Fin n)) (hq₀ : q₀∈(A.chart i₀).target)
    (s₀ : ℝ) (hs₀ : s₀*s₀=1)
    (hC₀ : (C ((A.chart i₀).symm q₀)).val∈actualStereoDomain s₀)
    (hSmooth : ContDiffAt ℝ ∞ (fun r=>actualStereoY s₀ (C ((A.chart i₀).symm r)).val) q₀) :
    AbstractAtlasToRoundSmooth A C := by
  intro j q hq s hsDomain hs
  let x₀ := (A.chart i₀).symm q₀
  let x := (A.chart j).symm q
  obtain ⟨g,hg⟩ := hTrans x₀ x
  let a := abstractIsometryCoordinateMap A (σ g).base.symm j i₀
  let b := fun r=>actualStereoY s₀ (C ((A.chart i₀).symm r)).val
  let d := fun r=>actualStereoY s (ρ g (actualStereoX s₀ r))
  have h0 : (σ g).base.symm x=x₀ := by rw [←hg,(σ g).base.symm_apply_apply]
  have ha0 : a q=q₀ := by
    unfold a abstractIsometryCoordinateMap
    rw [Function.comp_apply,Function.comp_apply,h0,(A.chart i₀).right_inv hq₀]
  have ha : ContDiffAt ℝ ∞ a q := (σ g).smoothInv j i₀ q hq
    (by rw [h0];exact (A.chart i₀).map_target hq₀)
  have hb : ContDiffAt ℝ ∞ (b∘a) q := by rw [←ha0] at hSmooth;exact hSmooth.comp q ha
  have hX : actualStereoX s₀ (b q₀)=(C x₀).val :=
    actualStereoRightInverse s₀ hs₀ _ (C x₀).property hC₀
  have hρ : ρ g (actualStereoX s₀ (b q₀))=(C x).val := by rw [hX,←hEq,hg]
  have hd : ContDiffAt ℝ ∞ d (b q₀) := by
    have hDom : ρ g (actualStereoX s₀ (b q₀))∈actualStereoDomain s := by rwa [hρ]
    have hh := (actualStereoYSmoothAt s _ hDom).comp (b q₀) ((ρ g).contDiff.contDiffAt.comp (b q₀) (actualStereoXSmooth s₀).contDiffAt)
    exact hh
  have hD : ContDiffAt ℝ ∞ (d∘b∘a) q := by rw [←ha0] at hd;exact hd.comp q hb
  have hnear := (abstractIsometryCoordinateNear A (σ g).base.symm j i₀ q hq
    (by rw [h0];exact (A.chart i₀).map_target hq₀))
  have hAc : ContinuousAt (fun r=>C ((A.chart i₀).symm (a r))) q := by
    have ht : a q∈(A.chart i₀).target := by rw [ha0];exact hq₀
    exact C.continuous.continuousAt.comp (((A.chart i₀).continuousOn_invFun _ ht).continuousAt
      ((A.chart i₀).open_target.mem_nhds ht) |>.comp ha.continuousAt)
  have hNear2 : ∀ᶠ r in nhds q,(C ((A.chart i₀).symm (a r))).val∈actualStereoDomain s₀ :=
    (continuous_subtype_val.continuousAt.comp hAc).eventually (by simp only [Function.comp_apply];rw [ha0];exact (actualStereoDomainOpen s₀).mem_nhds hC₀)
  apply hD.congr_of_eventuallyEq
  filter_upwards [hnear,hNear2] with r hr hr'
  symm
  change actualStereoY s (ρ g (actualStereoX s₀ (actualStereoY s₀ (C ((A.chart i₀).symm (a r))).val)))=
    actualStereoY s (C ((A.chart j).symm r)).val
  rw [actualStereoRightInverse s₀ hs₀ _ (C ((A.chart i₀).symm (a r))).property hr',←hEq]
  have hA : (A.chart i₀).symm (a r)=(σ g).base.symm ((A.chart j).symm r) :=
    (A.chart i₀).left_inv hr.2
  rw [hA,(σ g).base.apply_symm_apply]

end
end HomogeneousRanders
