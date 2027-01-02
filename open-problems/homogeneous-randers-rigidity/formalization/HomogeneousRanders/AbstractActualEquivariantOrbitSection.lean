import HomogeneousRanders.AbstractActualEquivariantSmoothTransfer

/-! A genuine smooth full-rank standard orbit parameterization
gives a smooth germ of the inverse topological conjugacy.
The actual isometry action propagates that germ; equal-dimensional
Sard on the genuine manifold atlas supplies a regular point,
and the ordinary local inverse gives the forward smooth germ.
Neither an arbitrary topological action nor a topological sphere
homeomorphism is identified with a smooth one. -/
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

theorem abstractActualEquivariantOrbitInverseGerm
    (hEq : ∀ g x,(C ((σ g).base x)).val=ρ g (C x).val)
    (g : Vec (Fin n)→K) (x₀ : M) (a : Vec (Fin n)) (i : I)
    (s : ℝ) (hs : s*s=1)
    (hSource : ∀ᶠ r in nhds a,(σ (g r)).base x₀∈(A.chart i).source)
    (hTarget : ∀ᶠ r in nhds a,ρ (g r) (C x₀).val∈actualStereoDomain s)
    (hS : ContDiffAt ℝ ∞ (fun r=>A.chart i ((σ (g r)).base x₀)) a)
    (hT : ContDiffAt ℝ ∞ (fun r=>actualStereoY s (ρ (g r) (C x₀).val)) a)
    (hReg : Injective (fderiv ℝ (fun r=>actualStereoY s (ρ (g r) (C x₀).val)) a)) :
    ∃ q : Vec (Fin n),C.symm (actualStereoPointMap s hs q)∈(A.chart i).source ∧
      ContDiffAt ℝ ∞ (abstractRoundAtlasCoordinate A C.symm s hs i) q := by
  have _t2 : T2Space M := inferInstance
  let f := fun r=>actualStereoY s (ρ (g r) (C x₀).val)
  let b := fun r=>A.chart i ((σ (g r)).base x₀)
  let q := f a
  let L := fderiv ℝ f a
  let B := (LinearEquiv.ofBijective L.toLinearMap ⟨hReg,(LinearMap.injective_iff_surjective).mp hReg⟩).toContinuousLinearEquiv
  have hd : HasFDerivAt f (B : Vec (Fin n) →L[ℝ] Vec (Fin n)) a := (hT.differentiableAt (by simp)).hasFDerivAt
  let e := hT.toOpenPartialHomeomorph f hd (by simp)
  have he : (e:Vec (Fin n)→Vec (Fin n))=f := hT.toOpenPartialHomeomorph_coe hd (by simp)
  have ha : a∈e.source := hT.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hq : q∈e.target := by unfold q;rw [←he];exact e.map_source ha
  have hInv : ContDiffAt ℝ ∞ e.symm q := hT.to_localInverse hd (by simp)
  have h0 : e.symm q=a := by unfold q;rw [←he];exact e.left_inv ha
  have hNear : ∀ᶠ r in nhds q,r∈e.target ∧
      (σ (g (e.symm r))).base x₀∈(A.chart i).source ∧
      ρ (g (e.symm r)) (C x₀).val∈actualStereoDomain s := by
    filter_upwards [e.open_target.mem_nhds hq,
      hInv.continuousAt.eventually (by rw [h0];exact hSource),
      hInv.continuousAt.eventually (by rw [h0];exact hTarget)] with r hr hS hT
    exact ⟨hr,hS,hT⟩
  have heq : ∀ᶠ r in nhds q,C.symm (actualStereoPointMap s hs r)=(σ (g (e.symm r))).base x₀ := by
    filter_upwards [hNear] with r hr
    apply C.injective
    apply Subtype.ext
    rw [C.apply_symm_apply,hEq]
    have hh : actualStereoY s (ρ (g (e.symm r)) (C x₀).val)=r := by
      change f (e.symm r)=r
      rw [←he];exact e.right_inv hr.1
    have hunit : OnSphere (ρ (g (e.symm r)) (C x₀).val) := by
      rw [←hEq];exact (C ((σ (g (e.symm r))).base x₀)).property
    change actualStereoX s r=_
    exact (congrArg (actualStereoX s) hh.symm).trans (actualStereoRightInverse s hs _ hunit hr.2.2)
  have hGerm : ContDiffAt ℝ ∞ (abstractRoundAtlasCoordinate A C.symm s hs i) q := by
    have h := hS
    change ContDiffAt ℝ ∞ b a at h
    rw [←h0] at h
    exact (h.comp q hInv).congr_of_eventuallyEq (heq.mono (fun r hr=>congrArg (A.chart i) hr))
  refine ⟨q,?_,hGerm⟩
  rw [heq.self_of_nhds,h0]
  exact hSource.self_of_nhds

structure AbstractRoundAtlasDiffeomorphism where
  base : M≃ₜ RoundSphereType n
  smooth : AbstractAtlasToRoundSmooth A base
  smoothInv : AbstractRoundToAtlasSmooth A base.symm

theorem abstractActualEquivariantSmoothDiffeomorphismFromOrbitSection
    (hEq : ∀ g x,(C ((σ g).base x)).val=ρ g (C x).val)
    (hTrans : ∀ x y : M,∃ g,(σ g).base x=y)
    (g : Vec (Fin n)→K) (x₀ : M) (a : Vec (Fin n)) (i : I)
    (s : ℝ) (hs : s*s=1)
    (hSource : ∀ᶠ r in nhds a,(σ (g r)).base x₀∈(A.chart i).source)
    (hTarget : ∀ᶠ r in nhds a,ρ (g r) (C x₀).val∈actualStereoDomain s)
    (hS : ContDiffAt ℝ ∞ (fun r=>A.chart i ((σ (g r)).base x₀)) a)
    (hT : ContDiffAt ℝ ∞ (fun r=>actualStereoY s (ρ (g r) (C x₀).val)) a)
    (hReg : Injective (fderiv ℝ (fun r=>actualStereoY s (ρ (g r) (C x₀).val)) a)) :
    ∃ D : AbstractRoundAtlasDiffeomorphism A,D.base=C := by
  obtain ⟨q,hq,hGerm⟩ := abstractActualEquivariantOrbitInverseGerm A σ ρ C hEq g x₀ a i s hs hSource hTarget hS hT hReg
  have hInv := abstractActualRoundToAtlasSmoothTransfer A σ ρ C hEq hTrans s hs i q hq hGerm
  obtain ⟨t,ht,j,r,hr,hRegular⟩ := abstractRoundAtlasRegularPoint A C.symm hInv C.symm.surjective x₀
  have hF := abstractRoundAtlasRegularInverseLocal A C.symm hInv t ht j r hr hRegular
  let z := abstractRoundAtlasCoordinate A C.symm t ht j r
  have hz : z∈(A.chart j).target := (A.chart j).map_source hr
  have hDom : (C ((A.chart j).symm z)).val∈actualStereoDomain t := by
    unfold z abstractRoundAtlasCoordinate
    rw [Function.comp_apply,Function.comp_apply,(A.chart j).left_inv hr,C.apply_symm_apply]
    exact actualStereoXDomain t ht r
  have hSmooth : AbstractAtlasToRoundSmooth A C :=
    abstractActualAtlasToRoundSmoothTransfer A σ ρ C hEq hTrans j z hz t ht hDom hF
  exact ⟨⟨C,hSmooth,hInv⟩,rfl⟩

end
end HomogeneousRanders
