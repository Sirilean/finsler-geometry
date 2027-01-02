import HomogeneousRanders.AbstractActualCoverIsometryLift
import HomogeneousRanders.ActualSphereActionRegularLocalInverse

/-! Equal-dimensional Sard for a genuine smooth map from the
standard round sphere to an arbitrary smooth Finsler atlas.
The two explicit stereographic charts suffice to prove that a
surjection has a regular point. Once all chart derivatives are
regular, the actual topological inverse is smooth by ordinary
coordinate inverse functions. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)

def abstractRoundAtlasCoordinate (D : RoundSphereType n→M)
    (s : ℝ) (hs : s*s=1) (j : I) : Vec (Fin n)→Vec (Fin n) :=
  A.chart j ∘ D ∘ actualStereoPointMap s hs

def AbstractRoundToAtlasSmooth (D : RoundSphereType n→M) : Prop :=
  ∀ s : ℝ,∀ hs : s*s=1,∀ j q,D (actualStereoPointMap s hs q)∈(A.chart j).source→
    ContDiffAt ℝ ∞ (abstractRoundAtlasCoordinate A D s hs j) q

def AbstractAtlasToRoundSmooth (D : M→RoundSphereType n) : Prop :=
  ∀ j q,q∈(A.chart j).target→∀ s : ℝ,
    (D ((A.chart j).symm q)).val∈actualStereoDomain s→
    s*s=1→ContDiffAt ℝ ∞ (fun z=>actualStereoY s (D ((A.chart j).symm z)).val) q

theorem abstractRoundAtlasRegularPoint (D : RoundSphereType n→M)
    (hD : AbstractRoundToAtlasSmooth A D) (hSurj : Surjective D) (x₀ : M) :
    ∃ s : ℝ,∃ hs : s*s=1,∃ j q,D (actualStereoPointMap s hs q)∈(A.chart j).source ∧
      Injective (fderiv ℝ (abstractRoundAtlasCoordinate A D s hs j) q) := by
  have _t2 : T2Space M := inferInstance
  obtain ⟨j,hj⟩ := A.cover x₀
  by_contra hn
  let P := fun s : ℝ=>fun hs : s*s=1=>{q | D (actualStereoPointMap s hs q)∈(A.chart j).source}
  let μ : Measure (Vec (Fin n)) := volume
  have hnull : ∀ s : ℝ,∀ hs : s*s=1,
      μ (abstractRoundAtlasCoordinate A D s hs j '' P s hs)=0 := by
    intro s hs
    let f := abstractRoundAtlasCoordinate A D s hs j
    have hdet : ∀ q∈P s hs,(fderiv ℝ f q).det=0 := by
      intro q hq
      by_contra hd
      have hk : Injective (fderiv ℝ f q) := by
        apply LinearMap.ker_eq_bot.mp
        by_contra hc
        exact hd (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hc)
      exact hn ⟨s,hs,j,q,hq,hk⟩
    exact addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (fun q hq=>((hD s hs j q hq).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt) hdet
  have hCover : (A.chart j).target⊆
      (abstractRoundAtlasCoordinate A D 1 (by norm_num) j '' P 1 (by norm_num)) ∪
      (abstractRoundAtlasCoordinate A D (-1) (by norm_num) j '' P (-1) (by norm_num)) := by
    intro q hq
    obtain ⟨x,hx⟩ := hSurj ((A.chart j).symm q)
    obtain ⟨s,hs,hxs⟩ := actualStereoTwoCover x
    have hsCases : s=1∨s= -1 := by
      have h : (s-1)*(s+1)=0 := by nlinarith
      rcases mul_eq_zero.mp h with h|h
      · left;linarith
      · right;linarith
    let z := actualStereoY s x.val
    have hX : actualStereoPointMap s hs z=x :=
      Subtype.ext (actualStereoRightInverse s hs x.val x.property hxs)
    have hz : z∈P s hs := by
      change D (actualStereoPointMap s hs z)∈(A.chart j).source
      rw [hX,hx]
      exact (A.chart j).map_target hq
    have he : abstractRoundAtlasCoordinate A D s hs j z=q := by
      unfold abstractRoundAtlasCoordinate
      rw [Function.comp_apply,Function.comp_apply,hX,hx,(A.chart j).right_inv hq]
    rcases hsCases with rfl|rfl
    · exact Or.inl ⟨z,hz,he⟩
    · exact Or.inr ⟨z,hz,he⟩
  have hzero : μ (A.chart j).target=0 := by
    apply le_antisymm _ (zero_le _)
    calc
      μ (A.chart j).target≤μ (_ ∪ _):=measure_mono hCover
      _≤μ _+μ _:=measure_union_le _ _
      _=0:=by rw [hnull,hnull,add_zero]
  have hne : (A.chart j).target.Nonempty := ⟨A.chart j x₀,(A.chart j).map_source hj⟩
  exact (ne_of_gt ((A.chart j).open_target.measure_pos μ hne)) hzero

theorem abstractRoundAtlasRegularInverseLocal
    (D : RoundSphereType n ≃ₜ M) (hD : AbstractRoundToAtlasSmooth A D)
    (s : ℝ) (hs : s*s=1) (j : I) (q : Vec (Fin n))
    (hq : D (actualStereoPointMap s hs q)∈(A.chart j).source)
    (hReg : Injective (fderiv ℝ (abstractRoundAtlasCoordinate A D s hs j) q)) :
    ContDiffAt ℝ ∞ (fun r=>actualStereoY s (D.symm ((A.chart j).symm r)).val)
      (abstractRoundAtlasCoordinate A D s hs j q) := by
  have _t2 : T2Space M := inferInstance
  let f := abstractRoundAtlasCoordinate A D s hs j
  let x := actualStereoPointMap s hs q
  let L := fderiv ℝ f q
  let B : Vec (Fin n) ≃L[ℝ] Vec (Fin n) := (LinearEquiv.ofBijective L.toLinearMap ⟨hReg,(LinearMap.injective_iff_surjective).mp hReg⟩).toContinuousLinearEquiv
  have hf := hD s hs j q hq
  have hd : HasFDerivAt f (B : Vec (Fin n) →L[ℝ] Vec (Fin n)) q := (hf.differentiableAt (by simp)).hasFDerivAt
  let e := hf.toOpenPartialHomeomorph f hd (by simp)
  have he : (e:Vec (Fin n)→Vec (Fin n))=f := hf.toOpenPartialHomeomorph_coe hd (by simp)
  have hqs : q∈e.source := hf.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hInv : ContDiffAt ℝ ∞ e.symm (f q) := hf.to_localInverse hd (by simp)
  have hqt : f q∈e.target := by rw [←he];exact e.map_source hqs
  have hq' : f q∈(A.chart j).target := (A.chart j).map_source hq
  have hnear : ∀ᶠ r in nhds (f q),r∈e.target ∧ r∈(A.chart j).target ∧
      D (actualStereoPointMap s hs (e.symm r))∈(A.chart j).source := by
    have h0 : e.symm (f q)=q := by rw [←he];exact e.left_inv hqs
    have hc : ContinuousAt e.symm (f q) := hInv.continuousAt
    have hC := D.continuous.continuousAt.comp
      ((actualStereoPointMap_openEmbedding s hs).continuous.continuousAt.comp hc)
    have hmem : ∀ᶠ r in nhds (f q), D (actualStereoPointMap s hs (e.symm r)) ∈ (A.chart j).source := by
      have hsrc : (D ∘ actualStereoPointMap s hs ∘ e.symm) (f q) ∈ (A.chart j).source := by simp only [Function.comp_apply,h0];exact hq
      exact hC ((A.chart j).open_source.mem_nhds hsrc)
    filter_upwards [e.open_target.mem_nhds hqt,(A.chart j).open_target.mem_nhds hq',
      hmem] with r hr hrt hR
    exact ⟨hr,hrt,hR⟩
  apply hInv.congr_of_eventuallyEq
  filter_upwards [hnear] with r hr
  have er : f (e.symm r)=r := by rw [←he];exact e.right_inv hr.1
  have hEq : D (actualStereoPointMap s hs (e.symm r))=(A.chart j).symm r := by
    change A.chart j (D (actualStereoPointMap s hs (e.symm r)))=r at er
    exact ((A.chart j).left_inv hr.2.2).symm.trans (congrArg (A.chart j).symm er)
  rw [←hEq,D.symm_apply_apply]
  exact actualStereoLeftInverse s hs _

end
end HomogeneousRanders
