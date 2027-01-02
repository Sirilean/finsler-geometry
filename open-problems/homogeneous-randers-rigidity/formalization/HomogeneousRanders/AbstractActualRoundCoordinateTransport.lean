import HomogeneousRanders.AbstractActualBillerCoverInput
import HomogeneousRanders.AbstractActualEquivariantOrbitSection

/-! The genuinely upgraded round-sphere diffeomorphism has
invertible local coordinate derivatives. Its chart transitions
are actual chain-rule identities for the smooth atlas and
stereographic coordinates. These are the data for the
canonical pullback Finsler norm and curvature transport. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (D : AbstractRoundAtlasDiffeomorphism A)

theorem abstractRoundAtlasCoordinateDerivativeInjective
    (s : ℝ) (hs : s*s=1) (i : I) (q : Vec (Fin n))
    (hi : D.base.symm (actualStereoPointMap s hs q)∈(A.chart i).source) :
    Injective (fderiv ℝ (abstractRoundAtlasCoordinate A D.base.symm s hs i) q) := by
  have _originalT2 : T2Space M := inferInstance
  let f := abstractRoundAtlasCoordinate A D.base.symm s hs i
  let g := fun r=>actualStereoY s (D.base ((A.chart i).symm r)).val
  have hf := D.smoothInv s hs i q hi
  have hft : f q∈(A.chart i).target := (A.chart i).map_source hi
  have hgf : D.base ((A.chart i).symm (f q))=actualStereoPointMap s hs q := by
    unfold f abstractRoundAtlasCoordinate
    rw [Function.comp_apply,Function.comp_apply,(A.chart i).left_inv hi,D.base.apply_symm_apply]
  have hg := D.smooth i (f q) hft s (by rw [hgf];exact actualStereoXDomain s hs q) hs
  have hnear : ∀ᶠ r in nhds q,D.base.symm (actualStereoPointMap s hs r)∈(A.chart i).source :=
    (D.base.symm.continuous.continuousAt.comp (actualStereoPointMap_openEmbedding s hs).continuous.continuousAt).eventually
      ((A.chart i).open_source.mem_nhds hi)
  have he : (g∘f)=ᶠ[nhds q] id := by
    filter_upwards [hnear] with r hr
    change actualStereoY s (D.base ((A.chart i).symm (A.chart i
      (D.base.symm (actualStereoPointMap s hs r))))).val=r
    rw [(A.chart i).left_inv hr,D.base.apply_symm_apply]
    exact actualStereoLeftInverse s hs r
  have hd := ((hg.differentiableAt (by simp)).hasFDerivAt.comp q
    (hf.differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [he.fderiv_eq,fderiv_id] at hd
  intro a b hab
  have ha := congrArg (fun L : Vec (Fin n)→L[ℝ]Vec (Fin n)=>L a) hd
  have hb := congrArg (fun L : Vec (Fin n)→L[ℝ]Vec (Fin n)=>L b) hd
  change a = fderiv ℝ g (f q) (fderiv ℝ f q a) at ha
  change b = fderiv ℝ g (f q) (fderiv ℝ f q b) at hb
  change fderiv ℝ f q a = fderiv ℝ f q b at hab
  exact ha.trans ((congrArg (fderiv ℝ g (f q)) hab).trans hb.symm)

theorem abstractRoundAtlasCoordinateChange
    (s t : ℝ) (hs : s*s=1) (ht : t*t=1) (i j : I)
    (x : RoundSphereType n) (hxs : x.val∈actualStereoDomain s) (hxt : x.val∈actualStereoDomain t)
    (hi : D.base.symm x∈(A.chart i).source) (hj : D.base.symm x∈(A.chart j).source)
    (v : Vec (Fin (n+1))) (hv : Tangent x.val v) :
    let q := actualStereoY s x.val
    let r := actualStereoY t x.val
    let F := abstractRoundAtlasCoordinate A D.base.symm s hs i
    let H := abstractRoundAtlasCoordinate A D.base.symm t ht j
    fderiv ℝ H r (fderiv ℝ (actualStereoY t) x.val v)=
      fderiv ℝ (abstractChartTransition A i j) (F q)
        (fderiv ℝ F q (fderiv ℝ (actualStereoY s) x.val v)) := by
  have _originalT2 : T2Space M := inferInstance
  let q := actualStereoY s x.val
  let r := actualStereoY t x.val
  let F := abstractRoundAtlasCoordinate A D.base.symm s hs i
  let H := abstractRoundAtlasCoordinate A D.base.symm t ht j
  let S : Vec (Fin n) → Vec (Fin n) := actualStereoY t ∘ actualStereoX s
  let T := abstractChartTransition A i j
  have hxq : actualStereoPointMap s hs q=x := Subtype.ext (actualStereoRightInverse s hs x.val x.property hxs)
  have hxr : actualStereoPointMap t ht r=x := Subtype.ext (actualStereoRightInverse t ht x.val x.property hxt)
  have hXS : actualStereoX s q=x.val := congrArg Subtype.val hxq
  have hSq : S q=r := by change actualStereoY t (actualStereoPointMap s hs q).val=r;rw [hxq]
  have hFq : F q=A.chart i (D.base.symm x) := by unfold F abstractRoundAtlasCoordinate;rw [Function.comp_apply,Function.comp_apply,hxq]
  have hf := D.smoothInv s hs i q (hxq.symm ▸ hi)
  have hh := D.smoothInv t ht j r (hxr.symm ▸ hj)
  have hS : ContDiffAt ℝ ∞ S q := by
    exact (actualStereoYSmoothAt t (actualStereoX s q) (by rwa [hXS])).comp q
      (actualStereoXSmooth s).contDiffAt
  have hT := A.transitionSmooth i j (F q)
    (by rw [hFq];exact (A.chart i).map_source hi)
    (by rw [hFq,(A.chart i).left_inv hi];exact hj)
  have hNearT : ∀ᶠ z in nhds q,(actualStereoPointMap s hs z).val∈actualStereoDomain t :=
    ((actualStereoXSmooth s).continuous.continuousAt).eventually
      (by rw [hXS];exact (actualStereoDomainOpen t).mem_nhds hxt)
  have hNearI : ∀ᶠ z in nhds q,D.base.symm (actualStereoPointMap s hs z)∈(A.chart i).source :=
    (D.base.symm.continuous.continuousAt.comp (actualStereoPointMap_openEmbedding s hs).continuous.continuousAt).eventually
      (by simp only [Function.comp_apply, hxq]; exact (A.chart i).open_source.mem_nhds hi)
  have he : H∘S=ᶠ[nhds q] T∘F := by
    filter_upwards [hNearT,hNearI] with z hz hzi
    have hsame : actualStereoPointMap t ht (S z)=actualStereoPointMap s hs z :=
      Subtype.ext (actualStereoRightInverse t ht _ (actualStereoXUnit s hs z) hz)
    change A.chart j (D.base.symm (actualStereoPointMap t ht (S z)))=
      A.chart j ((A.chart i).symm (A.chart i (D.base.symm (actualStereoPointMap s hs z))))
    rw [hsame,(A.chart i).left_inv hzi]
  have hhS : ContDiffAt ℝ ∞ H (S q) := by rw [hSq]; exact hh
  have hD1 := ((hhS.differentiableAt (by simp)).hasFDerivAt.comp q
    (hS.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hD2 := ((hT.differentiableAt (by simp)).hasFDerivAt.comp q
    (hf.differentiableAt (by simp)).hasFDerivAt).fderiv
  change fderiv ℝ (T ∘ F) q = (fderiv ℝ T (F q)).comp (fderiv ℝ F q) at hD2
  rw [hSq,he.fderiv_eq,hD2] at hD1
  have hYS := actualStereoYSmoothAt t (actualStereoX s q) (by rwa [hXS])
  have hDS := ((hYS.differentiableAt (by simp)).hasFDerivAt.comp q
    ((actualStereoXSmooth s).differentiable (by simp) q).hasFDerivAt).fderiv
  rw [hXS] at hDS
  change fderiv ℝ S q = (fderiv ℝ (actualStereoY t) x.val).comp
    (fderiv ℝ (actualStereoX s) q) at hDS
  have hInv := actualStereoDifferentialRightInverse s hs q v (by rwa [hXS])
  rw [hXS] at hInv
  have h := congrArg (fun L : Vec (Fin n)→L[ℝ]Vec (Fin n)=>L (fderiv ℝ (actualStereoY s) x.val v)) hD1
  change fderiv ℝ H r (fderiv ℝ (actualStereoY t) x.val v) =
    fderiv ℝ T (F q) (fderiv ℝ F q (fderiv ℝ (actualStereoY s) x.val v))
  simpa only [ContinuousLinearMap.comp_apply,hDS,hInv] using h.symm

end
end HomogeneousRanders
