import HomogeneousRanders.AbstractActualScalarExponentialGlobal
import HomogeneousRanders.AbstractActualVariableExponentialInverse

/-! Genuine variable-base inverse chart before the actual scalar
common first conjugate time, with no constant curvature hypothesis. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))
  (i : I) (fallback : AbstractManifoldUnitState A)

theorem abstractActualScalarMovingBaseInverse
    (hn : 2≤n) (T : ℝ)
    (hAll : ∀ z : AbstractManifoldUnitState A,AbstractAtlasFirstConjugateAt A (fun r=>G.flow r z) T)
    (z : AbstractChartPhase n) (hz : z∈abstractChartSlit A i)
    (hr : A.norm i z.1 z.2<T) (j : I)
    (hj : abstractActualVariableExponential A G i fallback 1 z∈(A.chart j).source) :
    ∃ e : OpenPartialHomeomorph (AbstractChartPhase n) (AbstractChartPhase n),
      z∈e.source ∧ (e:AbstractChartPhase n→AbstractChartPhase n)=
        (fun w=>(w.1,A.chart j (abstractActualVariableExponential A G i fallback 1 w))) ∧
      ContDiffAt ℝ ∞ e.symm (e z) := by
  let E := abstractActualVariableExponential A G i fallback 1
  let f := fun w : AbstractChartPhase n=>(w.1,A.chart j (E w))
  obtain ⟨_,hE⟩ := abstractActualVariableExponentialSmooth A G i fallback 1 z hz j hj
  have hf : ContDiffAt ℝ ∞ f z := contDiffAt_fst.prodMk hE
  let D := fderiv ℝ f z
  let q : (A.chart i).target := ⟨z.1,hz.1⟩
  let u := Classical.choice (abstractGaugeUnitNonempty (by omega : 1≤n) (abstractAtlasGauge A i q))
  have hVert : ∀ v,(D (0,v)).2=
      fderiv ℝ ((A.chart j)∘abstractActualSignedExp A G i q u 1) z.2 v := by
    intro v
    let h := fun w : Vec (Fin n)=>(z.1,w)
    have hH : HasFDerivAt h (ContinuousLinearMap.inr ℝ (Vec (Fin n)) (Vec (Fin n))) z.2 := by fun_prop
    have hd := (hf.differentiableAt (by simp)).hasFDerivAt.comp z.2 hH
    have he : (fun w=>(f (h w)).2)=((A.chart j)∘abstractActualSignedExp A G i q u 1) := by
      funext w
      exact congrArg (A.chart j) (abstractActualVariableExponentialAgree A G i fallback q u 1 w)
    have h2 := (ContinuousLinearMap.snd ℝ (Vec (Fin n)) (Vec (Fin n))).hasFDerivAt.comp z.2 hd
    change HasFDerivAt (fun w=>(f (h w)).2) _ z.2 at h2
    rw [he] at h2
    exact congrArg (fun L : Vec (Fin n)→L[ℝ]Vec (Fin n)=>L v) h2.fderiv.symm
  have hFirst : ∀ w,(D w).1=w.1 := by
    intro w
    have hD := (ContinuousLinearMap.fst ℝ (Vec (Fin n)) (Vec (Fin n))).hasFDerivAt.comp z
      (hf.differentiableAt (by simp)).hasFDerivAt
    have he : (fun w=>(f w).1)=Prod.fst := rfl
    change HasFDerivAt (fun w=>(f w).1) _ z at hD
    rw [he] at hD
    exact congrArg (fun L : AbstractChartPhase n→L[ℝ]Vec (Fin n)=>L w)
      (hD.unique (show HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ (Vec (Fin n)) (Vec (Fin n))) z from (ContinuousLinearMap.fst ℝ (Vec (Fin n)) (Vec (Fin n))).hasFDerivAt))
  have hI : Injective D := by
    intro a b he
    let c := a-b
    have hc : D c=0 := by unfold c;rw [map_sub,he,sub_self]
    have hc1 : c.1=0 := by rw [←hFirst, hc];rfl
    have hc2 : (D (0,c.2)).2=0 := by rw [show (0,c.2)=c from Prod.ext hc1.symm rfl,hc];rfl
    rw [hVert] at hc2
    have hj' : abstractActualSignedExp A G i q u 1 z.2∈(A.chart j).source := by
      rw [←abstractActualVariableExponentialAgree A G i fallback q u 1 z.2]
      exact hj
    have hNC := (hAll (abstractActualRadialInitial A i q u z.2)).2.2
      (A.norm i z.1 z.2) (A.normPositive i z.1 z.2 hz.1 hz.2) hr
    have hInj := abstractActualNonconjugateRadialDerivativeInjective A G i q u z.2 hz.2 hNC j hj'
    have hc2' : c.2=0 := hInj (by rwa [map_zero])
    exact sub_eq_zero.mp (show c=0 from Prod.ext hc1 hc2')
  let B := (LinearEquiv.ofBijective D.toLinearMap ⟨hI,(LinearMap.injective_iff_surjective).mp hI⟩).toContinuousLinearEquiv
  have hd : HasFDerivAt f (B : AbstractChartPhase n →L[ℝ] AbstractChartPhase n) z := (hf.differentiableAt (by simp)).hasFDerivAt
  let e := hf.toOpenPartialHomeomorph f hd (by simp)
  have he : (e:AbstractChartPhase n→AbstractChartPhase n)=f := hf.toOpenPartialHomeomorph_coe hd (by simp)
  exact ⟨e,hf.mem_toOpenPartialHomeomorph_source hd (by simp),he,
    by rw [he];exact hf.to_localInverse hd (by simp)⟩

end
end HomogeneousRanders
