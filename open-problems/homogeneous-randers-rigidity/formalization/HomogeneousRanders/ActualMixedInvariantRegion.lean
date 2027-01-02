import HomogeneousRanders.ActualMixedConservation

/-! A genuine mixed initial momentum stays mixed for all time:
the normalized moment squared is locally constant on the strict
mixed region, and its initial level is closed and open. The
cotangent radius is then constant globally. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ContDiff

theorem locallyZeroDerivativeLevelGlobal (g : ℝ → ℝ) (hg : Continuous g)
    (hg0 : g 0<1) (hd : ∀ t, g t<1 → HasDerivAt g 0 t) :
    ∀ t, g t=g 0 := by
  let S := {t : ℝ | g t=g 0}
  have hc : IsClosed S := isClosed_eq hg continuous_const
  have ho : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have hlt : g t<1 := ht.trans_lt hg0
    obtain ⟨ε,hε,hnear⟩ := Metric.eventually_nhds_iff.mp
      (hg.continuousAt.eventually (gt_mem_nhds hlt))
    filter_upwards [Metric.ball_mem_nhds t hε] with r hr
    change dist r t<ε at hr
    have hrt : |r-t|<ε := by simpa [Real.dist_eq] using hr
    change g r=g 0
    by_cases h : t≤r
    · have H := zeroDerivativeOnInterval g t r h (fun s hs => hd s (hnear (by
        rw [Real.dist_eq,abs_lt]
        constructor <;> linarith [(abs_lt.mp hrt).1,(abs_lt.mp hrt).2,hs.1,hs.2])))
      exact H.symm.trans ht
    · have H := zeroDerivativeOnInterval g r t (le_of_not_ge h) (fun s hs => hd s (hnear (by
        rw [Real.dist_eq,abs_lt]
        constructor <;> linarith [(abs_lt.mp hrt).1,(abs_lt.mp hrt).2,hs.1,hs.2])))
      exact H.trans ht
  have he : S=Set.univ := IsClopen.eq_univ ⟨hc,ho⟩ ⟨0,rfl⟩
  intro t
  have ht : t∈S := by rw [he]; trivial
  exact ht

theorem normalizedMomentContinuousAlongGeodesic {k : ℕ} {n : ℕ}
    (F : SphereMetric (QIndex k)) (γ : ℝ → Vec (QIndex k))
    (hγ : UnitGeodesic n F γ) :
    Continuous (fun t => (roundLength (primalMomentum F (γ t) (deriv γ t)))⁻¹ •
      momentCoordinates (γ t) (primalMomentum F (γ t) (deriv γ t))) := by
  let P := fun r => primalMomentum F (γ r) (deriv γ r)
  let R := fun r => roundLength (P r)
  have hP := (actualPrimalMomentumAlongGeodesic F γ hγ).continuous
  have hR : Continuous R := roundLengthContinuous.comp hP
  have hne : ∀ t, R t≠0 := fun t => ne_of_gt (roundLengthPositive _
    (actualUnitMomentumNonzero F _ _ (hγ.2.1 t).1 (hγ.2.1 t).2.1 (hγ.2.1 t).2.2))
  have hM : Continuous (fun r => momentCoordinates (γ r) (P r)) := by
    have hg := hγ.1.continuous
    change Continuous P at hP
    apply continuous_pi
    intro i
    unfold momentCoordinates imagCoordinates qHerm qSum Q4.mul Q4.conj fromReal
    fin_cases i <;> norm_num <;> fun_prop
  exact (hR.inv₀ hne).smul hM

theorem actualMixedInvariantRegion {k : ℕ}
    (hk : 2≤k) (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (n : ℕ) (hAtlas : HasAtlas (ι:=QIndex k) n)
    (γ : ℝ → Vec (QIndex k)) (hγ : UnitGeodesic n F γ)
    (hinside : let p := primalMomentum F (γ 0) (deriv γ 0)
      dot ((roundLength p)⁻¹ • momentCoordinates (γ 0) p)
          ((roundLength p)⁻¹ • momentCoordinates (γ 0) p)<1) :
    let P := fun r => primalMomentum F (γ r) (deriv γ r)
    let R := fun r => roundLength (P r)
    let v := fun r => (R r)⁻¹ • momentCoordinates (γ r) (P r)
    (∀ t, dot (v t) (v t)=dot (v 0) (v 0)) ∧
      (∀ t, dot (v t) (v t)<1) ∧ (∀ t, R t=R 0) := by
  let P := fun r => primalMomentum F (γ r) (deriv γ r)
  let R := fun r => roundLength (P r)
  let v := fun r => (R r)⁻¹ • momentCoordinates (γ r) (P r)
  let g := fun r => dot (v r) (v r)
  have hgc : Continuous g := selfDotContinuous.comp (normalizedMomentContinuousAlongGeodesic F γ hγ)
  have hconst := locallyZeroDerivativeLevelGlobal g hgc hinside (fun t ht =>
    (actualMixedConservedRates hk F hF n hAtlas γ hγ t ht).2.2)
  have hm : ∀ t, g t<1 := fun t => (hconst t).trans_lt hinside
  refine ⟨hconst,hm,?_⟩
  intro t
  exact zeroDerivativeGlobal R (fun r => (actualMixedConservedRates hk F hF n hAtlas γ hγ r (hm r)).1) t 0

theorem momentCoordinatesRealScale {k : ℕ}
    (x p : Vec (QIndex k)) (a : ℝ) :
    momentCoordinates x (a • p)=a • momentCoordinates x p := by
  unfold momentCoordinates
  rw [qHermScaleRealRight,momentCoordinatesScale]

end
end HomogeneousRanders
