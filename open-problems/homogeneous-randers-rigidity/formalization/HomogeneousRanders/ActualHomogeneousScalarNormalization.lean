import HomogeneousRanders.ActualNormalizedScalarHigherRank
import HomogeneousRanders.ActualArbitraryIsometryJacobi

/-! For a homogeneous scalar-flag metric in dimension at least three,
the actual positive first time is independent of every base point:
arbitrary metric isometries preserve the true Jacobi equation.
Rescale the original metric by pi/T and use the actual inverse time
rescaling to register every new unit geodesic, with no-return.
This is the original normalization, not an extra curvature premise. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set

theorem actualCommonFirstTimeAnyIndex {ι : Type*} [Fintype ι] {n : ℕ}
    (hn : 3≤n) (e : ι≃Fin (n+1)) (F : SphereMetric ι)
    (hflag : ScalarFlag n F) (x : Vec ι) (hx : OnSphere x) :
    ∃ T>0,∃ z : Vec ι,OnSphere z ∧ z≠x ∧
      ∀ γ,UnitGeodesic n F γ→γ 0=x→
        FirstConjugateAt n F γ T ∧ γ T=z ∧
        ∀ t,0<t→t≤T→γ t≠x := by
  let A := actualVecReindex e
  let G := actualReindexedMetric F e
  have hG := actualReindexScalarFlag F e hflag
  have hxA : OnSphere (A x) := by unfold OnSphere;rw [actualVecReindexDot];exact hx
  obtain ⟨T,z,hT,hz,hzn,_,hEnd⟩ := actualCommonFirstTimeGoal n hn G hG (A x) hxA
  refine ⟨T,hT,A.symm z,?_,?_,?_⟩
  · have h := actualVecReindexDot e (A.symm z) (A.symm z)
    rw [A.apply_symm_apply] at h
    exact h.symm.trans hz
  · intro h
    exact hzn (by simpa using congrArg A h)
  · intro γ hγ hγ0
    have hγ' := actualReindexUnitGeodesic F e γ hγ
    have h0 : (A ∘ γ) 0=A x := by simp [hγ0]
    obtain ⟨hFirst,he,hnr⟩ := hEnd (A ∘ γ) hγ' h0
    exact ⟨(actualReindexFirstConjugateIff F e γ hγ _).mpr hFirst,
      A.injective (by simpa using he),
      fun t ht htT he=>hnr t ht htT (congrArg A he)⟩

theorem actualHomogeneousScalarNormalization {ι : Type*} [Fintype ι] {n : ℕ}
    (hn : 3≤n) (e : ι≃Fin (n+1)) (F : SphereMetric ι)
    (hflag : ScalarFlag n F) (hH : Homogeneous F)
    (x : Vec ι) (hx : OnSphere x) :
    ∃ s : ℝ, ∃ hs : 0<s,∃ z : Vec ι,OnSphere z ∧ z≠x ∧
      let G := actualScaledSphereMetric F s hs
      ScalarFlag n G ∧
      (∀ γ,UnitGeodesic n G γ→FirstConjugateAt n G γ Real.pi) ∧
      (∀ γ,UnitGeodesic n G γ→γ 0=x→γ Real.pi=z ∧
        ∀ t,0<t→t≤Real.pi→γ t≠x) := by
  obtain ⟨T,hT,z,hz,hzn,hEnd⟩ := actualCommonFirstTimeAnyIndex hn e F hflag x hx
  have hAll : ∀ γ,UnitGeodesic n F γ→FirstConjugateAt n F γ T := by
    intro γ hγ
    obtain ⟨D,hD,hDx⟩ := hH (γ 0) x (hγ.2.1 0).1 hx
    have hδ := actualArbitraryIsometryUnitGeodesic F D hD γ hγ
    have h0 : (fun t=>D.f (γ t)) 0=x := hDx
    exact (actualArbitraryIsometryFirstConjugateIff F hflag.1 D hD γ hγ T).mp (hEnd _ hδ h0).1
  let s := Real.pi/T
  have hs : 0<s := div_pos Real.pi_pos hT
  let G := actualScaledSphereMetric F s hs
  have hG := actualScalarFlagMetricScale n F s hs hflag
  have hscale : s*T=Real.pi := by unfold s;field_simp [hT.ne']
  refine ⟨s,hs,z,hz,hzn,hG,?_,?_⟩
  · intro δ hδ
    let γ := fun t=>δ (s*t)
    have hγ := actualUnitGeodesicMetricTimeScale G s⁻¹ (inv_pos.mpr hs) δ hδ
    rw [actualMetricScaleInverse F s hs,inv_inv] at hγ
    have hFirst := hAll γ hγ
    have h := actualFirstConjugateMetricTimeScale F s hs γ hγ T hFirst
    rw [hscale] at h
    have he : (fun t=>γ (s⁻¹*t))=δ := by
      funext t
      unfold γ
      rw [←mul_assoc,mul_inv_cancel₀ hs.ne',one_mul]
    rwa [he] at h
  · intro δ hδ hδ0
    let γ := fun t=>δ (s*t)
    have hγ := actualUnitGeodesicMetricTimeScale G s⁻¹ (inv_pos.mpr hs) δ hδ
    rw [actualMetricScaleInverse F s hs,inv_inv] at hγ
    have hγ0 : γ 0=x := by simp [γ,hδ0]
    obtain ⟨_,hEnd',hNo⟩ := hEnd γ hγ hγ0
    refine ⟨by simpa [γ,hscale] using hEnd',?_⟩
    intro t ht htπ hret
    have ht' : 0<t/s := div_pos ht hs
    have hle : t/s≤T := (div_le_iff₀ hs).mpr (by rw [mul_comm T s,hscale];exact htπ)
    have h : γ (t/s)=x := by unfold γ;rw [show s*(t/s)=t by field_simp [hs.ne']];exact hret
    exact hNo (t/s) ht' hle h

theorem actualQuaternionicScalarSupport {k : ℕ} (hk : 1≤k)
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (hflag : ScalarFlag (4*k-1) F) :
    ∃ s>0,∃ w : Q4,Q4.Imaginary w ∧ Q4.sqNorm w<1 ∧
      ∀ x p,OnSphere x→Tangent x p→
        support F.F x p=s*(roundLength p+dot p (rightAct x w)) := by
  let m := 4*k-1
  have hm : 3≤m := by omega
  let e : QIndex k≃Fin (m+1) := Fintype.equivFinOfCardEq (by simp [QIndex,m];omega)
  let x := baseX hk
  have hx : OnSphere x := quaternionicBaseXUnit _
  obtain ⟨s,hs,z,hz,hzn,hG,hAll,hEnd⟩ :=
    actualHomogeneousScalarNormalization hm e F hflag (spInvariantHomogeneous F hF) x hx
  let G := actualScaledSphereMetric F s hs
  have hFG : SpInvariant G := by
    intro A hA x y hx hy
    change s*F.F (spAct A x) (spAct A y)=s*F.F x y
    rw [hF A hA x y hx hy]
  have hQ : QuaternionicConclusion G := by
    rcases eq_or_lt_of_le hk with h1|h2
    · subst k
      exact actualSU2RigidityFromNormalizedCommonEndpoint G hFG
        ⟨hG,hAll⟩ z hEnd
    · exact actualNormalizedScalarHigherRankRigidity (by omega) G hFG hG hAll
  obtain ⟨w,⟨hw,hwN,hW⟩,_⟩ := hQ
  refine ⟨s,hs,w,hw,hwN,?_⟩
  intro x p hx hp
  have h := hW x p hx hp
  rw [actualSupportMetricScale F s hs x p hx hp] at h
  have he := congrArg (fun r : ℝ=>s*r) h
  dsimp only at he
  rw [←mul_assoc,mul_inv_cancel₀ hs.ne',one_mul] at he
  exact he

end
end HomogeneousRanders
