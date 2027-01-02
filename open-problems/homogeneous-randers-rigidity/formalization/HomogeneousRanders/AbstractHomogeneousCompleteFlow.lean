import HomogeneousRanders.AbstractUniformFlowGlobal

/-! A homogeneous local autonomous geodesic system is two-sided
complete. The global flow satisfies the original local equation
near every real time; the compact unit fibre and actual symmetry
transport, not global completeness, provide its starting interval. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Topology
variable {S : Type*} [TopologicalSpace S]

structure AbstractActualCompleteFlow (Geo : ℝ→(ℝ→S)→Prop) where
  flow : ℝ→S→S
  initial : ∀ z,flow 0 z=z
  groupLaw : ∀ s t z,flow (s+t) z=flow s (flow t z)
  radius : ℝ
  positive : 0<radius
  actualAtEveryTime : ∀ t z,Geo radius (fun s=>flow (t+s) z)

omit [TopologicalSpace S] in
/-- The local congruence property refers only to the actual local
coordinate equation on its open time interval. Each time slice of
the extended flow is a genuine previously constructed local curve. -/
theorem abstractUniformLocalFlowActualComplete [TopologicalSpace S]
    (Geo : ℝ→(ℝ→S)→Prop) (P : ActualUniformLocalFlow S)
    (hGeo : ∀ z,Geo P.ε (fun s=>P.flow s z))
    (hCongr : ∀ d c e,EqOn c e (Ioo (-d) d)→Geo d c→Geo d e) :
    Nonempty (AbstractActualCompleteFlow Geo) := by
  let G := abstractUniformGlobalFlow P
  have hG : ∀ t z,Geo P.ε (fun s=>G (t+s) z) := by
    intro t z
    apply hCongr P.ε (fun s=>P.flow s (G t z)) _ _ (hGeo (G t z))
    intro s hs
    have hshort : |s|<P.ε := abs_lt.mpr hs
    change P.flow s (G t z)=G (t+s) z
    unfold G
    rw [add_comm t s,abstractUniformGlobalFlowAdd P,
      abstractUniformGlobalFlowShort P s hshort]
  exact ⟨⟨G,abstractUniformGlobalFlowZero P,abstractUniformGlobalFlowAdd P,P.ε,P.positive,hG⟩⟩

theorem abstractHomogeneousTwoSidedComplete
    (K : Set S) (hK : IsCompact K) (Geo : ℝ→(ℝ→S)→Prop)
    (hRestrict : ∀ d e c,0<e→e≤d→Geo d c→Geo e c)
    (hLocal : ∀ x∈K,∃ U : Set S,IsOpen U ∧ x∈U ∧
      ∃ d : ℝ,0<d ∧ ∀ y∈U,∃ c : ℝ→S,c 0=y ∧ Geo d c)
    (hTransport : ∀ y : S,∃ x∈K,∃ A : S≃S,A x=y ∧
      ∀ d c,Geo d c→Geo d (A ∘ c))
    (hTranslate : ∀ d r s c,0<r→|s|+r≤d→Geo d c→Geo r (fun t=>c (s+t)))
    (hUnique : ∀ d c e,0<d→Geo d c→Geo d e→c 0=e 0→
      EqOn c e (Ioo (-d) d))
    (hCongr : ∀ d c e,EqOn c e (Ioo (-d) d)→Geo d c→Geo d e) :
    Nonempty (AbstractActualCompleteFlow Geo) := by
  obtain ⟨δ,hδ,hsol⟩ := abstractHomogeneousUniformLocalTime K hK Geo hRestrict hLocal hTransport
  obtain ⟨P,hP,hGeo⟩ := abstractActualUniformLocalFlow Geo δ hδ hsol hTranslate hUnique
  have hR : P.ε≤δ := by rw [hP];linarith
  exact abstractUniformLocalFlowActualComplete Geo P (fun z=>hRestrict δ P.ε _ P.positive hR (hGeo z)) hCongr

end
end HomogeneousRanders
