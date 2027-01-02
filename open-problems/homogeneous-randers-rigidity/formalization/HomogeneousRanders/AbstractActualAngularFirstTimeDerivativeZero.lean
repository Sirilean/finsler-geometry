import HomogeneousRanders.AbstractActualNormalNormalization

/-! The actual first conjugate time in the abstract manifold has
zero differential in each true angular direction, in dimension at
least three. The rank-one obstruction is applied to the actual
normalized two-plane family, not to a stipulated endpoint map. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))

set_option linter.unusedSectionVars false in
theorem abstractActualAngularFirstTimeDerivativeZero
    (hn : 3≤n) (hK : AbstractAtlasScalarFlag A)
    (i : I) (fallback : AbstractManifoldUnitState A) (q v a : Vec (Fin n))
    (hq : q∈(A.chart i).target) (hv : v≠0) (hunit : A.norm i q v=1)
    (ha : bilinear (gMatrix (abstractAtlasEnergy A i) q v) v a=0)
    (τ : AbstractChartPhase n→ℝ) (hτ : ContDiffAt ℝ 1 τ (q,v))
    (hroot : ∀ᶠ p in nhds (q,v),AbstractAtlasFirstConjugateAt A
      (fun t=>G.flow t (abstractActualVariableNormalizedState A i fallback p)) (τ p)) :
    fderiv ℝ τ (q,v) (0,a)=0 := by
  by_cases hzero : a=0
  · rw [hzero];exact map_zero _
  obtain ⟨b,hb,hind⟩ := abstractActualSecondNormalDirection A hn i q v a hq hv hzero ha
  let P := fun r : ℝ×ℝ=>(q,v+r.1 • a+r.2 • b)
  let N := abstractActualVariableNormalizedState A i fallback
  let c := N∘P
  let T := τ∘P
  have hP0 : P 0=(q,v) := by simp [P]
  have hP : ContDiff ℝ ∞ P := by unfold P;fun_prop
  have hslit0 : P 0∈abstractChartSlit A i := by rw [hP0];exact ⟨hq,hv⟩
  have hslit : ∀ᶠ r in nhds 0,P r∈abstractChartSlit A i :=
    hP.continuous.continuousAt.eventually ((abstractChartSlitOpen A i).mem_nhds hslit0)
  have hτ' : ContDiffAt ℝ 1 τ (P 0) := by rwa [hP0]
  have hT : ContDiffAt ℝ 1 T 0 := hτ'.comp 0 (hP.of_le (by simp : (1:WithTop ℕ∞)≤∞)).contDiffAt
  obtain ⟨W,hWo,hW0,hWτ⟩ := hτ'.contDiffOn' le_rfl (by simp)
  have hW : ∀ᶠ r in nhds 0,P r∈W := hP.continuous.continuousAt.eventually (hWo.mem_nhds hW0)
  have hroot' : ∀ᶠ r in nhds 0,AbstractAtlasFirstConjugateAt A (fun t=>G.flow t (c r)) (T r) := by
    have hh : ∀ᶠ p in nhds (P 0),AbstractAtlasFirstConjugateAt A (fun t=>G.flow t (N p)) (τ p) := by rwa [hP0]
    exact hP.continuous.continuousAt.eventually hh
  have hC0 : ContinuousAt c 0 := (abstractActualVariableNormalizedStateSmooth A i fallback (P 0) hslit0).1.comp hP.continuous.continuousAt
  have hi0 : abstractUnitStateBase A (c 0)∈(A.chart i).source := by
    change abstractUnitStateBase A (abstractActualVariableNormalizedState A i fallback (P 0))∈_
    rw [(abstractActualVariableNormalizedStateCoordinate A i fallback (P 0) hslit0).1]
    exact (A.chart i).map_target hslit0.1
  obtain ⟨j,hj⟩ := A.cover (abstractUnitStateBase A (G.flow (T 0) (c 0)))
  obtain ⟨H,hH,hEq⟩ := abstractActualJointTimeChartSmooth A G (T 0) (c 0) i j hi0 hj
  have hJnear : ∀ᶠ r in nhds 0,abstractUnitStateBase A (G.flow (T r) (c r))∈(A.chart j).source := by
    filter_upwards [(hC0.prodMk hT.continuousAt).eventually hEq] with r hr
    exact hr.1
  have hData : ∀ᶠ r in nhds (0:ℝ×ℝ),
      ContinuousAt c r ∧ abstractUnitStateBase A (c r)∈(A.chart i).source ∧
      ContDiffAt ℝ 1 (abstractStatePhaseCoordinates A i∘c) r ∧
      (∀ᶠ s in nhds r,abstractUnitStateBase A (c s)=abstractUnitStateBase A (c r)) ∧
      ContDiffAt ℝ 1 T r ∧ AbstractAtlasConjugateAt A (fun t=>G.flow t (c r)) (T r) ∧
      abstractUnitStateBase A (G.flow (T r) (c r))∈(A.chart j).source := by
    filter_upwards [hslit,hW,hroot',hJnear] with r hr hrW hrRoot hrJ
    obtain ⟨hC,hS⟩ := abstractActualVariableNormalizedStateSmooth A i fallback (P r) hr
    have hCi : abstractUnitStateBase A (c r)∈(A.chart i).source := by
      change abstractUnitStateBase A (abstractActualVariableNormalizedState A i fallback (P r))∈_
      rw [(abstractActualVariableNormalizedStateCoordinate A i fallback (P r) hr).1]
      exact (A.chart i).map_target hr.1
    have hB : ∀ᶠ s in nhds r,abstractUnitStateBase A (c s)=abstractUnitStateBase A (c r) := by
      filter_upwards [hP.continuous.continuousAt.eventually ((abstractChartSlitOpen A i).mem_nhds hr)] with s hs
      change abstractUnitStateBase A (abstractActualVariableNormalizedState A i fallback (P s))=
        abstractUnitStateBase A (abstractActualVariableNormalizedState A i fallback (P r))
      rw [(abstractActualVariableNormalizedStateCoordinate A i fallback (P s) hs).1,
        (abstractActualVariableNormalizedStateCoordinate A i fallback (P r) hr).1]
    refine ⟨hC.comp hP.continuous.continuousAt,hCi,(hS.comp r hP.contDiffAt).of_le (by simp),hB,?_,hrRoot.2.1,hrJ⟩
    have hWτ' : ContDiffOn ℝ 1 τ W :=
      hWτ.mono (fun x hx=>⟨by simp,hx⟩)
    exact (hWτ'.contDiffAt (hWo.mem_nhds hrW)).comp r (hP.of_le (by simp)).contDiffAt
  have hV : ∀ u : ℝ×ℝ,fderiv ℝ (abstractStateVelocity A i∘c) 0 u=u.1 • a+u.2 • b := by
    intro u
    let w := u.1 • a+u.2 • b
    have hw : bilinear (gMatrix (abstractAtlasEnergy A i) q v) v w=0 := by
      unfold w;rw [bilinearAddSecond,bilinearSmulSecondActual,bilinearSmulSecondActual,ha,hb,mul_zero,mul_zero,add_zero]
    have hD := abstractActualNormalNormalizationDerivative A i q v w hq hv hunit hw
    let l := fun s : ℝ=>s • u
    have hl : HasDerivAt l u 0 := by simpa using (hasDerivAt_id (0:ℝ)).smul_const u
    have hVS : DifferentiableAt ℝ (abstractStateVelocity A i∘c) 0 :=
      (contDiffAt_snd.comp 0 hData.self_of_nhds.2.2.1).differentiableAt_one
    have he : (fun s : ℝ=>(abstractStateVelocity A i∘c) (s • u))=ᶠ[nhds (0:ℝ)]
        (fun s=>(A.norm i q (v+s • w))⁻¹ • (v+s • w)) := by
      have hslitLine : ∀ᶠ s : ℝ in nhds 0,P (l s)∈abstractChartSlit A i :=
        hl.continuousAt.eventually (by simpa [l] using hslit)
      filter_upwards [hslitLine] with s hs
      have he := congrArg Prod.snd (abstractActualVariableNormalizedStateCoordinate A i fallback (P (s • u)) hs).2
      have hPline : P (s • u)=(q,v+s • w) := by
        apply Prod.ext
        · rfl
        · unfold P w;simp [Prod.smul_fst,Prod.smul_snd,smul_add,smul_smul,add_assoc]
      change abstractStateVelocity A i
        (abstractActualVariableNormalizedState A i fallback (P (s • u)))=
        (A.norm i q (v+s • w))⁻¹ • (v+s • w)
      rw [hPline] at he ⊢
      exact he
    have hl0 : l 0=0 := by simp [l]
    have hVS' : HasFDerivAt (abstractStateVelocity A i∘c) (fderiv ℝ (abstractStateVelocity A i∘c) 0) (l 0) := by
      rw [hl0];exact hVS.hasFDerivAt
    have hchain := hVS'.comp_hasDerivAt 0 hl
    have hD' := hD.congr_of_eventuallyEq he
    exact hchain.unique hD'
  have hInject : Function.Injective (fderiv ℝ (abstractStateVelocity A i∘c) 0) := by
    intro u w he
    apply hind
    simpa [hV u,hV w] using he
  have hz := abstractActualFirstTimeRankObstruction A G (by omega) hK c T i j 0 hT hData hInject
  have hline : HasDerivAt (fun s : ℝ=>s • ((1:ℝ),(0:ℝ))) (1,0) 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const ((1:ℝ),(0:ℝ))
  have hlineP : HasDerivAt (fun s : ℝ=>P (s • ((1:ℝ),(0:ℝ)))) (0,a) 0 := by
    have h := (hasDerivAt_const (0:ℝ) q).prodMk (affineHasDerivAt v a 0)
    simpa [P] using h
  have hTL : HasFDerivAt T (fderiv ℝ T 0) ((0:ℝ) • ((1:ℝ),(0:ℝ))) := by
    rw [zero_smul];exact hT.differentiableAt_one.hasFDerivAt
  have hτL : HasFDerivAt τ (fderiv ℝ τ (q,v)) (P ((0:ℝ) • ((1:ℝ),(0:ℝ)))) := by
    rw [zero_smul,hP0];exact hτ.differentiableAt_one.hasFDerivAt
  have hL1 := hTL.comp_hasDerivAt 0 hline
  have hL2 := hτL.comp_hasDerivAt 0 hlineP
  change HasDerivAt (fun s : ℝ=>τ (P (s • ((1:ℝ),(0:ℝ)))))
    (fderiv ℝ T 0 (1,0)) 0 at hL1
  change HasDerivAt (fun s : ℝ=>τ (P (s • ((1:ℝ),(0:ℝ)))))
    (fderiv ℝ τ (q,v) (0,a)) 0 at hL2
  exact (hL1.unique hL2).symm.trans hz

end
end HomogeneousRanders
