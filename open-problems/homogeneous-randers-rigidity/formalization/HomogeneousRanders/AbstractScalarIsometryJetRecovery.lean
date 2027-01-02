import HomogeneousRanders.AbstractActualScalarMovingBaseInverse

/-! Continuous families of genuine Finsler isometries have
continuous actual first-jet evaluations in the scalar-flag common first-time
simply connected manifold. Recover a nonzero tangent by
the smooth moving-base exponential inverse from an actual
point image. Global injectivity before the actual common time identifies this
with the true isometry derivative. No differentiability
of the topological group parameter is imposed. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v k
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [SimplyConnectedSpace M]
  {I : Type v} (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))
  {K : Type k} [TopologicalSpace K] (σ : K→AbstractAtlasIsometry A)

-- Keep the explicitly supplied positive-time premise in the original interface.
set_option linter.unusedVariables false in
theorem abstractScalarIsometryJetEvaluationSmallContinuous
    (hn : 3≤n) (hK : AbstractAtlasScalarFlag A)
    (τTime : ℝ) (hτPos : 0<τTime)
    (hτAll : ∀ z : AbstractManifoldUnitState A,AbstractAtlasFirstConjugateAt A (fun r=>G.flow r z) τTime)
    (hAct : Continuous (fun z : K×M=>(σ z.1).base z.2))
    (a : K) (i j : I) (q : (A.chart i).target)
    (hja : (σ a).base ((A.chart i).symm q.val)∈(A.chart j).source)
    (w : Vec (Fin n)) (hw : w≠0) (hr : A.norm i q.val w<τTime) :
    ContinuousAt (fun g=>fderiv ℝ (abstractIsometryCoordinateMap A (σ g).base i j) q.val w) a := by
  let x := (A.chart i).symm q.val
  let N := abstractAtlasGauge A i q
  let u := Classical.choice (abstractGaugeUnitNonempty (by omega : 1≤n) N)
  let y := abstractActualSignedExp A G i q u 1 w
  let P := fun g : K=>A.chart j ((σ g).base x)
  let L := fun g : K=>fderiv ℝ (abstractIsometryCoordinateMap A (σ g).base i j) q.val
  let V := fun g : K=>L g w
  let p : (A.chart j).target := ⟨P a,(A.chart j).map_source hja⟩
  let z : AbstractChartPhase n := (p.val,V a)
  let fallback := abstractChartUnitState A i q u
  let E := abstractActualVariableExponential A G j fallback 1
  let R := abstractAtlasGauge A j p
  let v := Classical.choice (abstractGaugeUnitNonempty (by omega : 1≤n) R)
  have hVa : V a≠0 := fun h=>hw (abstractIsometryCoordinateDerivativeInjective A (σ a) i j q.val q.property hja
    (by rwa [map_zero]))
  have hz : z∈abstractChartSlit A j := ⟨p.property,hVa⟩
  have hnrm : A.norm j z.1 z.2=A.norm i q.val w := (σ a).normPreserving i j q.val w q.property hja
  have hEa : E z=(σ a).base y := by
    change abstractActualVariableExponential A G j fallback 1 (p.val,V a) = (σ a).base y
    rw [abstractActualVariableExponentialAgree A G j fallback p v 1 (V a)]
    exact (abstractActualIsometryExponentialEquivariant A G (σ a) i j q hja u p rfl v 1 w).symm
  obtain ⟨k,hkₐ⟩ := A.cover ((σ a).base y)
  have hk : E z∈(A.chart k).source := by rwa [hEa]
  obtain ⟨e,heSrc,he,hInv⟩ := abstractActualScalarMovingBaseInverse A G j fallback (by omega) τTime hτAll z hz
    (hnrm ▸ hr) k hk
  let data := fun g : K=>(P g,A.chart k ((σ g).base y))
  have ha : data a=e z := by rw [he];exact Prod.ext rfl (congrArg (A.chart k) hEa).symm
  have hX : ContinuousAt (fun g : K=>(σ g).base x) a :=
    hAct.continuousAt.comp (continuous_id.prodMk continuous_const).continuousAt
  have hY : ContinuousAt (fun g : K=>(σ g).base y) a :=
    hAct.continuousAt.comp (continuous_id.prodMk continuous_const).continuousAt
  have hChartJ : ContinuousAt (A.chart j : M → Vec (Fin n)) ((σ a).base x) :=
    ((A.chart j).continuousOn_toFun _ hja).continuousAt ((A.chart j).open_source.mem_nhds hja)
  have hChartK : ContinuousAt (A.chart k : M → Vec (Fin n)) ((σ a).base y) :=
    ((A.chart k).continuousOn_toFun _ hkₐ).continuousAt ((A.chart k).open_source.mem_nhds hkₐ)
  have hPCont : ContinuousAt P a :=
    ContinuousAt.comp (f:=fun g : K=>(σ g).base x) (g:=A.chart j) hChartJ hX
  have hYCont : ContinuousAt (fun g : K=>A.chart k ((σ g).base y)) a :=
    ContinuousAt.comp (f:=fun g : K=>(σ g).base y) (g:=A.chart k) hChartK hY
  have hdata : ContinuousAt data a := hPCont.prodMk hYCont
  let Z := fun g : K=>e.symm (data g)
  have hZ0 : Z a=z := by unfold Z;rw [ha,e.left_inv heSrc]
  have hInvCont : ContinuousAt (e.symm : AbstractChartPhase n → AbstractChartPhase n) (data a) := by
    rw [ha]
    exact hInv.continuousAt
  have hZ : ContinuousAt Z a :=
    ContinuousAt.comp (f:=data) (g:=e.symm) hInvCont hdata
  have hnearE : ∀ᶠ g in nhds a,E (Z g)∈(A.chart k).source := by
    have hEc : ContinuousAt E z :=
      (abstractActualVariableExponentialSmooth A G j fallback 1 z hz k hk).1
    rw [←hZ0] at hEc
    have hEZ : ContinuousAt (fun g : K => E (Z g)) a :=
      ContinuousAt.comp (f:=Z) (g:=E) hEc hZ
    have hmem : (A.chart k).source ∈ nhds (E (Z a)) := by
      rw [hZ0]
      exact (A.chart k).open_source.mem_nhds hk
    exact hEZ.eventually hmem
  have hNearZ : ∀ᶠ g in nhds a,Z g∈abstractChartSlit A j ∧ A.norm j (Z g).1 (Z g).2<τTime := by
    have hNorm : ContinuousAt (fun r : AbstractChartPhase n=>A.norm j r.1 r.2) z :=
      (A.normSlitSmooth j z.1 z.2 hz.1 hz.2).continuousAt
    rw [←hZ0] at hNorm
    have hNZ : ContinuousAt (fun g : K => A.norm j (Z g).1 (Z g).2) a :=
      ContinuousAt.comp (f:=Z) (g:=fun r : AbstractChartPhase n=>A.norm j r.1 r.2) hNorm hZ
    have hmem : Iio τTime ∈ nhds (A.norm j (Z a).1 (Z a).2) := by
      rw [hZ0,hnrm]
      exact Iio_mem_nhds hr
    have hslit : abstractChartSlit A j ∈ nhds (Z a) := by
      rw [hZ0]
      exact (abstractChartSlitOpen A j).mem_nhds hz
    filter_upwards [hZ.eventually hslit,hNZ.eventually hmem] with g hg hr'
    exact ⟨hg,hr'⟩
  have hNear : ∀ᶠ g in nhds a,V g=(Z g).2 := by
    filter_upwards [hdata.eventually (by rw [ha];exact e.open_target.mem_nhds (e.map_source heSrc)),
      hX.eventually ((A.chart j).open_source.mem_nhds hja),
      hY.eventually ((A.chart k).open_source.mem_nhds hkₐ),hNearZ,hnearE] with g hg hx hy hz' he'
    have hEq : e (Z g)=data g := e.right_inv hg
    rw [he] at hEq
    have hP : (Z g).1=P g := congrArg Prod.fst hEq
    have hEndpoint : E (Z g)=(σ g).base y :=
      (A.chart k).injOn he' hy (congrArg Prod.snd hEq)
    let p' : (A.chart j).target := ⟨P g,(A.chart j).map_source hx⟩
    let R' := abstractAtlasGauge A j p'
    let v' := Classical.choice (abstractGaugeUnitNonempty (by omega : 1≤n) R')
    have hRad1 : R'.N (V g)<τTime := by
      change A.norm j (abstractIsometryCoordinateMap A (σ g).base i j q.val)
        (fderiv ℝ (abstractIsometryCoordinateMap A (σ g).base i j) q.val w)<τTime
      rw [(σ g).normPreserving i j q.val w q.property hx]
      exact hr
    have hRad2 : R'.N (Z g).2<τTime := by
      change A.norm j (P g) (Z g).2<τTime
      rw [←hP]
      exact hz'.2
    have h1 : (σ g).base y=abstractActualSignedExp A G j p' v' 1 (V g) :=
      abstractActualIsometryExponentialEquivariant A G (σ g) i j q hx u p' rfl v' 1 w
    have h2 : abstractActualSignedExp A G j p' v' 1 (Z g).2=E (Z g) := by
      rw [←abstractActualVariableExponentialAgree A G j fallback p' v' 1 (Z g).2]
      have hpPair : (p'.val,(Z g).2) = Z g := Prod.ext hP.symm rfl
      exact congrArg E hpPair
    exact (abstractActualCompleteScalarExpInjectiveSurjective A G j p' v' hn hK τTime
      (hτAll (abstractChartUnitState A j p' v'))).1 hRad1 hRad2
      (h1.symm.trans (h2.trans hEndpoint).symm)
  have hSnd : ContinuousAt (fun z : AbstractChartPhase n=>z.2) (Z a) :=
    continuous_snd.continuousAt
  exact (ContinuousAt.comp (f:=Z) (g:=fun z : AbstractChartPhase n=>z.2) hSnd hZ).congr_of_eventuallyEq hNear

theorem abstractScalarIsometryJetEvaluationContinuous
    (hn : 3≤n) (hK : AbstractAtlasScalarFlag A)
    (τTime : ℝ) (hτPos : 0<τTime)
    (hτAll : ∀ z : AbstractManifoldUnitState A,AbstractAtlasFirstConjugateAt A (fun r=>G.flow r z) τTime)
    (hAct : Continuous (fun z : K×M=>(σ z.1).base z.2))
    (a : K) (i j : I) (q : (A.chart i).target)
    (hja : (σ a).base ((A.chart i).symm q.val)∈(A.chart j).source)
    (w : Vec (Fin n)) :
    ContinuousAt (fun g=>fderiv ℝ (abstractIsometryCoordinateMap A (σ g).base i j) q.val w) a := by
  by_cases hw : w=0
  · subst w
    simpa only [map_zero] using (continuousAt_const : ContinuousAt (fun _ : K=>(0:Vec (Fin n))) a)
  · let c := τTime/(2*A.norm i q.val w)
    have hN : 0 < A.norm i q.val w := A.normPositive i q.val w q.property hw
    have hc : 0<c := div_pos hτPos (mul_pos (by norm_num) hN)
    have hsmall : A.norm i q.val (c • w)<τTime := by
      rw [A.normHomogeneous i q.val w c q.property hc]
      have heq : c * A.norm i q.val w = τTime / 2 := by
        dsimp [c]
        rw [div_mul_eq_mul_div₀,mul_div_mul_right _ _ hN.ne']
      rw [heq]
      linarith
    have h := abstractScalarIsometryJetEvaluationSmallContinuous A G σ hn hK τTime hτPos hτAll hAct a i j q hja
      (c • w) (smul_ne_zero hc.ne' hw) hsmall
    have he : (fun g=>c⁻¹ • fderiv ℝ (abstractIsometryCoordinateMap A (σ g).base i j) q.val (c • w))=
        (fun g=>fderiv ℝ (abstractIsometryCoordinateMap A (σ g).base i j) q.val w) := by
      funext g
      rw [map_smul,smul_smul,inv_mul_cancel₀ hc.ne',one_smul]
    rw [←he]
    exact continuousAt_const.smul h

end
end HomogeneousRanders
