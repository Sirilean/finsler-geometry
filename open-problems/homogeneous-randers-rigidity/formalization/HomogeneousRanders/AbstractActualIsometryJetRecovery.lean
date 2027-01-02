import HomogeneousRanders.AbstractActualVariableExponentialInverse

/-! Continuous families of genuine Finsler isometries have
continuous actual first-jet evaluations in the constant-flag
simply connected manifold. Recover a nonzero tangent by
the smooth moving-base exponential inverse from an actual
point image. Global injectivity before pi identifies this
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

include G in
theorem abstractActualIsometryJetEvaluationSmallContinuous
    (hn : 2≤n) (hK : AbstractAtlasConstantFlag A 1)
    (hAct : Continuous (fun z : K×M=>(σ z.1).base z.2))
    (a : K) (i j : I) (q : (A.chart i).target)
    (hja : (σ a).base ((A.chart i).symm q.val)∈(A.chart j).source)
    (w : Vec (Fin n)) (hw : w≠0) (hr : A.norm i q.val w<Real.pi) :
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
    unfold E z
    rw [abstractActualVariableExponentialAgree A G j fallback p v 1 (V a)]
    exact (abstractActualIsometryExponentialEquivariant A G (σ a) i j q hja u p rfl v 1 w).symm
  obtain ⟨k,hkₐ⟩ := A.cover ((σ a).base y)
  have hk : E z∈(A.chart k).source := by rwa [hEa]
  obtain ⟨e,heSrc,he,hInv⟩ := abstractActualMovingBaseInverse A G j fallback hn hK z hz
    (by rw [hnrm];exact hr) k hk
  let data := fun g : K=>(P g,A.chart k ((σ g).base y))
  have ha : data a=e z := by rw [he];exact Prod.ext rfl (congrArg (A.chart k) hEa).symm
  have hX : ContinuousAt (fun g : K=>(σ g).base x) a :=
    hAct.continuousAt.comp (continuous_id.prodMk continuous_const).continuousAt
  have hY : ContinuousAt (fun g : K=>(σ g).base y) a :=
    hAct.continuousAt.comp (continuous_id.prodMk continuous_const).continuousAt
  have hdata : ContinuousAt data a :=
    (((A.chart j).continuousOn_toFun _ hja).continuousAt ((A.chart j).open_source.mem_nhds hja) |>.comp (f:=fun g : K=>(σ g).base x) hX).prodMk
      (((A.chart k).continuousOn_toFun _ hkₐ).continuousAt ((A.chart k).open_source.mem_nhds hkₐ) |>.comp (f:=fun g : K=>(σ g).base y) hY)
  let Z := fun g : K=>e.symm (data g)
  have hZ0 : Z a=z := by unfold Z;rw [ha,e.left_inv heSrc]
  have hZ : ContinuousAt Z a := by rw [←ha] at hInv;exact hInv.continuousAt.comp hdata
  have hnearE : ∀ᶠ g in nhds a,E (Z g)∈(A.chart k).source := by
    have hEc := (abstractActualVariableExponentialSmooth A G j fallback 1 z hz k hk).1
    rw [←hZ0] at hEc
    exact (hEc.comp hZ).eventually (by simp only [Function.comp_apply];rw [hZ0];exact (A.chart k).open_source.mem_nhds hk)
  have hNearZ : ∀ᶠ g in nhds a,Z g∈abstractChartSlit A j ∧ A.norm j (Z g).1 (Z g).2<Real.pi := by
    have hNorm := (A.normSlitSmooth j z.1 z.2 hz.1 hz.2).continuousAt
    rw [←hZ0] at hNorm
    filter_upwards [hZ.eventually (by rw [hZ0];exact (abstractChartSlitOpen A j).mem_nhds hz),
      (hNorm.comp (f:=Z) hZ).eventually (show ∀ᶠ b in nhds (A.norm j (Z a).1 (Z a).2), b < Real.pi from Iio_mem_nhds (by rw [hZ0,hnrm];exact hr))] with g hg hr
    exact ⟨hg,hr⟩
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
    have hRad1 : R'.N (V g)<Real.pi := by
      change A.norm j (P g) (L g w)<Real.pi
      exact lt_of_eq_of_lt ((σ g).normPreserving i j q.val w q.property hx) hr
    have hRad2 : R'.N (Z g).2<Real.pi := by
      change A.norm j (P g) (Z g).2<Real.pi
      rw [←hP]
      exact hz'.2
    have h1 := abstractActualIsometryExponentialEquivariant A G (σ g) i j q hx u p' rfl v' 1 w
    have h2 : abstractActualSignedExp A G j p' v' 1 (Z g).2=E (Z g) := by
      rw [←abstractActualVariableExponentialAgree A G j fallback p' v' 1 (Z g).2]
      congr 1
      exact Prod.ext hP.symm rfl
    apply abstractActualCompleteConstantFlagExpInteriorInjective A G j p' v' hn hK hRad1 hRad2
    rw [←h1,h2,hEndpoint]
  exact (continuous_snd.continuousAt.comp hZ).congr_of_eventuallyEq hNear

include G in
theorem abstractActualIsometryJetEvaluationContinuous
    (hn : 2≤n) (hK : AbstractAtlasConstantFlag A 1)
    (hAct : Continuous (fun z : K×M=>(σ z.1).base z.2))
    (a : K) (i j : I) (q : (A.chart i).target)
    (hja : (σ a).base ((A.chart i).symm q.val)∈(A.chart j).source)
    (w : Vec (Fin n)) :
    ContinuousAt (fun g=>fderiv ℝ (abstractIsometryCoordinateMap A (σ g).base i j) q.val w) a := by
  by_cases hw : w=0
  · subst w
    simpa only [map_zero] using (continuousAt_const : ContinuousAt (fun _ : K=>(0:Vec (Fin n))) a)
  · let c := Real.pi/(2*A.norm i q.val w)
    have hc : 0<c := div_pos Real.pi_pos (mul_pos (by norm_num) (A.normPositive i q.val w q.property hw))
    have hsmall : A.norm i q.val (c • w)<Real.pi := by
      rw [A.normHomogeneous i q.val w c q.property hc]
      dsimp [c]
      have h := A.normPositive i q.val w q.property hw
      rw [div_mul_eq_mul_div]
      apply (div_lt_iff₀ (by positivity : 0<2*A.norm i q.val w)).mpr
      nlinarith [mul_pos Real.pi_pos h]
    have h := abstractActualIsometryJetEvaluationSmallContinuous A G σ hn hK hAct a i j q hja
      (c • w) (smul_ne_zero hc.ne' hw) hsmall
    have he : (fun g=>c⁻¹ • fderiv ℝ (abstractIsometryCoordinateMap A (σ g).base i j) q.val (c • w))=
        (fun g=>fderiv ℝ (abstractIsometryCoordinateMap A (σ g).base i j) q.val w) := by
      funext g
      rw [map_smul,smul_smul,inv_mul_cancel₀ hc.ne',one_smul]
    rw [←he]
    exact continuousAt_const.smul h

end
end HomogeneousRanders
