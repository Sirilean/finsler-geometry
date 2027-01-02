import HomogeneousRanders.ActualSphereActionUniformRadialFormula

/-! Push a finite measure on a compact topological parameter
space forward into a finite-dimensional parameter vector,
and use the genuine compact parametric integral theorem. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff

universe u

theorem actualSmoothPushforwardIntegral
    {G:Type*} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {E H V:Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [SecondCountableTopology V]
    (μ:Measure G) [IsFiniteMeasure μ]
    (θ:G→H) (hθ:Continuous θ) (f:E×H→V) (hf:ContDiff ℝ ∞ f):
    ContDiff ℝ ∞ (fun x:E=>∫ g:G,f (x,θ g) ∂μ):=by
  let K:=Set.range θ
  let ν:=Measure.map θ μ
  have hK:IsCompact K:=isCompact_range hθ
  have hPre:θ ⁻¹' K=univ:=by ext g;simp [K]
  have hν:ν.restrict K=ν:=by
    unfold ν
    rw [Measure.restrict_map_of_aemeasurable hθ.measurable.aemeasurable hK.isClosed.measurableSet,hPre,Measure.restrict_univ]
  have hμK:ν K≠⊤:=by
    unfold ν
    rw [Measure.map_apply hθ.measurable hK.isClosed.measurableSet,hPre]
    exact measure_ne_top μ univ
  have hSmooth:=actualCompactParametricIntegral_smooth ν K hK hμK f hf
  have he:(fun x:E=>∫ t in K,f (x,t) ∂ν)=(fun x:E=>∫ g:G,f (x,θ g) ∂μ):=by
    funext x
    rw [hν]
    exact integral_map hθ.measurable.aemeasurable
      ((hf.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  rwa [he] at hSmooth

def actualSphereJetColumnsCLM {n:ℕ} :
    (Fin (n+1)→Vec (Fin (n+1)))→L[ℝ](Vec (Fin (n+1))→L[ℝ]Vec (Fin (n+1))):=
  ({toFun:=fun C=>
      ({toFun:=fun u=>∑ i,u i • C i
        map_add':=by intro a b;simp [Pi.add_apply,add_smul,Finset.sum_add_distrib]
        map_smul':=by intro r a;simp [Pi.smul_apply,smul_smul,Finset.smul_sum]}:
        Vec (Fin (n+1))→ₗ[ℝ]Vec (Fin (n+1))).toContinuousLinearMap
    map_add':=by intro A B;ext u i;simp [Pi.add_apply,smul_add,Finset.sum_add_distrib]
    map_smul':=by intro a A;ext u i;simp [Pi.smul_apply,smul_smul,Finset.mul_sum,mul_comm,mul_left_comm]}:
    (Fin (n+1)→Vec (Fin (n+1)))→ₗ[ℝ](Vec (Fin (n+1))→L[ℝ]Vec (Fin (n+1)))).toContinuousLinearMap

theorem sphereJetLinear_continuousInField {n:ℕ} (x:RoundSphereType n):
    Continuous (fun J:SphereJetField n=>sphereJetLinear J x):=by
  change Continuous (fun J:SphereJetField n=>actualSphereJetColumnsCLM (J x).2)
  exact actualSphereJetColumnsCLM.continuous.comp (continuous_snd.comp (continuous_apply x))

end
end HomogeneousRanders
