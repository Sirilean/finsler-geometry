import HomogeneousRanders.AbstractScalarIsometryJetRecovery

/-! Recover continuity in the genuine operator norm from the
actual finite family of tangent-coordinate basis evaluations. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff BigOperators
universe u v k
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [SimplyConnectedSpace M]
  {I : Type v} (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))
  {K : Type k} [TopologicalSpace K] (σ : K→AbstractAtlasIsometry A)

def abstractScalarJetColumnsCLM (n : ℕ) :
    (Fin n→Vec (Fin n))→L[ℝ](Vec (Fin n)→L[ℝ]Vec (Fin n)) :=
  ({toFun:=fun C=>
      ({toFun:=fun u=>∑ i,u i • C i
        map_add':=by intro a b;simp [Pi.add_apply,add_smul,Finset.sum_add_distrib]
        map_smul':=by intro r a;simp [Pi.smul_apply,smul_smul,Finset.smul_sum]}:
        Vec (Fin n)→ₗ[ℝ]Vec (Fin n)).toContinuousLinearMap
    map_add':=by intro A B;ext u i;simp [Pi.add_apply,smul_add,Finset.sum_add_distrib]
    map_smul':=by
      intro r a
      ext u i
      simp [Pi.smul_apply,smul_smul,mul_comm]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring}:
    (Fin n→Vec (Fin n))→ₗ[ℝ](Vec (Fin n)→L[ℝ]Vec (Fin n))).toContinuousLinearMap

theorem abstractScalarJetColumnsReconstruct (L : Vec (Fin n)→L[ℝ]Vec (Fin n)) :
    abstractScalarJetColumnsCLM n (fun k=>L (localBasis k))=L := by
  ext w k
  have h := congrArg L (basisExpansion w)
  simp only [map_sum,map_smul] at h
  change (∑ l,w l • L (localBasis l)) k=L w k
  exact congrFun h k

theorem abstractScalarIsometryJetContinuous
    (hn : 3≤n) (hK : AbstractAtlasScalarFlag A)
    (τTime : ℝ) (hτPos : 0<τTime)
    (hτAll : ∀ z : AbstractManifoldUnitState A,AbstractAtlasFirstConjugateAt A (fun r=>G.flow r z) τTime)
    (hAct : Continuous (fun z : K×M=>(σ z.1).base z.2))
    (a : K) (i j : I) (q : (A.chart i).target)
    (hja : (σ a).base ((A.chart i).symm q.val)∈(A.chart j).source) :
    ContinuousAt (fun g=>fderiv ℝ (abstractIsometryCoordinateMap A (σ g).base i j) q.val) a := by
  let L := fun g=>fderiv ℝ (abstractIsometryCoordinateMap A (σ g).base i j) q.val
  have hc : ContinuousAt (fun g k=>L g (localBasis k)) a := continuousAt_pi.mpr
    (fun k=>abstractScalarIsometryJetEvaluationContinuous A G σ hn hK τTime hτPos hτAll hAct a i j q hja (localBasis k))
  have h := (abstractScalarJetColumnsCLM n).continuous.continuousAt.comp hc
  have he : (fun g=>abstractScalarJetColumnsCLM n (fun k=>L g (localBasis k)))=L :=
    funext (fun g=>abstractScalarJetColumnsReconstruct (L g))
  change ContinuousAt (fun g=>abstractScalarJetColumnsCLM n (fun k=>L g (localBasis k))) a at h
  rwa [he] at h

end
end HomogeneousRanders
