import HomogeneousRanders.AbstractAtlasGeodesicDefinition
import HomogeneousRanders.ODEFlowC1Dependence

/-! Genuine local geodesic existence on the general Finsler atlas.
Picard--Lindelof supplies a family on a fixed neighbourhood and
time interval, staying in the actual slit chart. Canonical energy
conservation keeps unit states on the actual unit quotient. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)

abbrev AbstractChartPhase (n : ℕ) := Vec (Fin n)×Vec (Fin n)

def abstractChartSlit (i : I) : Set (AbstractChartPhase n) :=
  {z | z.1∈(A.chart i).target ∧ z.2≠0}

theorem abstractChartSlitOpen (i : I) : IsOpen (abstractChartSlit A i) :=
  ((A.chart i).open_target.preimage continuous_fst).inter
    (isClosed_singleton.isOpen_compl.preimage continuous_snd)

def abstractChartPhaseField (i : I) (z : AbstractChartPhase n) : AbstractChartPhase n :=
  (z.2,(-2:ℝ) • spray (abstractAtlasEnergy A i) z.1 z.2)

theorem abstractChartPhaseFieldSmooth (i : I) (z : AbstractChartPhase n)
    (hz : z∈abstractChartSlit A i) :
    ContDiffAt ℝ ∞ (abstractChartPhaseField A i) z :=
  contDiffAt_snd.prodMk (contDiffAt_const.smul (abstractAtlasSpraySmooth A i z.1 z.2 hz.1 hz.2))

theorem abstractChartLocalPicard (i : I) (p : AbstractChartPhase n)
    (hp : p∈abstractChartSlit A i) :
    ∃ r>0,∃ ε>0,∃ flow : AbstractChartPhase n→ℝ→AbstractChartPhase n,
      (∀ x∈Metric.ball p r,flow x 0=x) ∧
      (∀ x∈Metric.ball p r,∀ t∈Icc (-ε) ε,
        HasDerivAt (flow x) (abstractChartPhaseField A i (flow x t)) t) ∧
      (∀ x∈Metric.ball p r,∀ t∈Icc (-ε) ε,flow x t∈abstractChartSlit A i) := by
  let f := abstractChartPhaseField A i
  have hf : ContDiffAt ℝ 1 f p := (abstractChartPhaseFieldSmooth A i p hp).of_le (by simp)
  obtain ⟨R,hR,hRV⟩ := Metric.mem_nhds_iff.mp ((abstractChartSlitOpen A i).mem_nhds hp)
  obtain ⟨a,ha,b,r,L,K,hr,hpl⟩ := IsPicardLindelof.of_contDiffAt_one hf 0
  obtain ⟨Φ,hΦ,hΦc⟩ := hpl.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hr' : 0<(r:ℝ) := by exact_mod_cast hr
  have hpR : p∈Metric.closedBall p (r:ℝ) := Metric.mem_closedBall_self r.2
  have hΦ0 : Φ (p,0)=p := (hΦ p hpR).1
  have hD : Metric.closedBall p (r:ℝ) ×ˢ Icc (0-a) (0+a) ∈ nhds (p,(0:ℝ)) :=
    prod_mem_nhds (Metric.closedBall_mem_nhds _ hr')
      (Icc_mem_nhds (by linarith) (by linarith))
  have hΦat : ContinuousAt Φ (p,0) :=
    (hΦc (p,0) ⟨hpR,by constructor <;> linarith⟩).continuousAt hD
  obtain ⟨d,hd,hd'⟩ := Metric.continuousAt_iff.mp hΦat R hR
  let ρ := min ((r:ℝ)/2) (d/2)
  let ε := min (a/2) (d/2)
  have hρ : 0<ρ := lt_min (by positivity) (by positivity)
  have hε : 0<ε := lt_min (by positivity) (by positivity)
  have hρr : ρ<(r:ℝ) := (min_le_left _ _).trans_lt (by linarith)
  have hεa : ε<a := (min_le_left _ _).trans_lt (by linarith)
  have hρd : ρ<d := (min_le_right _ _).trans_lt (by linarith)
  have hεd : ε<d := (min_le_right _ _).trans_lt (by linarith)
  let flow := fun (x : AbstractChartPhase n) (t : ℝ)=>Φ (x,t)
  have hxR : ∀ x∈Metric.ball p ρ,x∈Metric.closedBall p (r:ℝ) :=
    fun x hx=>Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hx).trans hρr).le
  refine ⟨ρ,hρ,ε,hε,flow,fun x hx=>(hΦ x (hxR x hx)).1,?_,?_⟩
  · intro x hx t ht
    have h1 : 0-a<t := by linarith [ht.1]
    have h2 : t<0+a := by linarith [ht.2]
    exact ((hΦ x (hxR x hx)).2 t ⟨h1.le,h2.le⟩).hasDerivAt (Icc_mem_nhds h1 h2)
  · intro x hx t ht
    apply hRV
    have hdist : dist (x,t) (p,(0:ℝ))<d := by
      rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero]
      exact ⟨(Metric.mem_ball.mp hx).trans hρd,(abs_le.mpr ht).trans_lt hεd⟩
    have he := hd' hdist
    rw [hΦ0] at he
    exact he

theorem abstractChartLocalODEUnit (i : I) (ε : ℝ) (hε : 0<ε)
    (z : ℝ→AbstractChartPhase n)
    (hD : ∀ t∈Icc (-ε) ε,HasDerivAt z (abstractChartPhaseField A i (z t)) t)
    (hS : ∀ t∈Icc (-ε) ε,z t∈abstractChartSlit A i)
    (hunit : A.norm i (z 0).1 (z 0).2=1) :
    ∀ t∈Icc (-ε) ε,A.norm i (z t).1 (z t).2=1 := by
  let E := fun t=>abstractAtlasEnergy A i (z t).1 (z t).2
  have hE : ∀ t∈Icc (-ε) ε,HasDerivAt E 0 t := by
    intro t ht
    have hdq := (hD t ht).fst
    have hdw := (hD t ht).snd
    exact abstractAtlasEnergyDerivativeZero A i (fun s=>(z s).1) (fun s=>(z s).2) t
      (hS t ht).1 (hS t ht).2 hdq hdw
  have hdiff : ∀ t∈Icc (-ε) ε,DifferentiableAt ℝ E t := fun t ht=>(hE t ht).differentiableAt
  have hb : ∀ t∈Icc (-ε) ε,‖fderiv ℝ E t‖≤(0:ℝ) := by
    intro t ht
    rw [(hE t ht).hasFDerivAt.fderiv]
    simp
  intro t ht
  have h := (convex_Icc (-ε) ε).norm_image_sub_le_of_norm_fderiv_le hdiff hb
    (show (0:ℝ)∈Icc (-ε) ε by constructor <;> linarith) ht
  have he : E t=E 0 := sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (by simpa using h) (norm_nonneg _)))
  change (A.norm i (z t).1 (z t).2)^2/2=(A.norm i (z 0).1 (z 0).2)^2/2 at he
  rw [hunit] at he
  have hp := A.normPositive i (z t).1 (z t).2 (hS t ht).1 (hS t ht).2
  nlinarith

end
end HomogeneousRanders
