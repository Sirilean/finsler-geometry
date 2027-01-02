import HomogeneousRanders.AbstractActualUnitCurveNormal

/-! The actual first conjugate time is locally constant on every
genuine unit indicatrix in dimension at least three. Integrate the
already proved vanishing angular derivative along a genuinely
normalized short affine segment of the unit tangent. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))

theorem abstractActualFirstTimeLocallyConstant
    (hn : 3≤n) (hK : AbstractAtlasScalarFlag A) (i : I)
    (fallback : AbstractManifoldUnitState A) (q v : Vec (Fin n))
    (hq : q∈(A.chart i).target) (hv : v≠0) (hunit : A.norm i q v=1)
    (T : ℝ) (hT : AbstractAtlasFirstConjugateAt A
      (fun r=>G.flow r (abstractActualVariableNormalizedState A i fallback (q,v))) T) :
    ∀ᶠ w in nhds v,A.norm i q w=1→AbstractAtlasFirstConjugateAt A
      (fun r=>G.flow r (abstractActualVariableNormalizedState A i fallback (q,w))) T := by
  have _hHausdorff : T2Space M := inferInstance
  let c := abstractActualVariableNormalizedState A i fallback
  obtain ⟨τ,hτ,hτ0,hroot⟩ := abstractActualFirstConjugateTimeLocal A G (by omega) hK i fallback (q,v) ⟨hq,hv⟩ T hT
  obtain ⟨W,hWo,hW0,hWτ⟩ := hτ.contDiffOn' le_rfl (by simp)
  obtain ⟨V,hVr,hVo,hV0⟩ := eventually_nhds_iff.mp hroot
  simp only [Set.insert_eq_of_mem (Set.mem_univ _),Set.univ_inter] at hWτ
  let N := fun w : Vec (Fin n)=>(A.norm i q w)⁻¹ • w
  have hN0 : N v=v := by simp [N,hunit]
  have hF : ContDiffAt ℝ ∞ (fun w : Vec (Fin n)=>A.norm i q w) v :=
    (A.normSlitSmooth i q v hq hv).comp v (contDiffAt_const.prodMk contDiffAt_id)
  have hN : ContDiffAt ℝ ∞ N v := (hF.inv (by rw [hunit];norm_num)).smul contDiffAt_id
  have hnear : ∀ᶠ w in nhds v,(q,N w)∈W∩V ∧ 0<A.norm i q w := by
    have hQ : ContinuousAt (fun w=>(q,N w)) v := continuousAt_const.prodMk hN.continuousAt
    have he := hQ.eventually ((hWo.inter hVo).mem_nhds (by change (q,N v) ∈ W ∩ V; rw [hN0];exact ⟨hW0,hV0⟩))
    have hf : ∀ᶠ w in nhds v, 0<A.norm i q w := by
      apply hF.continuousAt.eventually
      change ∀ᶠ y in nhds (A.norm i q v), 0<y
      rw [hunit]
      exact Ioi_mem_nhds (by norm_num)
    filter_upwards [he,hf] with w hw hs
    exact ⟨hw,hs⟩
  obtain ⟨ε,hε,hεsub⟩ := Metric.mem_nhds_iff.mp hnear
  filter_upwards [Metric.ball_mem_nhds v hε] with w hw hwu
  let l := fun s : ℝ=>v+s • (w-v)
  let u := N∘l
  let p := fun s : ℝ=>(q,u s)
  let t := τ∘p
  have hl0 : l 0=v := by simp [l]
  have hl1 : l 1=w := by simp [l]
  have hu0 : u 0=v := by simp [u,hl0,hN0]
  have hu1 : u 1=w := by simp [u,hl1,N,hwu]
  have hp0 : p 0=(q,v) := by simp [p,hu0]
  have hp1 : p 1=(q,w) := by simp [p,hu1]
  have hball : ∀ s∈Icc (0:ℝ) 1,l s∈Metric.ball v ε := by
    intro s hs
    rw [Metric.mem_ball,dist_eq_norm]
    change ‖v+s • (w-v)-v‖<ε
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
    have hh : ‖w-v‖<ε := by simpa [Metric.mem_ball,dist_eq_norm] using hw
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt hh
  have hD : ∀ s∈Icc (0:ℝ) 1,HasDerivAt t 0 s := by
    intro s hs
    have hs0 := hεsub (hball s hs)
    have hL : l s≠0 := by
      intro he
      have hh := hs0.2
      rw [he,A.normZero i q hq] at hh
      exact (lt_irrefl 0) hh
    have hFn : ContDiffAt ℝ ∞ (fun w : Vec (Fin n)=>A.norm i q w) (l s) :=
      (A.normSlitSmooth i q (l s) hq hL).comp (l s) (contDiffAt_const.prodMk contDiffAt_id)
    have hNs : ContDiffAt ℝ ∞ N (l s) := (hFn.inv hs0.2.ne').smul contDiffAt_id
    have hl : ContDiffAt ℝ ∞ l s := by unfold l;fun_prop
    have hus := hNs.comp s hl
    have huUnit : ∀ᶠ r in nhds s,A.norm i q (u r)=1 := by
      filter_upwards [hl.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (hball s hs))] with r hr
      have hpos := (hεsub hr).2
      change A.norm i q ((A.norm i q (l r))⁻¹ • l r)=1
      rw [A.normHomogeneous i q (l r) _ hq (inv_pos.mpr hpos),inv_mul_cancel₀ hpos.ne']
    have huN : u s≠0 := by
      intro he
      have hh := huUnit.self_of_nhds
      rw [he,A.normZero i q hq] at hh
      norm_num at hh
    have hνd := hus.differentiableAt (by simp)
    have hν := abstractActualUnitCurveDerivativeNormal A i q hq u s (deriv u s) hνd.hasDerivAt huN huUnit
    have hτs := hWτ.contDiffAt (hWo.mem_nhds hs0.1.1)
    have hRoots : ∀ᶠ z in nhds (q,u s),AbstractAtlasFirstConjugateAt A (fun r=>G.flow r (c z)) (τ z) :=
      Filter.Eventually.mono (hVo.mem_nhds hs0.1.2) (fun z hz => hVr z hz)
    have hz := abstractActualAngularFirstTimeDerivativeZero A G hn hK i fallback q (u s) (deriv u s)
      hq huN huUnit.self_of_nhds hν τ hτs hRoots
    have hpD := (hasDerivAt_const s q).prodMk hνd.hasDerivAt
    have htD := (hτs.differentiableAt_one.hasFDerivAt.comp_hasDerivAt s hpD)
    change HasDerivAt t (fderiv ℝ τ (q,u s) (0,deriv u s)) s at htD
    rwa [hz] at htD
  have hconst := zeroDerivativeOnInterval t 0 1 (by norm_num) hD
  have ht1 : t 1=τ (q,w) := congrArg τ hp1
  have ht0 : t 0=τ (q,v) := congrArg τ hp0
  have he : τ (q,w)=T := ht1.symm.trans (hconst.symm.trans (ht0.trans hτ0))
  have hVw : (q,w)∈V := by
    have hh := (hεsub (hball 1 (by norm_num))).1.2
    rwa [show (q,N (l 1))=(q,w) from hp1] at hh
  have h := hVr _ hVw
  rwa [he] at h

end
end HomogeneousRanders
