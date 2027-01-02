import HomogeneousRanders.ActualFirstTimeAngularConstant

/-! The vanishing angular derivative of the real first-root function
implies joint local constancy of the first time and endpoint on the
actual unit indicatrix. A small affine segment is normalized to
the true F-unit sphere, and the ordinary zero-derivative mean-value
theorem is used on this curve. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology Set

theorem actualFirstTimeAndEndpointLocallyConstant {n : ℕ} (hn : 3≤n)
    (F : SphereMetric (Fin (n+1))) (hflag : ScalarFlag n F)
    (P : ActualUnitFlowFamily F hflag.1) (x y : Vec (Fin (n+1)))
    (hx : OnSphere x) (hy : Tangent x y) (hunit : F.F x y=1)
    (T : ℝ) (hT : FirstConjugateAt n F (fun r=>(P.flow (x,y) r).1) T) :
    ∀ᶠ w in nhds y,(x,w)∈finslerUnitTangentLocus F →
      FirstConjugateAt n F (fun r=>(P.flow (x,w) r).1) T ∧
      (P.flow (x,w) T).1=(P.flow (x,y) T).1 := by
  have hz : (x,y)∈finslerUnitTangentLocus F := ⟨hx,hy,hunit⟩
  obtain ⟨τ,hτ,hτ0,hroot⟩ := actualFirstConjugateTimeLocal F hflag (by omega) P (x,y) hz T hT
  obtain ⟨W,hWo,hWz,hWτ⟩ := hτ.contDiffOn' le_rfl (by norm_num)
  obtain ⟨V,hVr,hVo,hVz⟩ := eventually_nhds_iff.mp hroot
  simp only [Set.insert_eq_of_mem (Set.mem_univ _),Set.univ_inter] at hWτ
  let N := fun v : Vec (Fin (n+1))=>(F.F x v)⁻¹ • v
  have hyN : y≠0 := by intro h;rw [h,F.zero x hx] at hunit;norm_num at hunit
  have hFN := actualNormFibreSmooth F x y hx hy hyN
  have hN : ContDiffAt ℝ ∞ N y := (hFN.inv (by rw [hunit];norm_num)).smul contDiffAt_id
  have hN0 : N y=y := by simp [N,hunit]
  have hZ : ContinuousAt (fun v=>(x,N v)) y := continuousAt_const.prodMk hN.continuousAt
  have hnear : ∀ᶠ v in nhds y,(x,N v)∈W∩V ∧ 0<F.F x v := by
    have h1 := hZ.eventually ((hWo.inter hVo).mem_nhds (by change (x,N y) ∈ W ∩ V; rw [hN0];exact ⟨hWz,hVz⟩))
    have h2 : ∀ᶠ v in nhds y, 0 < F.F x v := hFN.continuousAt.eventually (Ioi_mem_nhds (by rw [hunit];norm_num))
    filter_upwards [h1,h2] with v hv hvf
    exact ⟨hv,hvf⟩
  obtain ⟨ε,hε,hεN⟩ := Metric.mem_nhds_iff.mp hnear
  filter_upwards [Metric.ball_mem_nhds y hε] with w hw hwu
  let line := fun s : ℝ=>y+s • (w-y)
  let c := fun s : ℝ=>N (line s)
  let Z := fun s : ℝ=>(x,c s)
  let t := τ ∘ Z
  let E := fun s : ℝ=>(P.flow (Z s) (t s)).1
  have hline0 : line 0=y := by simp [line]
  have hline1 : line 1=w := by simp [line]
  have hc0 : c 0=y := by rw [show c 0=N (line 0) from rfl,hline0,hN0]
  have hc1 : c 1=w := by rw [show c 1=N (line 1) from rfl,hline1];simp [N,hwu.2.2]
  have ht0 : t 0=T := by simp [t,Z,hc0,hτ0]
  have hlineD : ∀ s,HasDerivAt line (w-y) s := affineHasDerivAt y (w-y)
  have hlineT : ∀ s,Tangent x (line s) := by
    intro s
    unfold line Tangent
    rw [dotAddRight,dotSmulRight,dotSubRight,show dot x w=0 from hwu.2.1,
      show dot x y=0 from hy,sub_self,mul_zero,add_zero]
  have hball : ∀ s∈Icc (0:ℝ) 1,line s∈Metric.ball y ε := by
    intro s hs
    rw [Metric.mem_ball,dist_eq_norm]
    change ‖y+s • (w-y)-y‖<ε
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
    have hh : ‖w-y‖<ε := by simpa [Metric.mem_ball,dist_eq_norm] using hw
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt hh
  have hLoc : ∀ s∈Icc (0:ℝ) 1,
    ContDiffAt ℝ ∞ c s ∧ ContDiffAt ℝ 1 t s ∧
      (∀ᶠ r in nhds s,Z r∈finslerUnitTangentLocus F) ∧
      (∀ᶠ z in nhds (Z s),z∈finslerUnitTangentLocus F →
        FirstConjugateAt n F (fun r=>(P.flow z r).1) (τ z)) := by
    intro s hs
    have hlin := hεN (hball s hs)
    have hFpos := hlin.2
    have hvN : line s≠0 := by intro hh;rw [hh,F.zero x hx] at hFpos;linarith
    have hf := actualNormFibreSmooth F x (line s) hx (hlineT s) hvN
    have hls : ContDiffAt ℝ ∞ line s := by unfold line;fun_prop
    have hN' : ContDiffAt ℝ ∞ N (line s) := (hf.inv (ne_of_gt hFpos)).smul contDiffAt_id
    have hcs : ContDiffAt ℝ ∞ c s := hN'.comp s hls
    have hZs : ContDiffAt ℝ 1 Z s := contDiffAt_const.prodMk (hcs.of_le (by simp))
    have hτs := hWτ.contDiffAt (hWo.mem_nhds hlin.1.1)
    have hts := hτs.comp s hZs
    have hlocK : ∀ᶠ r in nhds s,Z r∈finslerUnitTangentLocus F := by
      have he := (hlineD s).continuousAt.eventually (Metric.isOpen_ball.mem_nhds (hball s hs))
      filter_upwards [he] with r hr
      have hpr := (hεN hr).2
      refine ⟨hx,?_,?_⟩
      · change Tangent x ((F.F x (line r))⁻¹ • line r)
        unfold Tangent
        rw [dotSmulRight,show dot x (line r)=0 from hlineT r,mul_zero]
      · change F.F x ((F.F x (line r))⁻¹ • line r)=1
        rw [F.posHomogeneous _ _ _ hx (hlineT r) (inv_pos.mpr hpr),inv_mul_cancel₀ (ne_of_gt hpr)]
    exact ⟨hcs,hts,hlocK,Filter.Eventually.mono (hVo.mem_nhds hlin.1.2) (fun z hz => hVr z hz)⟩
  have hder : ∀ s∈Icc (0:ℝ) 1,HasDerivAt t 0 s ∧ HasDerivAt E 0 s := by
    intro s hs
    obtain ⟨hcs,hts,hKs,hRs⟩ := hLoc s hs
    have hcd := hcs.differentiableAt (by simp)
    have htd := hts.differentiableAt (by norm_num)
    have hK0 := hKs.self_of_nhds
    have hR0 := hRs.self_of_nhds hK0
    have hK' : ∀ᶠ r in nhds s,(x,c r)∈finslerUnitTangentLocus F := hKs
    obtain ⟨hu,huN⟩ := actualUnitIndicatrixDerivativeNormal F x hx c s 1 hcd hK'
    let u := fderiv ℝ c s 1
    have hτs := hWτ.contDiffAt (hWo.mem_nhds (hεN (hball s hs)).1.1)
    have hzero := actualFirstTimeAngularDerivativeZero hn F hflag P x (c s) u hx
      hK0.2.1 hK0.2.2 hu huN τ hτs hRs
    have hZd := (hasDerivAt_const s x).prodMk hcd.hasDerivAt
    have htD := (hτs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s hZd
    have htd' : HasDerivAt t 0 s := by
      change HasDerivAt t (fderiv ℝ τ (x,c s) (0,u)) s at htD
      rwa [hzero] at htD
    obtain ⟨hE,_,hEq,_⟩ := actualConjugateEndpointDifferential F hflag (by omega) P x hx c t s 1 hcd htd hK' hR0.2.1
    have hzder : fderiv ℝ t s 1=0 := by simpa using htd'.deriv
    rw [hzder,zero_smul] at hEq
    exact ⟨htd',by simpa [hEq] using hE.hasDerivAt⟩
  have hconst : t 1=t 0 := by
    have hd : ∀ s∈Icc (0:ℝ) 1,DifferentiableAt ℝ t s := fun s hs=>(hder s hs).1.differentiableAt
    have hb : ∀ s∈Icc (0:ℝ) 1,‖fderiv ℝ t s‖≤(0:ℝ) := by
      intro s hs;rw [(hder s hs).1.hasFDerivAt.fderiv];simp
    have hh := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_fderiv_le hd hb
      (show (0:ℝ)∈Icc 0 1 by norm_num) (show (1:ℝ)∈Icc 0 1 by norm_num)
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa using hh) (norm_nonneg _)))
  have hEconst : E 1=E 0 := by
    have hd : ∀ s∈Icc (0:ℝ) 1,DifferentiableAt ℝ E s := fun s hs=>(hder s hs).2.differentiableAt
    have hb : ∀ s∈Icc (0:ℝ) 1,‖fderiv ℝ E s‖≤(0:ℝ) := by
      intro s hs;rw [(hder s hs).2.hasFDerivAt.fderiv];simp
    have hh := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_fderiv_le hd hb
      (show (0:ℝ)∈Icc 0 1 by norm_num) (show (1:ℝ)∈Icc 0 1 by norm_num)
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa using hh) (norm_nonneg _)))
  have ht1 : t 1=T := hconst.trans ht0
  have hRoot := hVr _ (hεN (hball 1 (by norm_num))).1.2
  have hZ1 : Z 1=(x,w) := by simp [Z,hc1]
  have hZ0 : Z 0=(x,y) := by simp [Z,hc0]
  refine ⟨?_,?_⟩
  · have h := hRoot (show Z 1∈finslerUnitTangentLocus F by rwa [hZ1])
    change FirstConjugateAt n F (fun r=>(P.flow (Z 1) r).1) (t 1) at h
    rwa [hZ1,ht1] at h
  · rw [←hZ1,←hZ0]
    simpa only [E,ht1,ht0] using hEconst

end
end HomogeneousRanders
