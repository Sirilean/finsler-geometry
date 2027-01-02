import HomogeneousRanders.AbstractActualIsometryJetRecovery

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

def abstractActualJetColumnsCLM (n : ℕ) :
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

theorem abstractActualJetColumnsReconstruct (L : Vec (Fin n)→L[ℝ]Vec (Fin n)) :
    abstractActualJetColumnsCLM n (fun k=>L (localBasis k))=L := by
  ext w k
  have h := congrArg L (basisExpansion w)
  simp only [map_sum,map_smul] at h
  change (∑ x, w x • L (localBasis x)) k = L w k
  exact congrFun h k

/- The following local estimate deliberately does not use a complete geodesic
   flow.  On compact chart sets, normalize nonzero vectors to the ordinary
   coordinate unit sphere and use the actual positive homogeneous gauge. -/
omit [T2Space M] [SimplyConnectedSpace M] in
private theorem abstractJetLocalCompactBounds
    (i : I) (S : Set (Vec (Fin n))) (hS : IsCompact S)
    (hsub : S⊆(A.chart i).target) (p : Vec (Fin n)) (hp : p∈S)
    (w : Vec (Fin n)) (hw : w≠0) :
    ∃ c C B : ℝ, 0<c ∧ 0<C ∧ 0<B ∧
      ∀ x∈S,∀ u : Vec (Fin n), c*‖u‖≤A.norm i x u ∧
        A.norm i x u≤C*‖u‖ ∧
        (u≠0→‖spray (abstractAtlasEnergy A i) x u‖≤B*‖u‖^2) := by
  let D := S ×ˢ Metric.sphere (0:Vec (Fin n)) 1
  have hD : IsCompact D := hS.prod (isCompact_sphere _ _)
  have hnormalize (u : Vec (Fin n)) (hu : u≠0) :
      ‖‖u‖⁻¹ • u‖=1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  have hDne : D.Nonempty := by
    refine ⟨(p,‖w‖⁻¹ • w),hp,?_⟩
    rw [Metric.mem_sphere,dist_eq_norm,sub_zero,hnormalize w hw]
  have hn : ContinuousOn (fun z : AbstractChartPhase n=>A.norm i z.1 z.2) D :=
    (A.normContinuous i).mono (fun z hz=>hsub hz.1)
  have hDn (z : AbstractChartPhase n) (hz : z∈D) : z.2≠0 := by
    have h := hz.2
    rw [Metric.mem_sphere,dist_eq_norm,sub_zero] at h
    exact norm_ne_zero_iff.mp (by rw [h];norm_num)
  obtain ⟨a,ha,hamin⟩ := hD.exists_isMinOn hDne hn
  obtain ⟨b,hb,hbmax⟩ := hD.exists_isMaxOn hDne hn
  have hs : ContinuousOn (fun z : AbstractChartPhase n=>
      ‖spray (abstractAtlasEnergy A i) z.1 z.2‖) D := by
    intro z hz
    exact ((abstractAtlasSpraySmooth A i z.1 z.2 (hsub hz.1)
      (hDn z hz)).continuousAt.norm).continuousWithinAt
  obtain ⟨d,hd,hdmax⟩ := hD.exists_isMaxOn hDne hs
  let c := A.norm i a.1 a.2
  let C := A.norm i b.1 b.2
  let B := ‖spray (abstractAtlasEnergy A i) d.1 d.2‖+1
  have hc : 0<c := A.normPositive i a.1 a.2 (hsub ha.1) (hDn a ha)
  have hC : 0<C := A.normPositive i b.1 b.2 (hsub hb.1) (hDn b hb)
  have hB : 0<B := by dsimp [B];positivity
  refine ⟨c,C,B,hc,hC,hB,?_⟩
  intro x hx u
  by_cases hu : u=0
  · subst u
    rw [A.normZero i x (hsub hx),norm_zero,mul_zero,mul_zero]
    exact ⟨le_rfl,le_rfl,fun h=>False.elim (h rfl)⟩
  let r := ‖u‖
  let v := r⁻¹ • u
  have hr : 0<r := norm_pos_iff.mpr hu
  have hv : v≠0 := smul_ne_zero (inv_ne_zero hr.ne') hu
  have hvn : ‖v‖=1 := hnormalize u hu
  have hz : (x,v)∈D := by
    refine ⟨hx,?_⟩
    rw [Metric.mem_sphere,dist_eq_norm,sub_zero,hvn]
  have hrv : r • v=u := by
    dsimp [v];rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  have hF : A.norm i x u=r*A.norm i x v := by
    rw [←A.normHomogeneous i x v r (hsub hx) hr,hrv]
  have hlo : c≤A.norm i x v := hamin hz
  have hup : A.norm i x v≤C := hbmax hz
  have hspr : spray (abstractAtlasEnergy A i) x u =
      r^2 • spray (abstractAtlasEnergy A i) x v := by
    rw [←abstractAtlasSprayScale A i x v (hsub hx) hv r hr,hrv]
  refine ⟨?_,?_,fun _=>?_⟩
  · change c*r≤A.norm i x u
    rw [hF,mul_comm c r]
    exact mul_le_mul_of_nonneg_left hlo hr.le
  · change A.norm i x u≤C*r
    rw [hF,mul_comm C r]
    exact mul_le_mul_of_nonneg_left hup hr.le
  · change ‖spray (abstractAtlasEnergy A i) x u‖≤B*r^2
    rw [hspr,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r),mul_comm B]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg r)
    exact (hdmax hz).trans (by dsimp [B];linarith)

/- Pointwise spray covariance, proved with a local Picard curve through
   the coordinate state.  This is the already used local argument, not
   a global completeness hypothesis. -/
omit [SimplyConnectedSpace M] in
private theorem abstractJetLocalIsometrySprayPointwise
    (ψ : AbstractAtlasIsometry A) (i j : I) (q v : Vec (Fin n))
    (hq : q∈(A.chart i).target) (hv : v≠0)
    (ht : ψ.base ((A.chart i).symm q)∈(A.chart j).source) :
    let a := abstractIsometryCoordinateMap A ψ.base i j
    (-2:ℝ) • spray (abstractAtlasEnergy A j) (a q) (fderiv ℝ a q v)=
      ((fderiv ℝ (fderiv ℝ a) q) v) v+
        fderiv ℝ a q ((-2:ℝ) • spray (abstractAtlasEnergy A i) q v) := by
  let a := abstractIsometryCoordinateMap A ψ.base i j
  let z : AbstractChartPhase n := (q,v)
  obtain ⟨r,hr,ε,hε,flow,h0,hD,hStay⟩ := abstractChartLocalPicard A i z ⟨hq,hv⟩
  let Q := fun t=>(flow z t).1
  let V := fun t=>(flow z t).2
  have hmem : z∈Metric.ball z r := Metric.mem_ball_self hr
  have hQQ : Q 0=q := congrArg Prod.fst (h0 z hmem)
  have hVV : V 0=v := congrArg Prod.snd (h0 z hmem)
  have hd := hD z hmem 0 ⟨by linarith,hε.le⟩
  have hQ : HasDerivAt Q (V 0) 0 := hd.fst
  have hV : HasDerivAt V ((-2:ℝ) • spray (abstractAtlasEnergy A i) (Q 0) (V 0)) 0 := hd.snd
  have h := (abstractAtlasIsometryPreservesSpray A ψ i j Q V 0
    (by rwa [hQQ]) (by rwa [hVV]) (by rwa [hQQ]) hQ hV).2
  have ha : ContDiffAt ℝ ∞ a q := ψ.smoothF i j q hq ht
  have horder : (1:WithTop ℕ∞)+1≤∞ := by
    change ((1+1:ℕ∞):WithTop ℕ∞)≤((⊤:ℕ∞):WithTop ℕ∞)
    exact WithTop.coe_le_coe.mpr (le_top : (1+1:ℕ∞)≤⊤)
  have ha' : DifferentiableAt ℝ (fderiv ℝ a) (Q 0) := by
    rw [hQQ]
    exact (ContDiffAt.fderiv_right ha horder).differentiableAt_one
  have hd' := (ha'.hasFDerivAt.comp_hasDerivAt 0 hQ).clm_apply hV
  have he := h.unique hd'
  simpa [a,hQQ,hVV] using he

private theorem abstractJetFiniteDifferenceEstimate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f d a : ℝ→E) (h B : ℝ) (hh : 0<h) (hB : 0≤B)
    (hf : ∀ t∈Icc 0 h,HasDerivAt f (d t) t)
    (hd : ∀ t∈Icc 0 h,HasDerivAt d (a t) t)
    (ha : ∀ t∈Icc 0 h,‖a t‖≤B) :
    ‖h⁻¹ • (f h-f 0)-d 0‖≤B*h := by
  have hvel : ∀ t∈Icc 0 h,‖d t-d 0‖≤B*t := by
    intro t ht
    have he := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t ht=>(hd t ht).hasDerivWithinAt)
      (fun t ht=>ha t (Ico_subset_Icc_self ht)) t ht
    simpa only [sub_zero] using he
  let F := fun t : ℝ=>f t-t • d 0
  have hF : ∀ t∈Icc 0 h, HasDerivWithinAt F (d t-d 0) (Icc 0 h) t := by
    intro t ht
    have hdt : HasDerivAt (fun t : ℝ=>t • d 0) (d 0) t := by
      simpa only [one_smul] using (hasDerivAt_id t).smul_const (d 0)
    exact ((hf t ht).sub hdt).hasDerivWithinAt
  have hbd : ∀ t∈Ico 0 h,‖d t-d 0‖≤B*h := by
    intro t ht
    exact (hvel t (Ico_subset_Icc_self ht)).trans
      (mul_le_mul_of_nonneg_left ht.2.le hB)
  have he := norm_image_sub_le_of_norm_deriv_le_segment' hF hbd h ⟨hh.le,le_rfl⟩
  have hErr : ‖(f h-f 0)-h • d 0‖≤B*h*h := by
    have hEq : (f h-f 0)-h • d 0=F h-F 0 := by dsimp [F];rw [zero_smul,sub_zero];abel
    rw [hEq]
    simpa only [sub_zero] using he
  have hEq : h⁻¹ • (f h-f 0)-d 0=h⁻¹ • ((f h-f 0)-h • d 0) := by
    simp only [smul_sub,smul_smul,inv_mul_cancel₀ hh.ne',one_smul]
  rw [hEq,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh)]
  calc
    h⁻¹*‖f h-f 0-h • d 0‖≤h⁻¹*(B*h*h) :=
      mul_le_mul_of_nonneg_left hErr (inv_nonneg.mpr hh.le)
    _=B*h*(h⁻¹*h) := by ring
    _=B*h := by rw [inv_mul_cancel₀ hh.ne',mul_one]

omit [SimplyConnectedSpace M] in
private theorem abstractJetLocalEvaluationContinuous
    (hAct : Continuous (fun z : K×M=>(σ z.1).base z.2))
    (a : K) (i j : I) (q : (A.chart i).target)
    (hja : (σ a).base ((A.chart i).symm q.val)∈(A.chart j).source)
    (w : Vec (Fin n)) :
    ContinuousAt (fun g=>fderiv ℝ (abstractIsometryCoordinateMap A (σ g).base i j) q.val w) a := by
  by_cases hw : w=0
  · subst w
    simpa only [map_zero] using (continuousAt_const : ContinuousAt (fun _ : K=>(0:Vec (Fin n))) a)
  let f := fun g : K=>abstractIsometryCoordinateMap A (σ g).base i j
  let y := f a q.val
  let Ψ := fun z : K×Vec (Fin n)=>(σ z.1).base ((A.chart i).symm z.2)
  have hy : y∈(A.chart j).target := (A.chart j).map_source hja
  obtain ⟨ri,hri,hriS⟩ := Metric.mem_nhds_iff.mp ((A.chart i).open_target.mem_nhds q.property)
  obtain ⟨rj,hrj,hrjS⟩ := Metric.mem_nhds_iff.mp ((A.chart j).open_target.mem_nhds hy)
  let S := Metric.closedBall q.val (ri/2)
  let T := Metric.closedBall y (rj/2)
  have hSsub : S⊆(A.chart i).target := fun z hz=>
    hriS (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (by linarith)))
  have hTsub : T⊆(A.chart j).target := fun z hz=>
    hrjS (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (by linarith)))
  have hqS : q.val∈S := Metric.mem_closedBall_self (by linarith)
  have hyT : y∈T := Metric.mem_closedBall_self (by linarith)
  obtain ⟨ci,Ci,Bi,hci,hCi,hBi,hbi⟩ := abstractJetLocalCompactBounds A i S
    (isCompact_closedBall _ _) hSsub q.val hqS w hw
  obtain ⟨cj,Cj,Bj,hcj,hCj,hBj,hbj⟩ := abstractJetLocalCompactBounds A j T
    (isCompact_closedBall _ _) hTsub y hyT w hw
  have hiC : ContinuousAt (A.chart i).symm q.val :=
    ((A.chart i).continuousOn_invFun q.val q.property).continuousAt
      ((A.chart i).open_target.mem_nhds q.property)
  have hiInv : ContinuousAt (fun z : K×Vec (Fin n)=>(A.chart i).symm z.2) (a,q.val) :=
    hiC.comp (f:=fun z : K×Vec (Fin n)=>z.2) continuous_snd.continuousAt
  have hiPair : ContinuousAt (fun z : K×Vec (Fin n)=>(z.1,(A.chart i).symm z.2))
      (a,q.val) := continuous_fst.continuousAt.prodMk hiInv
  have hΨ : ContinuousAt Ψ (a,q.val) := hAct.continuousAt.comp hiPair
  have hOut : ContinuousAt (fun z : K×Vec (Fin n)=>f z.1 z.2) (a,q.val) :=
    (((A.chart j).continuousOn_toFun _ hja).continuousAt
      ((A.chart j).open_source.mem_nhds hja)).comp (f:=Ψ) hΨ
  have hnear : ∀ᶠ z : K×Vec (Fin n) in nhds (a,q.val),
      z.2∈S ∧ Ψ z∈(A.chart j).source ∧ f z.1 z.2∈T := by
    filter_upwards [continuous_snd.continuousAt.eventually
      (Metric.closedBall_mem_nhds q.val (by linarith : 0<ri/2)),
      hΨ.eventually ((A.chart j).open_source.mem_nhds hja),
      hOut.eventually (Metric.closedBall_mem_nhds y (by linarith : 0<rj/2))] with z hz hj ht
    exact ⟨hz,hj,ht⟩
  rw [nhds_prod_eq] at hnear
  obtain ⟨Pg,hPg,Px,hPx,hcross⟩ := Filter.eventually_prod_iff.mp hnear
  have haPg : Pg a := hPg.self_of_nhds
  let l := fun t : ℝ=>q.val+t • w
  have hl (t : ℝ) : HasDerivAt l w t := affineHasDerivAt q.val w t
  have hl0 : l 0=q.val := by simp [l]
  have hlNear : ∀ᶠ t in nhds 0,Px (l t) :=
    (hl 0).continuousAt.eventually (by rwa [hl0])
  obtain ⟨δ,hδ,hδP⟩ := Metric.mem_nhds_iff.mp hlNear
  let R := Ci/cj
  have hR : 0<R := div_pos hCi hcj
  have hD (g : K) (hg : Pg g) (x : Vec (Fin n)) (hx : Px x) (v : Vec (Fin n)) :
      ‖fderiv ℝ (f g) x v‖≤R*‖v‖ := by
    obtain ⟨hs,hj,ht⟩ := hcross hg hx
    have he := (σ g).normPreserving i j x v (hSsub hs) hj
    change A.norm j (f g x) (fderiv ℝ (f g) x v)=A.norm i x v at he
    have h₁ := (hbj (f g x) ht (fderiv ℝ (f g) x v)).1
    have h₂ := (hbi x hs v).2.1
    rw [he] at h₁
    apply (le_of_mul_le_mul_left _ hcj)
    calc
      cj*‖fderiv ℝ (f g) x v‖≤Ci*‖v‖:=h₁.trans h₂
      _=cj*(R*‖v‖):=by dsimp [R];field_simp [hcj.ne']
  let B := 2*Bj*(R*‖w‖)^2+R*(2*Bi*‖w‖^2)
  have hB : 0≤B := by dsimp [B];positivity
  have hDD (g : K) (hg : Pg g) (x : Vec (Fin n)) (hx : Px x) :
      ‖(fderiv ℝ (fderiv ℝ (f g)) x w) w‖≤B := by
    obtain ⟨hs,hj,ht⟩ := hcross hg hx
    let D := fderiv ℝ (f g) x
    let P := spray (abstractAtlasEnergy A i) x w
    let Q := spray (abstractAtlasEnergy A j) (f g x) (D w)
    have hwD : D w≠0 := fun h=>hw (abstractIsometryCoordinateDerivativeInjective A
      (σ g) i j x (hSsub hs) hj (by simpa only [map_zero] using h))
    have hP : ‖P‖≤Bi*‖w‖^2 := (hbi x hs w).2.2 hw
    have hQ : ‖Q‖≤Bj*‖D w‖^2 := (hbj (f g x) ht (D w)).2.2 hwD
    have hD_w : ‖D w‖≤R*‖w‖ := hD g hg x hx w
    have hDx : ‖D ((-2:ℝ) • P)‖≤R*(2*Bi*‖w‖^2) := by
      calc
        ‖D ((-2:ℝ) • P)‖≤R*‖(-2:ℝ) • P‖:=hD g hg x hx _
        _=R*(2*‖P‖):=by rw [norm_smul];norm_num
        _≤R*(2*Bi*‖w‖^2):=mul_le_mul_of_nonneg_left
          (by linarith [mul_le_mul_of_nonneg_left hP (by norm_num : 0≤(2:ℝ))]) hR.le
    have hQ' : ‖(-2:ℝ) • Q‖≤2*Bj*(R*‖w‖)^2 := by
      rw [norm_smul]
      norm_num
      have hsq : ‖D w‖^2≤(R*‖w‖)^2 :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hR.le (norm_nonneg w))).mpr hD_w
      calc
        2*‖Q‖≤2*(Bj*‖D w‖^2):=mul_le_mul_of_nonneg_left hQ (by norm_num)
        _≤2*Bj*(R*‖w‖)^2:=by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hBj.le) (by norm_num)
    have he := abstractJetLocalIsometrySprayPointwise A (σ g) i j x w (hSsub hs) hw hj
    change (-2:ℝ) • Q=(fderiv ℝ (fderiv ℝ (f g)) x w) w+D ((-2:ℝ) • P) at he
    have he' : (fderiv ℝ (fderiv ℝ (f g)) x w) w =
        (-2:ℝ) • Q-D ((-2:ℝ) • P) := eq_sub_of_add_eq he.symm
    rw [he']
    exact (norm_sub_le _ _).trans (add_le_add hQ' hDx)
  let d := fun g : K=>fun t : ℝ=>fderiv ℝ (f g) (l t) w
  have hFD (g : K) (hg : Pg g) (t : ℝ) (ht : Px (l t)) :
      HasDerivAt (fun t=>f g (l t)) (d g t) t := by
    obtain ⟨hs,hj,hy⟩ := hcross hg ht
    exact ((σ g).smoothF i j (l t) (hSsub hs) hj).differentiableAt
      (by simp) |>.hasFDerivAt.comp_hasDerivAt t (hl t)
  have hDDer (g : K) (hg : Pg g) (t : ℝ) (ht : Px (l t)) :
      HasDerivAt (d g) ((fderiv ℝ (fderiv ℝ (f g)) (l t) w) w) t := by
    obtain ⟨hs,hj,hy⟩ := hcross hg ht
    have hSmooth : ContDiffAt ℝ ∞ (f g) (l t) := (σ g).smoothF i j (l t) (hSsub hs) hj
    have horder : (1:WithTop ℕ∞)+1≤∞ := by
      change ((1+1:ℕ∞):WithTop ℕ∞)≤((⊤:ℕ∞):WithTop ℕ∞)
      exact WithTop.coe_le_coe.mpr (le_top : (1+1:ℕ∞)≤⊤)
    have hFDiff : DifferentiableAt ℝ (fderiv ℝ (f g)) (l t) :=
      (ContDiffAt.fderiv_right hSmooth horder).differentiableAt_one
    have hd := hFDiff.hasFDerivAt.comp_hasDerivAt t (hl t)
    exact (ContinuousLinearMap.apply ℝ (Vec (Fin n)) w).hasFDerivAt.comp_hasDerivAt t hd
  have hEval (x : Vec (Fin n)) (hx : Px x) : ContinuousAt (fun g=>f g x) a := by
    obtain ⟨hs,hj,hy⟩ := hcross haPg hx
    have h₀ : ContinuousAt (fun g : K=>(σ g).base ((A.chart i).symm x)) a :=
      hAct.continuousAt.comp (continuous_id.prodMk continuous_const).continuousAt
    exact (((A.chart j).continuousOn_toFun _ hj).continuousAt
      ((A.chart j).open_source.mem_nhds hj)).comp
        (f:=fun g : K=>(σ g).base ((A.chart i).symm x)) h₀
  have hx0 : Px (l 0) := hlNear.self_of_nhds
  change ContinuousAt (fun g=>fderiv ℝ (f g) q.val w) a
  have heLine : (fun g=>fderiv ℝ (f g) q.val w)=(fun g=>d g 0) := by
    funext g
    change fderiv ℝ (f g) q.val w=fderiv ℝ (f g) (l 0) w
    rw [hl0]
  rw [heLine]
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  let h := min (δ/2) (ε/(4*(B+1)))
  have hh : 0<h := lt_min (by positivity) (by positivity)
  have hhδ : h<δ := (min_le_left _ _).trans_lt (by linarith)
  have hBh : B*h<ε/3 := by
    have hle := min_le_right (δ/2) (ε/(4*(B+1)))
    have he : h≤ε/(4*(B+1)) := hle
    have he' := (le_div_iff₀ (show 0<4*(B+1) by positivity)).mp he
    nlinarith [mul_nonneg hB hh.le]
  have hPxInt (t : ℝ) (ht : t∈Icc 0 h) : Px (l t) := by
    apply hδP
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact ht.2.trans_lt hhδ
  let Qh := fun g : K=>h⁻¹ • (f g (l h)-f g (l 0))
  have hQh : ContinuousAt Qh a :=
    ((hEval (l h) (hPxInt h ⟨hh.le,le_rfl⟩)).sub (hEval (l 0) hx0)).const_smul _
  have hErr (g : K) (hg : Pg g) : ‖Qh g-d g 0‖≤B*h :=
    abstractJetFiniteDifferenceEstimate (fun t=>f g (l t)) (d g)
      (fun t=> (fderiv ℝ (fderiv ℝ (f g)) (l t) w) w) h B hh hB
      (fun t ht=>hFD g hg t (hPxInt t ht))
      (fun t ht=>hDDer g hg t (hPxInt t ht))
      (fun t ht=>hDD g hg (l t) (hPxInt t ht))
  have hQnear := hQh.eventually (Metric.ball_mem_nhds (Qh a) (show 0<ε/3 by positivity))
  filter_upwards [hPg,hQnear] with g hg hgQ
  have he₁ : dist (d g 0) (Qh g)<ε/3 := by
    rw [dist_comm,dist_eq_norm]
    exact (hErr g hg).trans_lt hBh
  have he₂ : dist (Qh a) (d a 0)<ε/3 := by
    rw [dist_eq_norm]
    exact (hErr a haPg).trans_lt hBh
  have he₃ := dist_triangle (d g 0) (Qh g) (d a 0)
  have he₄ := dist_triangle (Qh g) (Qh a) (d a 0)
  linarith


/- The original global hypotheses are retained verbatim. The local estimate
   proves the stronger result and intentionally does not invoke them. -/
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem abstractActualIsometryJetContinuous
    (hn : 2≤n) (hK : AbstractAtlasConstantFlag A 1)
    (hAct : Continuous (fun z : K×M=>(σ z.1).base z.2))
    (a : K) (i j : I) (q : (A.chart i).target)
    (hja : (σ a).base ((A.chart i).symm q.val)∈(A.chart j).source) :
    ContinuousAt (fun g=>fderiv ℝ (abstractIsometryCoordinateMap A (σ g).base i j) q.val) a := by
  let L := fun g=>fderiv ℝ (abstractIsometryCoordinateMap A (σ g).base i j) q.val
  have hc : ContinuousAt (fun g k=>L g (localBasis k)) a := continuousAt_pi.mpr
    (fun k=>abstractJetLocalEvaluationContinuous A σ hAct a i j q hja (localBasis k))
  have h := (abstractActualJetColumnsCLM n).continuous.continuousAt.comp hc
  have he : (fun g=>abstractActualJetColumnsCLM n (fun k=>L g (localBasis k)))=L :=
    funext (fun g=>abstractActualJetColumnsReconstruct (L g))
  change ContinuousAt (fun g=>abstractActualJetColumnsCLM n (fun k=>L g (localBasis k))) a at h
  rw [he] at h
  exact h

end
end HomogeneousRanders
