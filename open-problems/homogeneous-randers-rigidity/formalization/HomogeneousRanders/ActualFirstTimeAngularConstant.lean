import HomogeneousRanders.ActualAngularSecondDirection

/-! The actual first-root differential vanishes in every angular
direction for n≥3. Use two independent true normal directions,
normalize the corresponding affine two-plane to the original
unit indicatrix, and apply the C1 rank-one endpoint obstruction.
The terminal Jacobi derivative forces the nonzero second
parameter of the obstructing vector to vanish, a contradiction. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology Set

def actualTwoAngularSurface {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x y a b : Vec ι) (q : ℝ×ℝ) : Vec ι :=
  let v := y+q.1 • a+q.2 • b
  (F.F x v)⁻¹ • v

theorem actualTwoAngularSurfaceSpec {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x y a b : Vec ι) (hx : OnSphere x)
    (hy : Tangent x y) (ha : Tangent x a) (hb : Tangent x b)
    (hunit : F.F x y=1)
    (haN : fibreHessian F.F x y y a=0) (hbN : fibreHessian F.F x y y b=0) :
    let c := actualTwoAngularSurface F x y a b
    c 0=y ∧ ContDiffAt ℝ ∞ c 0 ∧
      (∀ᶠ q in nhds 0,(x,c q)∈finslerUnitTangentLocus F) ∧
      ∀ v : ℝ×ℝ,fderiv ℝ c 0 v=v.1 • a+v.2 • b := by
  let w := fun q : ℝ×ℝ=>y+q.1 • a+q.2 • b
  let c := actualTwoAngularSurface F x y a b
  have hw0 : w 0=y := by simp [w]
  have hyN : y≠0 := by intro h;rw [h,F.zero x hx] at hunit;norm_num at hunit
  have hw : ContDiff ℝ ∞ w := by unfold w;fun_prop
  have hF := actualNormFibreSmooth F x y hx hy hyN
  have hd : ContDiffAt ℝ ∞ (fun q=>F.F x (w q)) 0 := by rw [←hw0] at hF;exact hF.comp 0 hw.contDiffAt
  have hpos : ∀ᶠ q in nhds 0,0<F.F x (w q) := by
    apply hd.continuousAt.eventually
    change ∀ᶠ z in nhds (F.F x (w 0)), 0 < z
    rw [hw0,hunit]
    exact Ioi_mem_nhds (by norm_num)
  have hc : ContDiffAt ℝ ∞ c 0 := (hd.inv (by rw [hw0,hunit];norm_num)).smul hw.contDiffAt
  have hc0 : c 0=y := by simp [c,actualTwoAngularSurface,hunit]
  have hK : ∀ᶠ q in nhds 0,(x,c q)∈finslerUnitTangentLocus F := by
    filter_upwards [hpos] with q hq
    have hwt : Tangent x (w q) := by unfold Tangent w at *;simp [dotAddRight,dotSmulRight,hy,ha,hb]
    refine ⟨hx,?_,?_⟩
    · change Tangent x ((F.F x (w q))⁻¹ • w q)
      unfold Tangent
      rw [dotSmulRight,hwt,mul_zero]
    · change F.F x ((F.F x (w q))⁻¹ • w q)=1
      rw [F.posHomogeneous _ _ _ hx hwt (inv_pos.mpr hq),inv_mul_cancel₀ (ne_of_gt hq)]
  refine ⟨hc0,hc,hK,?_⟩
  intro v
  let u := v.1 • a+v.2 • b
  have hu : Tangent x u := by unfold Tangent u at *;simp [dotAddRight,dotSmulRight,ha,hb]
  have huN : fibreHessian F.F x y y u=0 := by
    unfold u fibreHessian
    rw [map_add,map_smul,map_smul]
    change v.1*fibreHessian F.F x y y a+v.2*fibreHessian F.F x y y b=0
    rw [haN,hbN,mul_zero,mul_zero,add_zero]
  obtain ⟨hu0,huD,_⟩ := actualAngularCurveSpec F x y u hx hy hu hunit huN
  have hline : HasDerivAt (fun t : ℝ=>t • v) v 0 := by simpa using (hasDerivAt_id (0:ℝ)).smul_const v
  have hdc : HasFDerivAt c (fderiv ℝ c 0) ((0:ℝ) • v) := by rw [zero_smul]; exact (hc.differentiableAt (by simp)).hasFDerivAt
  have hD := hdc.comp_hasDerivAt 0 hline
  have he : (fun t=>c (t • v))=actualAngularCurve F x y u := by
    funext t
    unfold c actualTwoAngularSurface actualAngularCurve u
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_add,smul_smul,add_assoc]
  change HasDerivAt (fun t : ℝ => c (t • v)) (fderiv ℝ c 0 v) 0 at hD
  rw [he] at hD
  simpa using hD.unique huD

theorem actualFirstTimeAngularDerivativeZero {n : ℕ} (hn : 3≤n)
    (F : SphereMetric (Fin (n+1))) (hflag : ScalarFlag n F)
    (P : ActualUnitFlowFamily F hflag.1) (x y a : Vec (Fin (n+1)))
    (hx : OnSphere x) (hy : Tangent x y) (hunit : F.F x y=1)
    (ha : Tangent x a) (haN : fibreHessian F.F x y y a=0)
    (τ : Vec (Fin (n+1))×Vec (Fin (n+1))→ℝ)
    (hτ : ContDiffAt ℝ 1 τ (x,y))
    (hroot : ∀ᶠ z in nhds (x,y),z∈finslerUnitTangentLocus F →
      FirstConjugateAt n F (fun r=>(P.flow z r).1) (τ z)) :
    fderiv ℝ τ (x,y) (0,a)=0 := by
  by_contra hne
  obtain ⟨b,hb,hbN,hbind⟩ := actualAngularSecondDirection hn F hflag.1 x y a hx hy hunit ha haN
  let c := actualTwoAngularSurface F x y a b
  obtain ⟨hc0,hc,hcK,hcD⟩ := actualTwoAngularSurfaceSpec F x y a b hx hy ha hb hunit haN hbN
  let Z := fun q : ℝ×ℝ=>(x,c q)
  let T := τ ∘ Z
  let E := fun q : ℝ×ℝ=>(P.flow (Z q) (T q)).1
  let U := fun q : ℝ×ℝ=>(P.flow (Z q) (T q)).2
  have hZ0 : Z 0=(x,y) := by simp [Z,c,hc0]
  have hZ : ContDiffAt ℝ 1 Z 0 := contDiffAt_const.prodMk (hc.of_le (by simp))
  have hT : ContDiffAt ℝ 1 T 0 := by
    rw [←hZ0] at hτ
    exact hτ.comp 0 hZ
  have hTc : fderiv ℝ T 0 (1,0)=fderiv ℝ τ (x,y) (0,a) := by
    have hZD := (hasFDerivAt_const (𝕜:=ℝ) x (0:ℝ×ℝ)).prodMk (hc.differentiableAt (by simp)).hasFDerivAt
    rw [←hZ0] at hτ ⊢
    have hZD2 : HasFDerivAt Z (fderiv ℝ Z 0) 0 := (hZ.differentiableAt (by norm_num)).hasFDerivAt
    unfold T
    rw [((hτ.differentiableAt (by norm_num)).hasFDerivAt.comp 0 hZD2).fderiv, show fderiv ℝ Z 0 = _ from hZD.fderiv]
    change fderiv ℝ τ (Z 0) (0,fderiv ℝ c 0 (1,0))=_
    unfold c
    rw [hcD]
    simp
  have hroot' : ∀ᶠ q in nhds (0:ℝ×ℝ),FirstConjugateAt n F (fun t=>(P.flow (Z q) t).1) (T q) := by
    have hh := hZ.continuousAt.eventually (by rwa [hZ0] : {z | z∈finslerUnitTangentLocus F →
      FirstConjugateAt n F (fun t=>(P.flow z t).1) (τ z)}∈nhds (Z 0))
    filter_upwards [hh,hcK] with q hq hqu
    exact hq hqu
  obtain ⟨W,hWo,hW0,hWc⟩ := hc.contDiffOn' (show 1 ≤ ∞ by simp) (by simp)
  obtain ⟨B,hBo,hB0,hBT⟩ := hT.contDiffOn' le_rfl (by norm_num)
  obtain ⟨V,hVK,hVo,hV0⟩ := eventually_nhds_iff.mp hcK
  simp only [Set.insert_eq_of_mem (Set.mem_univ _),Set.univ_inter] at hWc hBT
  have hdiff : ∀ᶠ q in nhds (0:ℝ×ℝ),HasFDerivAt E (fderiv ℝ E q) q ∧
      ∀ v : ℝ×ℝ,fderiv ℝ E q v=fderiv ℝ T q v • U q := by
    filter_upwards [hWo.mem_nhds hW0,hBo.mem_nhds hB0,hVo.mem_nhds hV0,hroot'] with q hqw hqb hqv hr
    have hcd := (hWc.contDiffAt (hWo.mem_nhds hqw)).differentiableAt (by norm_num)
    have htd := (hBT.contDiffAt (hBo.mem_nhds hqb)).differentiableAt (by norm_num)
    have hKq : ∀ᶠ p in nhds q, (x,c p) ∈ finslerUnitTangentLocus F := Filter.Eventually.mono (hVo.mem_nhds hqv) (fun p hp => hVK p hp)
    exact ⟨(actualConjugateEndpointDifferential F hflag (by omega) P x hx c T q 0 hcd htd hKq hr.2.1).1,
      fun v=>(actualConjugateEndpointDifferential F hflag (by omega) P x hx c T q v hcd htd hKq hr.2.1).2.2.1⟩
  have hU : DifferentiableAt ℝ U 0 :=
    (actualConjugateEndpointDifferential F hflag (by omega) P x hx c T 0 0
      (hc.differentiableAt (by simp)) (hT.differentiableAt (by norm_num)) hcK
      hroot'.self_of_nhds.2.1).2.1
  obtain ⟨v,hv,hvT,hvU⟩ := rankOneEndpointKernelVelocity T E U 0 hT hU
    (by rwa [hTc]) hdiff
  have hz := (actualConjugateEndpointDifferential F hflag (by omega) P x hx c T 0 v
    (hc.differentiableAt (by simp)) (hT.differentiableAt (by norm_num)) hcK
    hroot'.self_of_nhds.2.1).2.2.2 hvT hvU
  rw [hcD,hv,one_smul] at hz
  have he : b=(-v.1) • a := by rw [neg_smul];exact eq_neg_of_add_eq_zero_right hz
  exact hbind _ he

end
end HomogeneousRanders
