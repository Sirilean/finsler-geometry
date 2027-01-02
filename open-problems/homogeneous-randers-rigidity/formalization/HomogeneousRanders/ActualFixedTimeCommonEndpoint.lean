import HomogeneousRanders.ActualConstantFirstPi

/-! Given a genuine common first time already established by the
constant curvature scalar equation, the endpoint differential
vanishes on every angular vector. The actual connected indicatrix
then supplies a common endpoint even when the angular dimension
is one (the two-dimensional sphere). -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology Set

theorem actualFixedConjugateEndpointLocallyConstant {n : ℕ} (hn : 2≤n)
    (F : SphereMetric (Fin (n+1))) (hflag : ScalarFlag n F)
    (P : ActualUnitFlowFamily F hflag.1) (x y : Vec (Fin (n+1)))
    (hx : OnSphere x) (hy : Tangent x y) (hunit : F.F x y=1) (T : ℝ)
    (hCommon : ∀ u : BoundaryUnitIndicatrix F x,
      ConjugateAt n F (fun r=>(P.flow (x,u.val) r).1) T) :
    ∀ᶠ w in nhds y,(x,w)∈finslerUnitTangentLocus F →
      (P.flow (x,w) T).1=(P.flow (x,y) T).1 := by
  let N := fun v : Vec (Fin (n+1))=>(F.F x v)⁻¹ • v
  have hyN : y≠0 := by intro h;rw [h,F.zero x hx] at hunit;norm_num at hunit
  have hf := actualNormFibreSmooth F x y hx hy hyN
  have hnear : ∀ᶠ v in nhds y,0<F.F x v :=
    hf.continuousAt.eventually (by rw [hunit];exact lt_mem_nhds (by norm_num : (0:ℝ)<1))
  obtain ⟨ε,hε,hεF⟩ := Metric.mem_nhds_iff.mp hnear
  filter_upwards [Metric.ball_mem_nhds y hε] with w hw hwu
  let line := fun s : ℝ=>y+s • (w-y)
  let c := N ∘ line
  let E := fun s : ℝ=>(P.flow (x,c s) T).1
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
    have h : ‖w-y‖<ε := by simpa [Metric.mem_ball,dist_eq_norm] using hw
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt h
  have hder : ∀ s∈Icc (0:ℝ) 1,HasDerivAt E 0 s := by
    intro s hs
    have hp := hεF (hball s hs)
    change 0 < F.F x (line s) at hp
    have hvN : line s≠0 := by intro h;rw [h,F.zero x hx] at hp;linarith
    have hf' := actualNormFibreSmooth F x (line s) hx (hlineT s) hvN
    have hN : ContDiffAt ℝ ∞ N (line s) := (hf'.inv (ne_of_gt hp)).smul contDiffAt_id
    have hline : ContDiffAt ℝ ∞ line s := by unfold line;fun_prop
    have hcs := (hN.comp s hline).differentiableAt (by simp)
    have hKs : ∀ᶠ r in nhds s,(x,c r)∈finslerUnitTangentLocus F := by
      filter_upwards [hline.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (hball s hs))] with r hr
      have hpos := hεF hr
      refine ⟨hx,?_,?_⟩
      · change Tangent x ((F.F x (line r))⁻¹ • line r)
        unfold Tangent
        rw [dotSmulRight,show dot x (line r)=0 from hlineT r,mul_zero]
      · change F.F x ((F.F x (line r))⁻¹ • line r)=1
        rw [F.posHomogeneous _ _ _ hx (hlineT r) (inv_pos.mpr hpos),inv_mul_cancel₀ (ne_of_gt hpos)]
    let u : BoundaryUnitIndicatrix F x:=⟨c s,hKs.self_of_nhds.2⟩
    obtain ⟨hD,_,hE,_⟩ := actualConjugateEndpointDifferential F hflag hn P x hx c (fun _=>T)
      s 1 hcs (differentiableAt_const T) hKs (hCommon u)
    have hz : fderiv ℝ E s 1=0 := by simpa using hE
    rw [← hz]; exact hD.hasDerivAt
  have hd : ∀ s∈Icc (0:ℝ) 1,DifferentiableAt ℝ E s := fun s hs=>(hder s hs).differentiableAt
  have hb : ∀ s∈Icc (0:ℝ) 1,‖fderiv ℝ E s‖≤(0:ℝ) := by
    intro s hs;rw [(hder s hs).hasFDerivAt.fderiv];simp
  have hh := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_fderiv_le hd hb
    (show (0:ℝ)∈Icc 0 1 by norm_num) (show (1:ℝ)∈Icc 0 1 by norm_num)
  have he : E 1=E 0 := sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (by simpa using hh) (norm_nonneg _)))
  simpa [E,c,line,N,hunit,hwu.2.2] using he

theorem actualFixedConjugateTimeCommonEndpoint {n : ℕ} (hn : 2≤n)
    (F : SphereMetric (Fin (n+1))) (hflag : ScalarFlag n F)
    (P : ActualUnitFlowFamily F hflag.1) (x : Vec (Fin (n+1))) (hx : OnSphere x)
    (T : ℝ) (hCommon : ∀ u : BoundaryUnitIndicatrix F x,
      ConjugateAt n F (fun r=>(P.flow (x,u.val) r).1) T) :
    ∃ z : Vec (Fin (n+1)),OnSphere z ∧ ∀ u : BoundaryUnitIndicatrix F x,(P.flow (x,u.val) T).1=z := by
  letI := actualBoundaryIndicatrixConnected hn F hflag.1 x hx
  let u₀ := Classical.choice (boundaryIndicatrixNonempty (by omega : 1≤n) F hflag.1 x hx)
  let z := (P.flow (x,u₀.val) T).1
  let A : Set (BoundaryUnitIndicatrix F x) := {u | (P.flow (x,u.val) T).1=z}
  have hAc : IsClosed A := isClosed_eq (continuous_fst.comp ((P.initialSmooth T).continuous.comp
    (continuous_const.prodMk continuous_subtype_val))) continuous_const
  have hAo : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    have h := actualFixedConjugateEndpointLocallyConstant hn F hflag P x u.val hx
      u.property.1 u.property.2 T hCommon
    filter_upwards [continuous_subtype_val.continuousAt.eventually h] with v hv
    exact (hv ⟨hx,v.property.1,v.property.2⟩).trans hu
  have hA : A=univ := by
    rcases isClopen_iff.mp (show IsClopen A from ⟨hAc,hAo⟩) with h|h
    · have hu : u₀∈A := rfl
      rw [h] at hu
      exact False.elim hu
    · exact h
  refine ⟨z,(P.unitInvariant (x,u₀.val) ⟨hx,u₀.property.1,u₀.property.2⟩ T).1,?_⟩
  intro u
  have hu : u∈A := by rw [hA];exact mem_univ _
  exact hu

theorem actualConstantFirstTimeGoal : ConstantFirstTimeGoal := by
  intro n hn F hK x hx
  let hflag := constantFlagToScalar F 1 hK
  let P := actualUnitFlowFamily F hflag.1
  have hFirst : ∀ u : BoundaryUnitIndicatrix F x,
    FirstConjugateAt n F (fun r=>(P.flow (x,u.val) r).1) Real.pi :=
    fun u=>actualConstantFirstConjugatePi (by omega) F hK _
      (P.geodesic (x,u.val) ⟨hx,u.property.1,u.property.2⟩).1
  obtain ⟨z,hz,hEnd⟩ := actualFixedConjugateTimeCommonEndpoint (by omega) F hflag P x hx Real.pi
    (fun u=>(hFirst u).2.1)
  have hNo := actualFixedCommonEndpointNoReturn (by omega) F hflag P x z hx hz Real.pi
    Real.pi_pos (fun u=>⟨hFirst u,hEnd u⟩)
  let u₀ := Classical.choice (boundaryIndicatrixNonempty (by omega : 1≤n) F hflag.1 x hx)
  have hzx : z≠x := by rw [←hEnd u₀];exact hNo u₀ Real.pi Real.pi_pos le_rfl
  refine ⟨z,hz,hzx,?_⟩
  intro γ hγ hγ0
  let u : BoundaryUnitIndicatrix F x:=⟨deriv γ 0,by rw [←hγ0];exact (hγ.2.1 0).2⟩
  have h := actualGeodesicIdentifiedWithUnitFlow F hflag.1 P γ hγ
  have hEq : (fun r=>(P.flow (x,u.val) r).1)=γ := by
    funext t;change (P.flow (x,deriv γ 0) t).1=γ t;rw [←hγ0];exact congrArg Prod.fst (h t)
  have h' : FirstConjugateAt n F (fun r=>(P.flow (x,u.val) r).1) Real.pi ∧
      (P.flow (x,u.val) Real.pi).1=z ∧ ∀ t,0<t→t≤Real.pi→(P.flow (x,u.val) t).1≠x :=
    ⟨hFirst u,hEnd u,hNo u⟩
  rw [hEq] at h'
  exact ⟨h'.1,(congrFun hEq Real.pi).symm.trans h'.2.1, fun t ht hle eq => h'.2.2 t ht hle ((congrFun hEq t).trans eq)⟩

end
end HomogeneousRanders
