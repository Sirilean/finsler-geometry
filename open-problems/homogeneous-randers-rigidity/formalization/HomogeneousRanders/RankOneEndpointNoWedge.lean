import HomogeneousRanders.ActualFirstTimeImplicit

/-! C1 rank-one endpoint identity. In coordinates in which the
first variable is the actual conjugate time, the endpoint has
zero derivative in the second variable. Therefore it depends
only on the first variable, and its first derivative (terminal
velocity) also depends only on that first variable. This proves
the angular wedge obstruction without assuming C2 of the first
time or commuting a merely formal pair of derivatives. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set
open scoped ContDiff

theorem c1RectangularEndpointVelocityIndependent
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (E U : ℝ×ℝ→V) (a b r : ℝ) (hr : 0<r)
    (hE : ∀ p∈Ioo (a-r) (a+r) ×ˢ Ioo (b-r) (b+r),
      ∀ v : ℝ×ℝ, HasFDerivAt E (fderiv ℝ E p) p ∧
        fderiv ℝ E p v=v.1 • U p) :
    ∀ p∈Ioo (a-r) (a+r) ×ˢ Ioo (b-r) (b+r), U p=U (p.1,b) := by
  have hb : b∈Ioo (b-r) (b+r) := ⟨by linarith,by linarith⟩
  have hconst : ∀ x∈Ioo (a-r) (a+r),∀ y∈Ioo (b-r) (b+r),E (x,y)=E (x,b) := by
    intro x hx y hy
    let f := fun s : ℝ=>E (x,s)
    have hD : ∀ s∈Ioo (b-r) (b+r),HasDerivAt f 0 s := by
      intro s hs
      have hd := (hE (x,s) ⟨hx,hs⟩ (0,1)).1.comp_hasDerivAt s
        ((hasDerivAt_const s x).prodMk (hasDerivAt_id s))
      rw [(hE (x,s) ⟨hx,hs⟩ (0,1)).2,zero_smul] at hd
      exact hd
    have hd : ∀ s∈Ioo (b-r) (b+r),DifferentiableAt ℝ f s :=
      fun s hs=>(hD s hs).differentiableAt
    have hbound : ∀ s∈Ioo (b-r) (b+r),‖fderiv ℝ f s‖≤(0:ℝ) := by
      intro s hs
      rw [(hD s hs).hasFDerivAt.fderiv]
      simp
    have hnorm := (convex_Ioo (b-r) (b+r)).norm_image_sub_le_of_norm_fderiv_le hd hbound hb hy
    have hz : ‖f y-f b‖=0 := le_antisymm (by simpa using hnorm) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hz)
  intro p hp
  have hline : HasDerivAt (fun x : ℝ=>(x,p.2)) (1,0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hline' : HasDerivAt (fun x : ℝ=>(x,b)) (1,0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 b)
  have h1 := (hE p hp (1,0)).1.comp_hasDerivAt p.1 hline
  have h2 := (hE (p.1,b) ⟨hp.1,hb⟩ (1,0)).1.comp_hasDerivAt p.1 hline'
  rw [(hE p hp (1,0)).2,one_smul] at h1
  rw [(hE (p.1,b) ⟨hp.1,hb⟩ (1,0)).2,one_smul] at h2
  have he : (fun x=>E (x,p.2))=ᶠ[nhds p.1] (fun x=>E (x,b)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hp.1] with x hx
    exact hconst x hx p.2 hp.2
  exact (h1.congr_of_eventuallyEq he.symm).unique h2


/-- Concrete obstruction in a two-parameter angular surface. The
hypothesis is the actual rank-one differential, not the conclusion:
if the first coordinate changes time, the terminal velocity must
have zero derivative in a nonzero tangent direction to the time
level. -/
theorem rankOneEndpointKernelVelocity
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : ℝ×ℝ→ℝ) (E U : ℝ×ℝ→V) (p : ℝ×ℝ)
    (hT : ContDiffAt ℝ 1 T p) (hU : DifferentiableAt ℝ U p)
    (hfirst : fderiv ℝ T p (1,0)≠0)
    (hE : ∀ᶠ q in nhds p,HasFDerivAt E (fderiv ℝ E q) q ∧
      ∀ v : ℝ×ℝ,fderiv ℝ E q v=(fderiv ℝ T q v) • U q) :
    ∃ v : ℝ×ℝ, v.2=1 ∧ fderiv ℝ T p v=0 ∧ fderiv ℝ U p v=0 := by
  let H := fun q : ℝ×ℝ=>(T q,q.2)
  let D := fderiv ℝ H p
  have hs : ContDiffAt ℝ 1 H p := hT.prodMk contDiffAt_snd
  have hd : HasFDerivAt H D p := (hs.differentiableAt (by norm_num)).hasFDerivAt
  have h1 : ∀ v,(D v).1=fderiv ℝ T p v := by
    intro v
    exact congrArg (fun A : (ℝ×ℝ)→L[ℝ]ℝ=>A v)
      (((hasFDerivAt_fst (𝕜:=ℝ) (p:=H p)).comp p hd).unique (hT.differentiableAt (by norm_num)).hasFDerivAt)
  have h2 : ∀ v,(D v).2=v.2 := by
    intro v
    exact congrArg (fun A : (ℝ×ℝ)→L[ℝ]ℝ=>A v)
      (((hasFDerivAt_snd (𝕜:=ℝ) (p:=H p)).comp p hd).unique (hasFDerivAt_snd (p:=p)))
  have hker : ∀ v,D v=0→v=0 := by
    intro v hv
    have hv2 : v.2=0 := by rw [←h2 v,hv];rfl
    have hv1 : fderiv ℝ T p v=0 := by rw [←h1 v,hv];rfl
    have he : v=v.1 • ((1:ℝ),(0:ℝ)) := by ext <;> simp [hv2]
    rw [he,map_smul,smul_eq_mul] at hv1
    have hn := (mul_eq_zero.mp hv1).resolve_right hfirst
    exact Prod.ext hn hv2
  have hi : Function.Injective D := by
    intro v w h
    exact sub_eq_zero.mp (hker (v-w) (by rw [map_sub,h,sub_self]))
  have hsur : Function.Surjective D := LinearMap.injective_iff_surjective.mp hi
  let A := (LinearEquiv.ofBijective D.toLinearMap ⟨hi,hsur⟩).toContinuousLinearEquiv
  have hA : HasFDerivAt H (A:ℝ×ℝ→L[ℝ]ℝ×ℝ) p := hd
  let O := hs.toOpenPartialHomeomorph H hA (by norm_num)
  let L := hs.localInverse hA (by norm_num)
  let q₀ := H p
  have hL : ContDiffAt ℝ 1 L q₀ := hs.to_localInverse hA (by norm_num)
  have hLp : L q₀=p := hs.localInverse_apply_image hA (by norm_num)
  have ht : q₀∈O.target := hs.image_mem_toOpenPartialHomeomorph_target hA (by norm_num)
  have hHO : (O : ℝ×ℝ→ℝ×ℝ)=H := hs.toOpenPartialHomeomorph_coe hA (by norm_num)
  have hnear : ∀ᶠ q in nhds q₀,H (L q)=q := by
    filter_upwards [O.open_target.mem_nhds ht] with q hq
    rw [←hHO]
    exact O.right_inv hq
  obtain ⟨W,hWo,hW0,hWL⟩ := hL.contDiffOn' le_rfl (by norm_num)
  obtain ⟨B,hBo,hBp,hBT⟩ := hT.contDiffOn' le_rfl (by norm_num)
  simp only [Set.insert_eq_of_mem (Set.mem_univ _),Set.univ_inter] at hWL hBT
  have hLB : ∀ᶠ q in nhds q₀,L q∈B := hL.continuousAt.eventually (by rw [hLp]; exact hBo.mem_nhds hBp : B∈nhds (L q₀))
  have hLE : ∀ᶠ q in nhds q₀,HasFDerivAt E (fderiv ℝ E (L q)) (L q) ∧
      ∀ v,fderiv ℝ E (L q) v=(fderiv ℝ T (L q) v) • U (L q) := by
    have htL : Tendsto L (𝓝 q₀) (𝓝 p) := by
      have h : Tendsto L (𝓝 q₀) (𝓝 (L q₀)) := hL.continuousAt
      rwa [hLp] at h
    exact htL.eventually hE
  have hAll : ∀ᶠ q in nhds q₀,q∈W ∧ L q∈B ∧ H (L q)=q ∧
      HasFDerivAt E (fderiv ℝ E (L q)) (L q) ∧
        ∀ v,fderiv ℝ E (L q) v=(fderiv ℝ T (L q) v) • U (L q) := by
    filter_upwards [hWo.mem_nhds hW0,hLB,hnear,hLE] with q hqw hqb hq hqe
    exact ⟨hqw,hqb,hq,hqe⟩
  obtain ⟨Vset,hV,hVo,hVq⟩ := mem_nhds_iff.mp hAll
  have hRect : ∃ r>0,Ioo (q₀.1-r) (q₀.1+r) ×ˢ Ioo (q₀.2-r) (q₀.2+r)⊆Vset := by
    obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hVo.mem_nhds hVq)
    refine ⟨r,hr,?_⟩
    intro q hq
    apply hsub
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,abs_lt,abs_lt]
    exact ⟨⟨by linarith [hq.1.1],by linarith [hq.1.2]⟩,⟨by linarith [hq.2.1],by linarith [hq.2.2]⟩⟩
  obtain ⟨r,hr,hsub⟩ := hRect
  let E' := E ∘ L
  let U' := U ∘ L
  have hReg : ∀ q∈Ioo (q₀.1-r) (q₀.1+r) ×ˢ Ioo (q₀.2-r) (q₀.2+r),
      ∀ v : ℝ×ℝ,HasFDerivAt E' (fderiv ℝ E' q) q ∧
        fderiv ℝ E' q v=v.1 • U' q := by
    intro q hq v
    have hqV := hsub hq
    obtain ⟨hqw,hqb,hqVal,hqe,hqr⟩ := hV hqV
    have hLd := ((hWL.contDiffAt (hWo.mem_nhds hqw)).differentiableAt (by norm_num)).hasFDerivAt
    have hTd := ((hBT.contDiffAt (hBo.mem_nhds hqb)).differentiableAt (by norm_num)).hasFDerivAt
    have hH : (fun w=>T (L w))=ᶠ[nhds q] Prod.fst := by
      filter_upwards [hVo.mem_nhds hqV] with w hw
      exact congrArg Prod.fst (hV hw).2.2.1
    have hcomp := hTd.comp q hLd
    have hval := congrArg (fun X : (ℝ×ℝ)→L[ℝ]ℝ=>X v)
      ((hcomp.congr_of_eventuallyEq hH.symm).unique hasFDerivAt_fst)
    have hD' := hqe.comp q hLd
    rw [hD'.fderiv]
    refine ⟨hD',?_⟩
    change fderiv ℝ E (L q) (fderiv ℝ L q v)=v.1 • U (L q)
    change fderiv ℝ T (L q) (fderiv ℝ L q v)=v.1 at hval
    rw [hqr,hval]
  have hUconst := c1RectangularEndpointVelocityIndependent E' U' q₀.1 q₀.2 r hr hReg
  have hline : ∀ᶠ t in nhds q₀.2,U' (q₀.1,t)=U' q₀ := by
    filter_upwards [isOpen_Ioo.mem_nhds (show q₀.2∈Ioo (q₀.2-r) (q₀.2+r) from ⟨by linarith,by linarith⟩)] with t ht'
    exact hUconst _ ⟨⟨by linarith,by linarith⟩,ht'⟩
  let v := fderiv ℝ L q₀ (0,1)
  have hL0 := (hL.differentiableAt (by norm_num)).hasFDerivAt
  have hlineD : HasDerivAt (fun t : ℝ=>(q₀.1,t)) (0,1) q₀.2 :=
    (hasDerivAt_const q₀.2 q₀.1).prodMk (hasDerivAt_id q₀.2)
  have hLv := hL0.comp_hasDerivAt q₀.2 hlineD
  have hHL : HasFDerivAt (H ∘ L) (D.comp (fderiv ℝ L q₀)) q₀ := by
    rw [←hLp] at hd
    exact hd.comp q₀ hL0
  have hh := congrArg (fun X : (ℝ×ℝ)→L[ℝ]ℝ×ℝ=>X (0,1))
    ((hHL.congr_of_eventuallyEq (show id =ᶠ[𝓝 q₀] H ∘ L from EventuallyEq.symm hnear)).unique (hasFDerivAt_id q₀))
  change D v=(0,1) at hh
  have hv2 : v.2=1 := by rw [←h2 v,hh]
  have hvT : fderiv ℝ T p v=0 := by rw [←h1 v,hh]
  have hUd := hU.hasFDerivAt
  rw [←hLp] at hUd
  have hder := hUd.comp_hasDerivAt q₀.2 hLv
  have hzero := (hder.congr_of_eventuallyEq (show (fun _ => U' q₀) =ᶠ[𝓝 q₀.2] U ∘ L ∘ Prod.mk (T p) from EventuallyEq.symm hline)).unique (hasDerivAt_const q₀.2 (U' q₀))
  rw [hLp] at hzero
  exact ⟨v,hv2,hvT,hzero⟩

end
end HomogeneousRanders
