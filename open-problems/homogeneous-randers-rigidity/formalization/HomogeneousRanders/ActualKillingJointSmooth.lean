import HomogeneousRanders.ActualKillingAveragedInverse

/-! The original separately smooth one-parameter isometry action
has a genuinely jointly smooth germ. Recover it from the local
inverse of a normalized short-time average and the exact shifted
kernel identity. No assumption of joint differentiability is added. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set MeasureTheory
open scoped ContDiff

theorem actualKillingChartOrbitContinuousAt {n : ℕ} (hn : 1<n)
    {F : SphereMetric (Fin (n+1))} (X : KillingVariation F)
    (C : SphereChart (Fin (n+1)) n) (q₀ : Vec (Fin n)) (hq : q₀∈C.U) :
    ContinuousAt (fun p : ℝ×Vec (Fin n)=>(X.flow p.1).f (C.X p.2)) (0,q₀) := by
  classical
  let x : RoundSphereType n := ⟨C.X q₀,C.sphereImage q₀ hq⟩
  let Z := fun q : Vec (Fin n)=>if h:q∈C.U then
    (⟨C.X q,C.sphereImage q h⟩ : RoundSphereType n) else x
  have hZ : ContinuousAt Z q₀ := by
    apply tendsto_subtype_rng.mpr
    have he : (fun q=>(Z q).val)=ᶠ[nhds q₀] C.X := by
      filter_upwards [C.openU.mem_nhds hq] with q hq'
      simp [Z,hq']
    exact (C.smoothX.contDiffAt (C.openU.mem_nhds hq)).continuousAt.congr_of_eventuallyEq he
  letI := actualIsometryGroupTopology F
  let P := actualUnitFlowFamily F (actualRoundSphereAtlas n)
  let hS := actualArbitrarySphereUniformShortNonconjugate F
  have hs : ContinuousAt Prod.snd ((0:ℝ),q₀) := continuous_snd.continuousAt
  have ht : ContinuousAt Prod.fst ((0:ℝ),q₀) := continuous_fst.continuousAt
  have hA := (actualIsometryGroup_action_continuous hn P hS).continuousAt.comp
    (((actualKillingGroupCurveContinuous X).continuousAt.comp ht).prodMk
      (hZ.comp hs))
  have hC := continuous_subtype_val.continuousAt.comp hA
  apply hC.congr_of_eventuallyEq
  filter_upwards [hs.eventually (C.openU.mem_nhds hq)] with p hp
  change p.2 ∈ C.U at hp
  simp [Z,hp,actualKillingGroupCurve,actualSpherePermutation]

theorem actualKillingJointSmoothInChartAtZero {n : ℕ} (hn : 1<n)
    {F : SphereMetric (Fin (n+1))} (X : KillingVariation F)
    (C : SphereChart (Fin (n+1)) n) (q₀ : Vec (Fin n)) (hq : q₀∈C.U) :
    ContDiffAt ℝ ∞ (fun p : ℝ×Vec (Fin n)=>(X.flow p.1).f (C.X p.2)) (0,q₀) := by
  let p₀ := C.X q₀
  have hp₀ : OnSphere p₀ := C.sphereImage q₀ hq
  obtain ⟨θ,Ψ,hθ,hΨ,hFormula⟩ := actualKillingSmoothLocalJetFormula hn X p₀ hp₀
  obtain ⟨Z,hZ,hZeq⟩ := actualOpenSmoothRepresentative C.X q₀
    (by
      filter_upwards [C.openU.mem_nhds hq] with q h
      exact C.smoothX.contDiffAt (C.openU.mem_nhds h))
  let Q := fderiv ℝ C.Y p₀
  let ψ := fun p : Vec (Fin n)×KillingJetParameter n=>Q (Ψ (Z p.1,p.2))
  have hψ : ContDiff ℝ ∞ ψ := Q.contDiff.comp
    (hΨ.comp ((hZ.comp contDiff_fst).prodMk contDiff_snd))
  have hF : ∀ᶠ q in nhds q₀, q∈C.U ∧ ∀ s,ψ (q,θ s)=Q ((X.flow s).f (C.X q)) := by
    have hcx := (C.smoothX.contDiffAt (C.openU.mem_nhds hq)).continuousAt
    filter_upwards [C.openU.mem_nhds hq,hZeq,hcx.eventually hFormula] with q hq' he hf
    refine ⟨hq',fun s=>?_⟩
    simp [ψ,he,←hf (C.sphereImage q hq') s]
  have hId : fderiv ℝ (fun q=>ψ (q,θ 0)) q₀=ContinuousLinearMap.id ℝ _ := by
    have he : (fun q=>ψ (q,θ 0))=ᶠ[nhds q₀](fun q=>Q (C.X q)) := by
      filter_upwards [hF] with q hq'
      rw [hq'.2 0,X.initial (C.X q) (C.sphereImage q hq'.1)]
    rw [he.fderiv_eq]
    have hD := Q.hasFDerivAt.comp q₀
      ((C.smoothX.contDiffAt (C.openU.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
    change fderiv ℝ (Q ∘ C.X) q₀ = _
    rw [hD.fderiv]
    ext v : 1
    exact chartDifferentialLeftInverse C q₀ v hq
  obtain ⟨ε,hε,ρ,hρ,hpos,hsupp,hint,hA,g,hg,hg₀,hgInv⟩ :=
    actualAverageDerivativeNearIdentity θ hθ ψ hψ q₀ hId
  let A := fun q=>∫ r in Icc (-2*ε) (2*ε),ρ r • ψ (q,θ r)
  let K := fun p : ℝ×Vec (Fin n)=>∫ r in Icc (-2*ε) (2*ε),ρ (r-p.1) • ψ (p.2,θ r)
  have hK : ContDiff ℝ ∞ K := actualFiniteJetTimeConvolutionSmooth (-2*ε) (2*ε) θ hθ ψ hψ ρ hρ
  have hK₀ : K (0,q₀)=A q₀ := by simp [K,A]
  let B := fun p : ℝ×Vec (Fin n)=>(X.flow p.1).f (C.X p.2)
  let b := fun p=>C.Y (B p)
  have hB := actualKillingChartOrbitContinuousAt hn X C q₀ hq
  have hB0 : B (0,q₀)=p₀ := X.initial p₀ hp₀
  have hpImg : p₀∈C.X '' C.U := ⟨q₀,hq,rfl⟩
  have hY := C.smoothY.contDiffAt (C.YdomainOpen.mem_nhds (C.imageInYdomain hpImg))
  have hbc : ContinuousAt b (0,q₀) := by
    rw [←hB0] at hY
    exact hY.continuousAt.comp hB
  have hb0 : b (0,q₀)=q₀ := by unfold b;rw [hB0,C.leftInverse q₀ hq]
  obtain ⟨V,hV,hCV⟩ := C.relativelyOpen
  have hpV : p₀∈V := by rw [hCV] at hpImg;exact hpImg.1
  have hNear : ∀ᶠ p : ℝ×Vec (Fin n) in nhds (0,q₀),B p∈C.X '' C.U := by
    have ht : Tendsto B (𝓝 (0,q₀)) (𝓝 p₀) := by rw [←hB0];exact hB
    filter_upwards [ht.eventually (hV.mem_nhds hpV),
      continuousAt_snd.eventually (C.openU.mem_nhds hq)] with p hV' hU'
    rw [hCV]
    exact ⟨hV',(X.flow p.1).intoSphere _ (C.sphereImage _ hU')⟩
  have hBk : ∀ᶠ p in nhds (0,q₀),A (b p)=K p := by
    have htime : ∀ᶠ p : ℝ×Vec (Fin n) in nhds (0,q₀),|p.1|<ε := by
      exact (continuous_abs.comp continuous_fst).continuousAt.eventually (gt_mem_nhds (by simpa using hε : |((0:ℝ),q₀).1|<ε))
    have hbF : ∀ᶠ p in nhds (0,q₀),b p∈C.U ∧ ∀ s,ψ (b p,θ s)=Q ((X.flow s).f (C.X (b p))) :=
      (show Tendsto b (𝓝 (0,q₀)) (𝓝 q₀) from by have h := hbc.tendsto; rw [hb0] at h; exact h).eventually hF
    filter_upwards [htime,continuousAt_snd.eventually hF,hbF,hNear] with p ht hq' hb' hB'
    have hInv : C.X (b p)=B p := C.rightInverse _ hB'
    have hleft : A (b p)=∫ r in Icc (-2*ε) (2*ε),ρ r • Q ((X.flow r).f (B p)) := by
      unfold A
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun r=>by dsimp only; rw [hb'.2 r,hInv])
    have hright : K p=∫ r in Icc (-2*ε) (2*ε),ρ (r-p.1) • Q ((X.flow r).f (C.X p.2)) := by
      unfold K
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun r=>by dsimp only; rw [hq'.2 r])
    rw [hleft,hright]
    have hShift := actualKillingTimeKernelWindow X ρ ε hε hsupp p.1 ht (C.X p.2) (C.sphereImage _ hq'.1)
    -- Apply the genuine fixed linear projection; all integrands are
    -- continuous on the compact time interval because each orbit is smooth.
    have hl : IntegrableOn (fun r=>ρ r • (X.flow r).f (B p)) (Icc (-2*ε) (2*ε)) volume :=
      (hρ.continuous.smul (X.smoothOrbit _ ((X.flow p.1).intoSphere _ (C.sphereImage _ hq'.1))).continuous).continuousOn.integrableOn_compact isCompact_Icc
    have hr : IntegrableOn (fun r=>ρ (r-p.1) • (X.flow r).f (C.X p.2))
        (Icc (-2*ε) (2*ε)) volume :=
      ((hρ.continuous.comp (continuous_id.sub continuous_const)).smul
        (X.smoothOrbit _ (C.sphereImage _ hq'.1)).continuous).continuousOn.integrableOn_compact isCompact_Icc
    have hh := congrArg Q hShift
    unfold B at hl
    rw [←Q.integral_comp_comm hl,←Q.integral_comp_comm hr] at hh
    simpa [B,map_smul] using hh
  have hbInv : b=ᶠ[nhds (0,q₀)] (fun p=>g (K p)) := by
    have hbG : ∀ᶠ p in nhds (0,q₀),g (A (b p))=b p := hbc.eventually (by rwa [hb0])
    filter_upwards [hBk,hbG] with p hp he
    rw [←hp,he]
  have hbs : ContDiffAt ℝ ∞ b (0,q₀) := by
    change ContDiffAt ℝ ∞ g (A q₀) at hg
    rw [←hK₀] at hg
    exact (hg.comp _ hK.contDiffAt).congr_of_eventuallyEq hbInv
  have hCs := C.smoothX.contDiffAt (C.openU.mem_nhds hq)
  rw [←hb0] at hCs
  have he : (fun p=>C.X (b p))=ᶠ[nhds (0,q₀)] B := by
    filter_upwards [hNear] with p hp
    exact C.rightInverse _ hp
  exact (hCs.comp _ hbs).congr_of_eventuallyEq he.symm

theorem actualKillingJointSmoothInChart {n : ℕ} (hn : 1<n)
    {F : SphereMetric (Fin (n+1))} (X : KillingVariation F)
    (C : SphereChart (Fin (n+1)) n) (t : ℝ) (q : Vec (Fin n)) (hq : q∈C.U) :
    ContDiffAt ℝ ∞ (fun p : ℝ×Vec (Fin n)=>(X.flow p.1).f (C.X p.2)) (t,q) := by
  let b := fun p : ℝ×Vec (Fin n)=>(p.1-t,p.2)
  have hb : ContDiffAt ℝ ∞ b (t,q) := by fun_prop
  have h := actualKillingJointSmoothInChartAtZero hn X C q hq
  have hb0 : b (t,q)=(0,q) := by simp [b]
  rw [←hb0] at h
  have h' := (X.flow t).smoothF.contDiffAt.comp _ (h.comp _ hb)
  have he : (fun p : ℝ×Vec (Fin n)=>(X.flow t).f ((X.flow (p.1-t)).f (C.X p.2)))=ᶠ[nhds (t,q)]
      (fun p=>(X.flow p.1).f (C.X p.2)) := by
    filter_upwards [continuousAt_snd.eventually (C.openU.mem_nhds hq)] with p hp
    rw [←X.groupLaw t (p.1-t) _ (C.sphereImage _ hp),show t+(p.1-t)=p.1 by ring]
  exact h'.congr_of_eventuallyEq he.symm

end
end HomogeneousRanders
