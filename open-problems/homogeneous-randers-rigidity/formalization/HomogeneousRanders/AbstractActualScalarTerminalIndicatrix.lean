import HomogeneousRanders.AbstractActualScalarTerminalRadialMap

/-! The actual scalar terminal indicatrix is a genuine homeomorphism.
The radial extension is a local diffeomorphism away from zero,
so its restriction is locally onto the target gauge unit sphere.
Compactness plus connectedness gives global onto, while the
actual negative-time flow gives the inverse. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))
  (i : I) (q : (A.chart i).target)
  (u₀ : AbstractGaugeUnit (abstractAtlasGauge A i q))
  (j : I) (p : (A.chart j).target) (T : ℝ)
  (hEndpoint : ∀ w : Vec (Fin n),w≠0→
    abstractUnitStateBase A (G.flow T (abstractActualRadialInitial A i q u₀ w))=(A.chart j).symm p.val)

def abstractActualScalarTerminalUnit (u : AbstractGaugeUnit (abstractAtlasGauge A i q)) :
    AbstractGaugeUnit (abstractAtlasGauge A j p) :=
  abstractChartReadUnit A j p (G.flow T (abstractChartUnitState A i q u))
    (by
      have hu : u.val≠0 := by intro h;have he:=u.property;rw [h,(abstractAtlasGauge A i q).zeroN] at he;norm_num at he
      have h := hEndpoint u.val hu
      rwa [abstractActualRadialInitialUnit A i q u₀ u] at h)

include hEndpoint

theorem abstractActualScalarTerminalUnitReconstruct (u : AbstractGaugeUnit (abstractAtlasGauge A i q)) :
    abstractChartUnitState A j p (abstractActualScalarTerminalUnit A G i q u₀ j p T hEndpoint u)=
      G.flow T (abstractChartUnitState A i q u) :=
  abstractChartReadUnitReconstruct A j p _ _

theorem abstractActualScalarTerminalUnitContinuous :
    Continuous (abstractActualScalarTerminalUnit A G i q u₀ j p T hEndpoint) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  apply IsInducing.subtypeVal.continuousAt_iff.mpr
  change ContinuousAt (fun u => abstractStateVelocity A j
    (G.flow T (abstractChartUnitState A i q u))) u
  have h : ContinuousAt (abstractStateVelocity A j)
      (G.flow T (abstractChartUnitState A i q u)) :=
    (abstractStatePhaseCoordinatesContinuousAt A j
    (G.flow T (abstractChartUnitState A i q u))
    (by rw [←abstractActualScalarTerminalUnitReconstruct A G i q u₀ j p T hEndpoint u,
      abstractChartUnitStateBase];exact (A.chart j).map_target p.property)).snd
  have hFlow : ContinuousAt (G.flow T) (abstractChartUnitState A i q u) :=
    (abstractActualFlowGlobalC1 A G T (abstractChartUnitState A i q u)).1
  have hVelFlow : ContinuousAt (abstractStateVelocity A j ∘ G.flow T)
      (abstractChartUnitState A i q u) :=
    ContinuousAt.comp (f := G.flow T) (g := abstractStateVelocity A j) h hFlow
  have hUnit : ContinuousAt (abstractChartUnitState A i q) u :=
    (abstractChartUnitStateContinuous A i q).continuousAt
  change ContinuousAt ((abstractStateVelocity A j ∘ G.flow T) ∘ abstractChartUnitState A i q) u
  exact ContinuousAt.comp (f := abstractChartUnitState A i q)
    (g := abstractStateVelocity A j ∘ G.flow T) hVelFlow hUnit

theorem abstractActualScalarTerminalUnitRangeOpen
    (hn : 2≤n) (hK : AbstractAtlasScalarFlag A)
    (hConj : ∀ w : Vec (Fin n),w≠0→AbstractAtlasConjugateAt A
      (fun r=>G.flow r (abstractActualRadialInitial A i q u₀ w)) T) :
    IsOpen (range (abstractActualScalarTerminalUnit A G i q u₀ j p T hEndpoint)) := by
  let N := abstractAtlasGauge A i q
  let P := abstractAtlasGauge A j p
  let R := abstractActualScalarTerminalRadialMap A G i q u₀ j T
  let f := abstractActualScalarTerminalUnit A G i q u₀ j p T hEndpoint
  have hRunit : ∀ u : AbstractGaugeUnit N,R u.val=(f u).val := by
    intro u
    unfold R abstractActualScalarTerminalRadialMap
    rw [u.property,one_smul]
    unfold abstractActualScalarTerminalVelocity f abstractActualScalarTerminalUnit abstractChartReadUnit
    rw [abstractActualRadialInitialUnit A i q u₀ u]
  refine isOpen_iff_mem_nhds.mpr (fun z hz=>?_ )
  obtain ⟨u,rfl⟩ := hz
  have hu : u.val≠0 := by intro h;have he:=u.property;rw [h,N.zeroN] at he;norm_num at he
  have hS : ContDiffAt ℝ 1 R u.val :=
    abstractActualScalarTerminalRadialC1 A G i q u₀ j p T hEndpoint u.val hu
  have hInj : Injective (fderiv ℝ R u.val) :=
    abstractActualScalarTerminalRadialDerivativeInjective A G i q u₀ j p T hEndpoint hn hK hConj u.val hu
  let L := fderiv ℝ R u.val
  let E := (LinearEquiv.ofBijective L.toLinearMap ⟨hInj,LinearMap.injective_iff_surjective.mp hInj⟩).toContinuousLinearEquiv
  have hE : HasFDerivAt R (E:Vec (Fin n)→L[ℝ]Vec (Fin n)) u.val :=
    (hS.differentiableAt (by norm_num)).hasFDerivAt
  let O := hS.toOpenPartialHomeomorph R hE (by norm_num)
  let inv := hS.localInverse hE (by norm_num)
  have hinv : ContDiffAt ℝ 1 inv (R u.val) := hS.to_localInverse hE (by norm_num)
  have hinv0 : inv (R u.val)=u.val := hS.localInverse_apply_image hE (by norm_num)
  have ht : R u.val∈O.target := hS.image_mem_toOpenPartialHomeomorph_target hE (by norm_num)
  have hO : (O : Vec (Fin n)→Vec (Fin n))=R := hS.toOpenPartialHomeomorph_coe hE (by norm_num)
  have ht' : (f u).val∈O.target := by rwa [←hRunit u]
  have hcont : ContinuousAt (inv∘Subtype.val : AbstractGaugeUnit P→Vec (Fin n)) (f u) := by
    have hinv' : ContinuousAt inv (f u).val := by
      rw [←hRunit u]
      exact hinv.continuousAt
    exact hinv'.comp continuous_subtype_val.continuousAt
  have hval : inv (f u).val=u.val := by rw [←hRunit u,hinv0]
  have hNZ : ∀ᶠ z : AbstractGaugeUnit P in nhds (f u),inv z.val≠0 :=
    hcont.eventually_ne (by rw [Function.comp_apply,hval];exact hu)
  filter_upwards [continuous_subtype_val.continuousAt.eventually (O.open_target.mem_nhds ht'),hNZ] with z hz hzn
  have hInv : R (inv z.val)=z.val := by
    rw [←hO]
    exact O.right_inv hz
  have hg : P.N (R (inv z.val)) = N.N (inv z.val) :=
    abstractActualScalarTerminalRadialGauge A G i q u₀ j p T hEndpoint (inv z.val) hzn
  have hzUnit : P.N z.val = 1 := z.property
  rw [hInv,hzUnit] at hg
  let v : AbstractGaugeUnit N := ⟨inv z.val,hg.symm⟩
  refine ⟨v,Subtype.ext ?_⟩
  change (f v).val = z.val
  rw [←hRunit v]
  exact hInv

theorem abstractActualScalarTerminalIndicatrixHomeomorph
    (hn : 2≤n) (hK : AbstractAtlasScalarFlag A)
    (hConj : ∀ w : Vec (Fin n),w≠0→AbstractAtlasConjugateAt A
      (fun r=>G.flow r (abstractActualRadialInitial A i q u₀ w)) T) :
    ∃ H : AbstractGaugeUnit (abstractAtlasGauge A i q) ≃ₜ AbstractGaugeUnit (abstractAtlasGauge A j p),
      (∀ u,abstractChartUnitState A j p (H u)=G.flow T (abstractChartUnitState A i q u)) ∧
      (∀ w,abstractChartUnitState A i q (H.symm w)=G.flow (-T) (abstractChartUnitState A j p w)) := by
  let N := abstractAtlasGauge A i q
  let P := abstractAtlasGauge A j p
  let f := abstractActualScalarTerminalUnit A G i q u₀ j p T hEndpoint
  have hf : Continuous f := abstractActualScalarTerminalUnitContinuous A G i q u₀ j p T hEndpoint
  have hF : ∀ u, abstractChartUnitState A j p (f u)=G.flow T (abstractChartUnitState A i q u) :=
    abstractActualScalarTerminalUnitReconstruct A G i q u₀ j p T hEndpoint
  letI := abstractGaugeUnitCompact (by omega : 1≤n) N
  letI := abstractGaugeUnitPathConnected hn P
  have hClosed : IsClosed (range f) := (isCompact_range hf).isClosed
  have hOpen : IsOpen (range f) :=
    abstractActualScalarTerminalUnitRangeOpen A G i q u₀ j p T hEndpoint hn hK hConj
  have hRange : range f=univ := IsClopen.eq_univ ⟨hClosed,hOpen⟩ ⟨f u₀,u₀,rfl⟩
  have hSurj : Surjective f := by
    intro z
    have hz : z ∈ range f := by rw [hRange]; trivial
    exact hz
  have hBackwardBase : ∀ w : AbstractGaugeUnit P,
      abstractUnitStateBase A (G.flow (-T) (abstractChartUnitState A j p w))=(A.chart i).symm q.val := by
    intro w
    obtain ⟨u,rfl⟩ := hSurj w
    rw [hF u,←G.groupLaw,neg_add_cancel,G.initial,abstractChartUnitStateBase]
  let g := fun w=>abstractChartReadUnit A i q (G.flow (-T) (abstractChartUnitState A j p w)) (hBackwardBase w)
  have hgEq : ∀ w,abstractChartUnitState A i q (g w)=G.flow (-T) (abstractChartUnitState A j p w) :=
    fun w=>abstractChartReadUnitReconstruct A i q _ (hBackwardBase w)
  have hfg : ∀ u,g (f u)=u := by
    intro u;apply abstractChartUnitStateInjective A i q
    rw [hgEq,hF,←G.groupLaw,neg_add_cancel,G.initial]
  have hgf : ∀ w,f (g w)=w := by
    intro w;apply abstractChartUnitStateInjective A j p
    rw [hF,hgEq,←G.groupLaw,add_neg_cancel,G.initial]
  have hgc : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro w
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    change ContinuousAt (fun w=>abstractStateVelocity A i
      (G.flow (-T) (abstractChartUnitState A j p w))) w
    have h : ContinuousAt (abstractStateVelocity A i)
        (G.flow (-T) (abstractChartUnitState A j p w)) :=
      (abstractStatePhaseCoordinatesContinuousAt A i
      (G.flow (-T) (abstractChartUnitState A j p w))
      (by rw [hBackwardBase w];exact (A.chart i).map_target q.property)).snd
    have hFlow : ContinuousAt (G.flow (-T)) (abstractChartUnitState A j p w) :=
      (abstractActualFlowGlobalC1 A G (-T) (abstractChartUnitState A j p w)).1
    have hVelFlow : ContinuousAt (abstractStateVelocity A i ∘ G.flow (-T))
        (abstractChartUnitState A j p w) :=
      ContinuousAt.comp (f := G.flow (-T)) (g := abstractStateVelocity A i) h hFlow
    have hUnit : ContinuousAt (abstractChartUnitState A j p) w :=
      (abstractChartUnitStateContinuous A j p).continuousAt
    change ContinuousAt ((abstractStateVelocity A i ∘ G.flow (-T)) ∘ abstractChartUnitState A j p) w
    exact ContinuousAt.comp (f := abstractChartUnitState A j p)
      (g := abstractStateVelocity A i ∘ G.flow (-T)) hVelFlow hUnit
  exact ⟨⟨⟨f,g,hfg,hgf⟩,hf,hgc⟩,hF,hgEq⟩

end
end HomogeneousRanders
