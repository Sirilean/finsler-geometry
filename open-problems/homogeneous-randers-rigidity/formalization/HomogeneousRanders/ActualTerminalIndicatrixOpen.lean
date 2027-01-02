import HomogeneousRanders.ActualIndicatrixAngularChart

/-! At a common actual first time, the terminal velocity map
is locally onto the true target indicatrix. Use the original
angular chart and its exact inverse. The terminal Jacobi
derivative is injective, and both angular spaces have dimension
n-1, so the ordinary inverse function theorem applies. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology Set
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1500000
attribute [local instance] angularNormedSpace

theorem actualTerminalVelocityLocallyOnto {n : ℕ} (hn : 2≤n)
    (F : SphereMetric (Fin (n+1))) (hflag : ScalarFlag n F)
    (P : ActualUnitFlowFamily F hflag.1) (x z : Vec (Fin (n+1)))
    (hx : OnSphere x) (hz : OnSphere z) (T : ℝ)
    (hCommon : ∀ u : BoundaryUnitIndicatrix F x,
      FirstConjugateAt n F (fun r=>(P.flow (x,u.val) r).1) T ∧ (P.flow (x,u.val) T).1=z)
    (y : BoundaryUnitIndicatrix F x) :
    let terminal := actualBoundaryTerminalVelocity F x z hx T P.flow P.unitInvariant (fun u=>(hCommon u).2)
    ∀ᶠ w in nhds (terminal y),w∈Set.range terminal := by
  let terminal := actualBoundaryTerminalVelocity F x z hx T P.flow P.unitInvariant (fun u=>(hCommon u).2)
  let Y := terminal y
  let K := actualAngularSubmodule F x y.val
  let K' := actualAngularSubmodule F z Y.val
  letI : NormedSpace ℝ K := angularNormedSpace F x y.val
  letI : NormedSpace ℝ K' := angularNormedSpace F z Y.val
  let c := actualAngularChartRaw F x y
  let C := fun p : K=> (⟨c p,(actualAngularChartRawUnit F x hx y p).2⟩ : BoundaryUnitIndicatrix F x)
  let V := fun p : K=> (terminal (C p)).val
  have hC0 : C 0=y := Subtype.ext (actualAngularChartCenter F x y)
  have hV0 : V 0=Y.val := by simp [V,hC0,Y]
  have hVc : ContDiff ℝ 1 V := by
    change ContDiff ℝ 1 (fun p : K=>(P.flow (x,c p) T).2)
    exact contDiff_snd.comp ((P.initialSmooth T).comp
      (contDiff_const.prodMk ((actualAngularChartRawSmooth F x hx y).of_le (by simp))))
  have hVd := (hVc.differentiable (by norm_num) 0).hasFDerivAt
  let Q := actualAngularProjection F z hz Y
  let J := actualAngularChartInv F z hz Y
  let g : K → K' := J ∘ V
  have hg0 : g 0=0 := by change J (V 0)=0;rw [hV0];exact actualAngularChartInvCenter F z hz Y
  have hJ := actualAngularChartInvDerivative F z hz Y
  have hgs : ContDiffAt ℝ 1 g 0 := by
    let L := actualAngularFunctional F z Y.val
    let A := actualBoundaryProjection z hz
    have hden : L (A Y.val)≠0 := by
      rw [show A Y.val=⟨Y.val,Y.property.1⟩ from actualBoundaryProjectionInclusion z hz ⟨Y.val,Y.property.1⟩]
      exact ne_of_gt (actualAngularFunctionalPos F z hz Y)
    have hjs : ContDiffAt ℝ 1 J Y.val :=
      by
        have hc : ContDiffAt ℝ 1 (fun _ : Vec (Fin (n+1)) => L ⟨Y.val,Y.property.1⟩) Y.val := contDiffAt_const
        have hd : ContDiffAt ℝ 1 (fun v => L (A v)) Y.val := (L.comp A).contDiff.contDiffAt
        have hq : ContDiffAt ℝ 1 Q Y.val := (ContinuousLinearMap.contDiff (E:=Vec (Fin (n+1))) (F:=↥K') Q).contDiffAt
        exact (hc.div hd hden).smul hq
    have hjv : ContDiffAt ℝ 1 J (V 0) := by rw [hV0];exact hjs
    exact hjv.comp 0 hVc.contDiffAt
  let D : K →L[ℝ] K' := fderiv ℝ g 0
  have hD : D=Q.comp (fderiv ℝ V 0) := by
    change fderiv ℝ g 0=_
    have hJ' : HasFDerivAt J Q (V 0) := by rw [hV0];exact hJ
    exact (HasFDerivAt.comp (E:=↥K) (F:=Vec (Fin (n+1))) (G:=↥K') (f:=V) (g:=J) (0:K) hJ' hVd).fderiv
  have hker : ∀ v : K,D v=0→v=0 := by
    intro v hv
    have hVUnit : ∀ᶠ p in nhds (0:K),(z,V p)∈finslerUnitTangentLocus F :=
      Filter.Eventually.of_forall (fun p=>⟨hz,(terminal (C p)).property.1,(terminal (C p)).property.2⟩)
    obtain ⟨hTang,hNormal⟩ := actualUnitIndicatrixDerivativeNormal F z hz V 0 v hVd.differentiableAt hVUnit
    rw [hV0] at hNormal
    let w : K' := ⟨⟨fderiv ℝ V 0 v,hTang⟩,hNormal⟩
    have hQw : Q (fderiv ℝ V 0 v)=w := actualAngularProjectionInclusion F z hz Y w
    have hw0 : w=0 := by rw [←hQw,←show D v=Q (fderiv ℝ V 0 v) from congrArg (fun M : K→L[ℝ]K'=>M v) hD,hv]
    have hV0' : fderiv ℝ V 0 v=0 := congrArg (fun w : K'=>w.val.val) hw0
    have hroot : ConjugateAt n F (fun r=>(P.flow (x,c 0) r).1) T := (hCommon (C 0)).1.2.1
    have hK : ∀ᶠ p in nhds (0:K),(x,c p)∈finslerUnitTangentLocus F :=
      Filter.Eventually.of_forall (actualAngularChartRawUnit F x hx y)
    have h := actualConjugateEndpointDifferential F hflag (by omega) P x hx c (fun _=>T) 0 v
      ((actualAngularChartRawSmooth F x hx y).differentiable (by simp) 0) (differentiableAt_const T) hK hroot
    have hd0 : fderiv ℝ c 0 v=0 := h.2.2.2 (by simp) hV0'
    unfold c at hd0
    rw [actualAngularChartDerivative F x hx y] at hd0
    apply Subtype.ext
    apply Subtype.ext
    exact hd0
  have hDinj : Function.Injective D := by intro a b h;exact sub_eq_zero.mp (hker (a-b) (by exact (map_sub D.toLinearMap a b).trans (sub_eq_zero.mpr h)))
  have hdim1 := actualAngularFinrank F hflag.1 x hx y
  have hdim2 := actualAngularFinrank F hflag.1 z hz Y
  have hdim : Module.finrank ℝ K=Module.finrank ℝ K' := by exact Nat.add_right_cancel (hdim1.trans hdim2.symm)
  let Dlin : K →ₗ[ℝ] K' := D.toLinearMap
  have hs : Function.Surjective Dlin := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K:=ℝ) (V:=↥K) (V₂:=↥K') (f:=Dlin) hdim).mp hDinj
  have localRight (E H : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
      (f : E → H) (hf : ContDiffAt ℝ 1 f 0) (hb : Function.Bijective (fderiv ℝ f 0)) :
      ∃ j : H → E, ContinuousAt j (f 0) ∧ j (f 0)=0 ∧ ∀ᶠ a in nhds (f 0), f (j a)=a := by
    let A := (LinearEquiv.ofBijective (fderiv ℝ f 0).toLinearMap hb).toContinuousLinearEquiv
    have ha : HasFDerivAt f (A : E →L[ℝ] H) 0 := (hf.differentiableAt le_rfl).hasFDerivAt
    let O := hf.toOpenPartialHomeomorph f ha le_rfl
    have ht : f 0 ∈ O.target := hf.image_mem_toOpenPartialHomeomorph_target ha le_rfl
    refine ⟨O.symm,O.continuousAt_symm ht,O.left_inv (hf.mem_toOpenPartialHomeomorph_source ha le_rfl),?_⟩
    filter_upwards [O.open_target.mem_nhds ht] with a ha'
    exact O.right_inv ha'
  obtain ⟨inv,hinv,hinv0,hright⟩ := localRight K K' g hgs ⟨hDinj,hs⟩
  let B := fun w : BoundaryUnitIndicatrix F z=>J w.val
  have hB0 : B Y=0 := actualAngularChartInvCenter F z hz Y
  have hB : ContinuousAt B Y := (actualAngularChartInvContinuousAt F z hz Y).comp continuous_subtype_val.continuousAt
  have hBtarget : ∀ᶠ w in nhds Y,g (inv (B w))=B w := by
    rw [hg0,←hB0] at hright
    exact hB.eventually hright
  have hinvB : ContinuousAt (inv ∘ B) Y := by
    have hi := hinv
    rw [hg0,←hB0] at hi
    exact hi.comp hB
  let L := actualAngularFunctional F z Y.val
  let Pz := actualBoundaryProjection z hz
  have hYpos : 0<L (Pz Y.val) := by
    rw [show Pz Y.val=⟨Y.val,Y.property.1⟩ from actualBoundaryProjectionInclusion z hz ⟨Y.val,Y.property.1⟩]
    exact actualAngularFunctionalPos F z hz Y
  have hwpos : ∀ᶠ w in nhds Y,0<L (Pz w.val) :=
    (L.continuous.comp (Pz.continuous.comp continuous_subtype_val)).continuousAt.eventually (Ioi_mem_nhds hYpos)
  have hVP : ContinuousAt (fun w : BoundaryUnitIndicatrix F z=>L (Pz (V (inv (B w))))) Y :=
    L.continuous.continuousAt.comp (Pz.continuous.continuousAt.comp
      (hVc.continuous.continuousAt.comp hinvB))
  have hVpos : ∀ᶠ w in nhds Y,0<L (Pz (V (inv (B w)))) := by
    apply hVP.eventually
    change ∀ᶠ r in nhds (L (Pz (V (inv (B Y))))), 0 < r
    rw [hB0,←hg0,hinv0,hV0]
    exact Ioi_mem_nhds hYpos
  filter_upwards [hBtarget,hwpos,hVpos] with w hw hwP hvP
  let a := C (inv (B w))
  have he : g (inv (B w))=B w := hw
  have hPa : Pz (terminal a).val=⟨(terminal a).val,(terminal a).property.1⟩ :=
    actualBoundaryProjectionInclusion z hz ⟨(terminal a).val,(terminal a).property.1⟩
  have hPw : Pz w.val=⟨w.val,w.property.1⟩ := actualBoundaryProjectionInclusion z hz ⟨w.val,w.property.1⟩
  change 0<L (Pz (terminal a).val) at hvP
  rw [hPa] at hvP
  rw [hPw] at hwP
  have he' : J (terminal a).val=J w.val := he
  refine ⟨a,Subtype.ext ?_⟩
  have hA' := actualAngularChartRawInv F z hz Y (terminal a) hvP
  have hW' := actualAngularChartRawInv F z hz Y w hwP
  rw [←hA',←hW']
  exact congrArg (actualAngularChartRaw F z Y) he'

end
end HomogeneousRanders
