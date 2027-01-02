import HomogeneousRanders.ActualTerminalJacobiDerivative
import HomogeneousRanders.RankOneEndpointNoWedge
import HomogeneousRanders.ActualRadialExponentialDifferential

/-! Differentiation of actual first-conjugate endpoint and terminal
velocity along an arbitrary smooth parametrization of the original
unit indicatrix. The variation is the genuine flow derivative and
its normal Jacobi derivative is injective at the common scalar root. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology Set

theorem actualUnitIndicatrixDerivativeNormal {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : SphereMetric ι) (x : Vec ι) (hx : OnSphere x)
    (c : E→Vec ι) (p v : E) (hc : DifferentiableAt ℝ c p)
    (hK : ∀ᶠ q in nhds p,(x,c q)∈finslerUnitTangentLocus F) :
    Tangent x (fderiv ℝ c p v) ∧
      fibreHessian F.F x (c p) (c p) (fderiv ℝ c p v)=0 := by
  have hpK := hK.self_of_nhds
  let u := fderiv ℝ c p v
  let w := fun s : ℝ=>c (p+s • v)
  have hline : HasDerivAt (fun s : ℝ=>p+s • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p
  have hw : HasDerivAt w u 0 := by
    exact (show HasFDerivAt c (fderiv ℝ c p) (p+(0:ℝ) • v) by simpa using hc.hasFDerivAt).comp_hasDerivAt 0 hline
  have hwK : ∀ᶠ s in nhds 0,(x,w s)∈finslerUnitTangentLocus F := by
    have ht : Tendsto (fun s : ℝ=>p+s • v) (𝓝 0) (𝓝 p) := by simpa [ContinuousAt] using hline.continuousAt
    exact ht.eventually hK
  have hdot := dotCurveDerivativeActual (fun _ : ℝ=>x) w 0 0 u
    (hasDerivAt_const (0:ℝ) x) hw
  have he : (fun s=>dot x (w s))=ᶠ[nhds 0] (fun _=>(0:ℝ)) := by
    filter_upwards [hwK] with s hs
    exact hs.2.1
  have hu : Tangent x u := by
    have hh := (hdot.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const (0:ℝ) (0:ℝ))
    simpa [Tangent,dot] using hh
  have hn : c p≠0 := by
    intro h
    have hh := hpK.2.2
    rw [h,F.zero x hx] at hh
    norm_num at hh
  have hF := (actualNormFibreSmooth F x (c p) hx hpK.2.1 hn).differentiableAt (by simp)
  have hd : HasDerivAt (fun s=>F.F x (w s)) (fderiv ℝ (F.F x) (c p) u) 0 := by
    exact (show HasFDerivAt (F.F x) (fderiv ℝ (F.F x) (c p)) (w 0) by simpa [w] using hF.hasFDerivAt).comp_hasDerivAt 0 hw
  have hFe : (fun s=>F.F x (w s))=ᶠ[nhds 0] (fun _=>(1:ℝ)) := by
    filter_upwards [hwK] with s hs
    exact hs.2.2
  have hz := (hd.congr_of_eventuallyEq hFe.symm).unique (hasDerivAt_const (0:ℝ) (1:ℝ))
  rw [actualNormDerivativeAtUnit F x (c p) u hx hpK.2.1 hpK.2.2 hu] at hz
  exact ⟨hu,hz⟩

theorem actualConjugateEndpointDifferential {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (F : SphereMetric ι) (hflag : ScalarFlag n F) (hn : 2≤n)
    (P : ActualUnitFlowFamily F hflag.1) (x : Vec ι) (hx : OnSphere x)
    (c : E→Vec ι) (T : E→ℝ) (p v : E)
    (hc : DifferentiableAt ℝ c p) (hT : DifferentiableAt ℝ T p)
    (hK : ∀ᶠ q in nhds p,(x,c q)∈finslerUnitTangentLocus F)
    (hroot : ConjugateAt n F (fun t=>(P.flow (x,c p) t).1) (T p)) :
    let E' := fun q=>(P.flow (x,c q) (T q)).1
    let U := fun q=>(P.flow (x,c q) (T q)).2
    HasFDerivAt E' (fderiv ℝ E' p) p ∧ DifferentiableAt ℝ U p ∧
      fderiv ℝ E' p v=fderiv ℝ T p v • U p ∧
      (fderiv ℝ T p v=0 → fderiv ℝ U p v=0 → fderiv ℝ c p v=0) := by
  let z := (x,c p)
  let u := fderiv ℝ c p v
  let γ := fun t=>(P.flow z t).1
  let J := fun t=>(actualFamilyVariation P z (0,u) t).1
  have hz := hK.self_of_nhds
  have hγ := (P.geodesic z hz).1
  obtain ⟨hu,huN⟩ := actualUnitIndicatrixDerivativeNormal F x hx c p v hc hK
  obtain ⟨hJ,hJ0,hJd0,hJd⟩ := actualNormalAngularJacobi P x (c p) u hx hz.2.1 hu hz.2.2 huN
  obtain ⟨hJT,hJdT⟩ := actualZeroInitialJacobiAtScalarRoot F hflag hn γ J hγ hJ hJ0 (T p) hroot
  let Z := fun q : E=>(T q,(x,c q))
  let V := fun q : E=>P.flow (x,c q) (T q)
  have hZ : HasFDerivAt Z ((fderiv ℝ T p).prod ((0:E→L[ℝ]Vec ι).prod (fderiv ℝ c p))) p :=
    hT.hasFDerivAt.prodMk ((hasFDerivAt_const x p).prodMk hc.hasFDerivAt)
  have hFlow := (actualJointTimeInitialContDiffAt P.A P.smoothA P.compactA
    P.flow P.initial P.solution (T p) z).differentiableAt (by norm_num)
  have hVD := hFlow.hasFDerivAt.comp p hZ
  have hV : DifferentiableAt ℝ V p := hVD.differentiableAt
  have hD : fderiv ℝ V p v=fderiv ℝ T p v • P.A (P.flow z (T p))+
      actualFamilyVariation P z (0,u) (T p) := by
    change fderiv ℝ ((fun b : ℝ × (Vec ι × Vec ι) => P.flow b.2 b.1) ∘ Z) p v = _
    rw [hVD.fderiv]
    exact actualJointTimeInitialDerivative P.A P.smoothA P.compactA P.flow P.initial
      P.solution P.initialSmooth (T p) z (fderiv ℝ T p v) (0,u)
  have hE := hasFDerivAt_fst.comp p hV.hasFDerivAt
  have hU := hasFDerivAt_snd.comp p hV.hasFDerivAt
  refine ⟨hE.differentiableAt.hasFDerivAt,hU.differentiableAt,?_,?_⟩
  · change fderiv ℝ (Prod.fst ∘ V) p v = _
    rw [hE.fderiv]
    change (fderiv ℝ V p v).1=_
    rw [hD]
    change fderiv ℝ T p v • (P.A (P.flow z (T p))).1+J (T p)=_
    rw [hJT,add_zero,←P.registerA (P.unitInvariant z hz (T p)),
      intrinsicAmbientFieldFirstComponent F hflag.1 _ (P.unitInvariant z hz (T p))]
  · intro hvT hvU
    change fderiv ℝ (Prod.snd ∘ V) p v = 0 at hvU
    rw [hU.fderiv] at hvU
    change (fderiv ℝ V p v).2=0 at hvU
    rw [hD,hvT,zero_smul,zero_add] at hvU
    have hzero : deriv J (T p)=0 := (hJd (T p)).trans hvU
    change u = 0
    rw [←hJd0]
    exact hJdT hzero

end
end HomogeneousRanders
