import HomogeneousRanders.AbstractActualJointTimeFlow

/-! Actual radial exponential differential away from zero.
Its two summands are the true endpoint velocity times radial
derivative and the actual fixed-time angular Jacobi derivative.
This is proved by the joint local Picard map and linearity of
its actual derivative. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff BigOperators
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))
  (i : I) (q : (A.chart i).target)
  (u₀ : AbstractGaugeUnit (abstractAtlasGauge A i q))

theorem abstractActualRadialExponentialC1
    (σ : ℝ) (w : Vec (Fin n)) (hw : w≠0) (j : I)
    (hj : abstractActualSignedExp A G i q u₀ σ w∈(A.chart j).source) :
    ContinuousAt (abstractActualSignedExp A G i q u₀ σ) w ∧
      ContDiffAt ℝ 1 ((A.chart j)∘abstractActualSignedExp A G i q u₀ σ) w := by
  let N := abstractAtlasGauge A i q
  let c := abstractActualRadialInitial A i q u₀
  let x := c w
  let t := σ*N.N w
  let E := abstractActualSignedExp A G i q u₀ σ
  have hi : abstractUnitStateBase A x∈(A.chart i).source := by
    rw [abstractActualRadialInitialBase A i q u₀ w];exact (A.chart i).map_target q.property
  obtain ⟨H,hH,hEq⟩ := abstractActualJointTimeChart A G t x i j hi hj
  have hcm := abstractActualRadialInitialContinuousAt A i q u₀ w hw
  have hN := (A.normSlitSmooth i q.val w q.property hw).comp w
    (by fun_prop : ContDiffAt ℝ ∞ (fun z : Vec (Fin n)=>(q.val,z)) w)
  have hmap : ContinuousAt (fun z=>(c z,σ*N.N z)) w :=
    hcm.prodMk (continuous_const.continuousAt.mul N.continuousN.continuousAt)
  have hnear := hmap.eventually hEq
  have hB := (abstractActualRadialInitialSmoothChart A i q u₀ w hw i
    ((A.chart i).map_target q.property)).of_le (by simp : (1:WithTop ℕ∞)≤∞)
  let K := fun z=>H (abstractStatePhaseCoordinates A i (c z),σ*N.N z)
  have hKC : ContDiffAt ℝ 1 K w :=
    hH.comp w (hB.prodMk (contDiffAt_const.mul (hN.of_le (by simp))))
  have hComp : ContDiffAt ℝ 1 ((A.chart j)∘E) w := by
    apply (contDiffAt_fst.comp w hKC).congr_of_eventuallyEq
    filter_upwards [hnear] with z hz
    exact congrArg Prod.fst hz.2
  have hsource : ∀ᶠ z in nhds w,E z∈(A.chart j).source := hnear.mono (fun z hz=>hz.1)
  have hEq' : E=ᶠ[nhds w] ((A.chart j).symm∘((A.chart j)∘E)) := by
    filter_upwards [hsource] with z hz
    exact ((A.chart j).left_inv hz).symm
  have hcont := ((A.chart j).continuousOn_invFun _ ((A.chart j).map_source hj)).continuousAt
    ((A.chart j).open_target.mem_nhds ((A.chart j).map_source hj))
  exact ⟨(hcont.comp (f := (A.chart j) ∘ E) hComp.continuousAt).congr_of_eventuallyEq hEq',hComp⟩

theorem abstractActualRadialAffineInitialFamily
    (w b : Vec (Fin n)) (hw : w≠0) :
    AbstractSmoothInitialFamily A (fun s : ℝ=>abstractActualRadialInitial A i q u₀ (w+s • b)) := by
  let c := fun s : ℝ=>abstractActualRadialInitial A i q u₀ (w+s • b)
  have hline := affineHasDerivAt w b 0
  have h0 : w+(0:ℝ) • b = w := by simp
  have hcont := abstractActualRadialInitialContinuousAt A i q u₀ _ (by rwa [h0] : w+(0:ℝ) • b ≠ 0)
  refine ⟨hcont.comp (f := fun s : ℝ => w+s • b) hline.continuousAt,?_⟩
  intro k hk
  have hk' : (A.chart i).symm q.val∈(A.chart k).source := by rw [abstractActualRadialInitialBase] at hk;exact hk
  have h := abstractActualRadialInitialSmoothChart A i q u₀ w hw k hk'
  have h' : ContDiffAt ℝ ∞ (abstractStatePhaseCoordinates A k ∘ abstractActualRadialInitial A i q u₀) (w+(0:ℝ) • b) := by rw [h0]; exact h
  exact ((h'.of_le (by simp : (1:WithTop ℕ∞)≤∞)).comp (f := fun s : ℝ => w+s • b) 0
    (by fun_prop : ContDiffAt ℝ 1 (fun s : ℝ=>w+s • b) 0))

theorem abstractActualRadialAffineFixedBase (w b : Vec (Fin n)) :
    ∀ᶠ s : ℝ in nhds 0,abstractUnitStateBase A (abstractActualRadialInitial A i q u₀ (w+s • b))=
      abstractUnitStateBase A (abstractActualRadialInitial A i q u₀ (w+(0:ℝ) • b)) :=
  Eventually.of_forall (fun s=>by rw [abstractActualRadialInitialBase,abstractActualRadialInitialBase])

theorem abstractActualRadialExponentialDerivative
    (σ : ℝ) (w b : Vec (Fin n)) (hw : w≠0) (j : I)
    (hj : abstractActualSignedExp A G i q u₀ σ w∈(A.chart j).source) :
    let N := abstractAtlasGauge A i q
    let c := fun s : ℝ=>abstractActualRadialInitial A i q u₀ (w+s • b)
    let t := σ*N.N w
    fderiv ℝ ((A.chart j)∘abstractActualSignedExp A G i q u₀ σ) w b=
      (σ*fderiv ℝ N.N w b) • abstractStateVelocity A j (G.flow t (c 0))+
        abstractTangentCoordinateVelocity A j (abstractActualInitialJacobi A G c t) := by
  let N := abstractAtlasGauge A i q
  let f := abstractActualRadialInitial A i q u₀
  let c := fun s : ℝ=>f (w+s • b)
  let t := σ*N.N w
  let x := f w
  let E := abstractActualSignedExp A G i q u₀ σ
  have hc0 : c 0=x := by simp [c,x]
  have hc := abstractActualRadialAffineInitialFamily A i q u₀ w b hw
  have hi : abstractUnitStateBase A x∈(A.chart i).source := by
    rw [abstractActualRadialInitialBase A i q u₀ w];exact (A.chart i).map_target q.property
  obtain ⟨H,hH,hEq⟩ := abstractActualJointTimeChart A G t x i j hi hj
  let D := fderiv ℝ H (abstractStatePhaseCoordinates A i x,t)
  let a := deriv (abstractStatePhaseCoordinates A i ∘ c) 0
  let lam := σ*fderiv ℝ N.N w b
  have hca := (hc.2 i (by change abstractUnitStateBase A (c 0) ∈ (A.chart i).source; rwa [hc0])).differentiableAt_one.hasDerivAt
  have hN := (A.normSlitSmooth i q.val w q.property hw).comp w
    (by fun_prop : ContDiffAt ℝ ∞ (fun z : Vec (Fin n)=>(q.val,z)) w)
  have hline := affineHasDerivAt w b 0
  have hlam : HasDerivAt (fun s : ℝ=>σ*N.N (w+s • b)) lam 0 :=
    by have hd : HasFDerivAt N.N (fderiv ℝ N.N w) (w+(0:ℝ) • b) := by rw [zero_smul,add_zero]; exact (hN.differentiableAt (by simp)).hasFDerivAt
       exact (hd.comp_hasDerivAt 0 hline).const_mul σ
  have hD := hH.differentiableAt_one.hasFDerivAt
  have hmap : HasDerivAt (fun s=>(abstractStatePhaseCoordinates A i (c s),σ*N.N (w+s • b))) (a,lam) 0 :=
    hca.prodMk hlam
  have h1 := (by simpa [hc0,t] using hD : HasFDerivAt H D
    (abstractStatePhaseCoordinates A i (c 0),σ*N.N (w+(0:ℝ) • b))).comp_hasDerivAt 0 hmap
  have he1 : (fun s=>abstractStatePhaseCoordinates A j (G.flow (σ*N.N (w+s • b)) (c s)))=ᶠ[nhds 0]
      (fun s=>H (abstractStatePhaseCoordinates A i (c s),σ*N.N (w+s • b))) := by
    have hcc : ContinuousAt (fun s=>(c s,σ*N.N (w+s • b))) 0 := hc.1.prodMk hlam.continuousAt
    have hh := hcc.tendsto
    simp only [hc0,zero_smul,add_zero] at hh
    filter_upwards [hh.eventually hEq] with s hs
    exact hs.2
  let pr := ContinuousLinearMap.fst ℝ (Vec (Fin n)) (Vec (Fin n))
  have hRad := pr.hasFDerivAt.comp_hasDerivAt 0 (h1.congr_of_eventuallyEq he1)
  have he2 : (fun s=>abstractStatePhaseCoordinates A j (G.flow t (c s)))=ᶠ[nhds 0]
      (fun s=>H (abstractStatePhaseCoordinates A i (c s),t)) := by
    have hcc : ContinuousAt (fun s=>(c s,t)) 0 := hc.1.prodMk continuousAt_const
    have hh := hcc.tendsto
    simp only [hc0] at hh
    filter_upwards [hh.eventually hEq] with s hs
    exact hs.2
  have h2 := (by simpa [hc0] using hD : HasFDerivAt H D
    (abstractStatePhaseCoordinates A i (c 0),t)).comp_hasDerivAt 0
      (hca.prodMk (hasDerivAt_const (0:ℝ) t))
  have hAng := pr.hasFDerivAt.comp_hasDerivAt 0 (h2.congr_of_eventuallyEq he2)
  have hj' : abstractUnitStateBase A (G.flow t (c 0))∈(A.chart j).source := by rw [hc0];exact hj
  have hAngEq : (D (a,0)).1=abstractTangentCoordinateVelocity A j (abstractActualInitialJacobi A G c t) := by
    rw [abstractActualInitialJacobiCoordinate A G c hc j t hj']
    exact hAng.unique (pr.hasFDerivAt.comp_hasDerivAt 0 (abstractActualInitialVariationHasDerivAt A G c hc j t hj'))
  have he3 : (fun s : ℝ=>abstractStatePhaseCoordinates A j (G.flow (t+s*lam) x))=ᶠ[nhds 0]
      (fun s=>H (abstractStatePhaseCoordinates A i x,t+s*lam)) := by
    have hh : ContinuousAt (fun s : ℝ=>(x,t+s*lam)) 0 := by fun_prop
    have hh1 := hh.tendsto
    simp only [zero_mul,add_zero] at hh1
    filter_upwards [hh1.eventually hEq] with s hs
    exact hs.2
  have hclock : HasDerivAt (fun s : ℝ=>t+s*lam) lam 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const lam).const_add t
  have h3 := (by simpa using hD : HasFDerivAt H D (abstractStatePhaseCoordinates A i x,t+0*lam)).comp_hasDerivAt 0
    ((hasDerivAt_const (0:ℝ) (abstractStatePhaseCoordinates A i x)).prodMk hclock)
  have htime := pr.hasFDerivAt.comp_hasDerivAt 0 (h3.congr_of_eventuallyEq he3)
  have hVel := ((abstractAtlasCompleteFlowGlobalGeodesic A G x t).2 j hj).1.scomp_of_eq (0:ℝ) hclock (by simp)
  have hTimeEq : (D (0,lam)).1=lam • abstractStateVelocity A j (G.flow t x) := htime.unique hVel
  have hd : HasFDerivAt ((A.chart j) ∘ E) (fderiv ℝ ((A.chart j) ∘ E) w) (w+(0:ℝ) • b) := by
    rw [zero_smul,add_zero]
    exact ((abstractActualRadialExponentialC1 A G i q u₀ σ w hw j hj).2.differentiableAt_one).hasFDerivAt
  have h : fderiv ℝ ((A.chart j) ∘ E) w b = (D (a,lam)).1 := (hd.comp_hasDerivAt 0 hline).unique hRad
  rw [show (a,lam)=(0,lam)+(a,0) by simp,map_add,Prod.fst_add,hTimeEq,hAngEq,←hc0] at h
  exact h

end
end HomogeneousRanders
