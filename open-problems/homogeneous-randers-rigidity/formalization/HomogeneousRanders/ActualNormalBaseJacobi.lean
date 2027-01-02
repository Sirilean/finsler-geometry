import HomogeneousRanders.ActualNormalBaseVariation

/-! A nonzero genuine normal Jacobi field through every prescribed
point of an actual geodesic, obtained by varying initial base
point and velocity in the true unit tangent locus. The
normality follows from the already derived angular momentum
conservation and the actual initial normal direction. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology Set

theorem actualNormalVariationFromUnitCurve {ι : Type*} [Fintype ι] {n : ℕ}
    {F : SphereMetric ι} {hAtlas : HasAtlas (ι:=ι) n}
    (P : ActualUnitFlowFamily F hAtlas) (z u : Vec ι×Vec ι)
    (hz : z∈finslerUnitTangentLocus F)
    (c : ℝ→Vec ι×Vec ι) (hc0 : c 0=z) (hc : HasDerivAt c u 0)
    (hcK : ∀ᶠ s in nhds 0,c s∈finslerUnitTangentLocus F)
    (hu : Tangent z.1 u.1) (horth : fibreHessian F.F z.1 z.2 z.2 u.1=0) :
    let γ := fun t=>(P.flow z t).1
    let J := fun t=>(actualFamilyVariation P z u t).1
    NormalJacobi n F γ J ∧ J 0=u.1 := by
  let γ := fun t=>(P.flow z t).1
  let J := fun t=>(actualFamilyVariation P z u t).1
  let m := fun r=>fderiv ℝ (energy F.F (P.flow z r).1) (P.flow z r).2 (J r)
  have hJ0 : J 0=u.1 := congrArg Prod.fst (actualFamilyVariationInitial P z u)
  have hm := actualAngularVariationMomentumDerivative P z u hz c hc0 hc hcK
  have hyn : z.2≠0 := by intro h;have hh:=hz.2.2;rw [h,F.zero _ hz.1] at hh;norm_num at hh
  have hm0 : m 0=0 := by
    unfold m
    rw [P.initial,hJ0,←energyHessianEulerActual F _ _ _ hz.1 hz.2.1 hu hyn,horth]
  have hmc : ∀ t,m t=0 := by
    intro t
    rw [←hm0]
    exact is_const_of_deriv_eq_zero (fun r=>(hm r).differentiableAt) (fun r=>(hm r).deriv) t 0
  have hγ := P.geodesic z hz
  refine ⟨⟨contDiff_fst.comp (actualFamilyVariationSmooth P z u),?_,?_⟩,hJ0⟩
  · intro t
    have htan := actualFamilyVariationTangent P z u hz c hc0 hc hcK t
    refine ⟨htan,?_⟩
    obtain ⟨hx,hy,hh⟩ := hγ.1.2.1 t
    have hyn : deriv γ t≠0 := by intro h;rw [h,F.zero _ hx] at hh;norm_num at hh
    rw [energyHessianEulerActual F _ _ _ hx hy htan hyn,hγ.2 t]
    exact hmc t
  · exact actualAngularVariationChartJacobi P z u hz c hc0 hc hcK

theorem actualNormalBaseJacobiAtZero {ι : Type*} [Fintype ι] {n : ℕ}
    {F : SphereMetric ι} {hAtlas : HasAtlas (ι:=ι) n}
    (P : ActualUnitFlowFamily F hAtlas) (hn : 2≤n) (z : Vec ι×Vec ι)
    (hz : z∈finslerUnitTangentLocus F) :
    ∃ J : ℝ→Vec ι, NormalJacobi n F (fun t=>(P.flow z t).1) J ∧ J 0≠0 := by
  obtain ⟨w,hw,htan,horth⟩ := actualNormalDirectionExists F hAtlas hn z.1 z.2 hz.1 hz.2.1 hz.2.2
  obtain ⟨hc0,u,hu,hc,hK⟩ := actualBaseUnitCurveSpec F z.1 z.2 w hz.1 hz.2.1 htan hz.2.2
  let J := fun t=>(actualFamilyVariation P z u t).1
  obtain ⟨hJ,hJ0⟩ := actualNormalVariationFromUnitCurve P z u hz
    (actualBaseUnitCurve F z.1 z.2 w) hc0 hc hK (by rwa [hu]) (by rwa [hu])
  change J 0 = u.1 at hJ0
  exact ⟨J,hJ,by rwa [hJ0,hu]⟩

theorem derivativeShift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ→E) (a t : ℝ) :
    deriv (fun s=>f (s+a)) t=deriv f (t+a) := by
  have h := (hasDerivAt_id t).add_const a
  exact deriv_comp_add_const f a t

theorem actualNormalJacobiShiftBackward {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (γ J : ℝ→Vec ι) (hγ : UnitGeodesic n F γ)
    (hJ : NormalJacobi n F γ J) (a : ℝ) :
    NormalJacobi n F (fun t=>γ (t+a)) (fun t=>J (t+a)) := by
  have hγs := hγ.1
  refine ⟨hJ.1.comp (by fun_prop),?_,?_⟩
  · intro t
    rw [derivativeShift]
    exact hJ.2.1 (t+a)
  · intro C t ht
    let q := fun r=>C.Y (γ r)
    let j := fun r=>fderiv ℝ C.Y (γ r) (J r)
    have hq : (fun r=>C.Y (γ (r+a)))=(fun r=>q (r+a)) := rfl
    have hj : (fun r=>fderiv ℝ C.Y (γ (r+a)) (J (r+a)))=(fun r=>j (r+a)) := rfl
    have he : deriv (fun r=>j (r+a))=(fun r=>deriv j (r+a)) := funext (derivativeShift j a)
    dsimp only
    rw [hq,hj]
    rw [he,derivativeShift]
    rw [derivativeShift q a]
    exact hJ.2.2 C (t+a) ht

theorem actualNormalJacobiNonzeroAtAnyTime {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hAtlas : HasAtlas (ι:=ι) n) (hn : 2≤n)
    (γ : ℝ→Vec ι) (hγ : UnitGeodesic n F γ) (t : ℝ) :
    ∃ J : ℝ→Vec ι, NormalJacobi n F γ J ∧ J t≠0 := by
  let P := actualUnitFlowFamily F hAtlas
  let z := (γ t,deriv γ t)
  have hz : z∈finslerUnitTangentLocus F := hγ.2.1 t
  obtain ⟨J,hJ,hJ0⟩ := actualNormalBaseJacobiAtZero P hn z hz
  let u := fun r=>(γ (t+r),deriv γ (t+r))
  obtain ⟨L,hL⟩ := P.smoothA.lipschitzWith_of_hasCompactSupport P.compactA (by simp)
  have hu : ∀ r, HasDerivAt u (P.A (u r)) r := by
    intro r
    have h := actualGeodesicPhaseDerivative F hAtlas γ hγ (t+r)
    rw [P.registerA (hγ.2.1 (t+r))] at h
    simpa [u,add_comm] using h.scomp r ((hasDerivAt_id r).const_add t)
  have hu0 : u 0=z := by simp [u,z]
  have he := globalLipschitzODEUnique P.A L hL (P.flow z) u (P.solution z) hu
    ((P.initial z).trans hu0.symm)
  let γ' := fun r=>(P.flow z r).1
  have hShift : (fun r=>γ' (r-t))=γ := by
    funext r
    have h := congrArg Prod.fst (he (r-t))
    change γ' (r-t)=γ (t+(r-t)) at h
    simpa using h
  let J' := fun r=>J (r-t)
  have hJ' : NormalJacobi n F (fun r=>γ' (r-t)) J' := by
    simpa [J',sub_eq_add_neg] using
      actualNormalJacobiShiftBackward F γ' J (P.geodesic z hz).1 hJ (-t)
  rw [hShift] at hJ'
  exact ⟨J',hJ',by simpa [J'] using hJ0⟩

end
end HomogeneousRanders
