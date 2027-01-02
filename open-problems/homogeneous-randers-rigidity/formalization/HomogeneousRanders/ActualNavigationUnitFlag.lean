import HomogeneousRanders.ActualNavigationJacobiCovariance
import HomogeneousRanders.ActualGlobalVariationalFlow
import HomogeneousRanders.ActualFixedFlagNormalOperator

/-! The normal Jacobi equation at the middle of a true
rotated great circle has DJ=0 and D²J=-J. The span of true
angular variations gives the original normal curvature operator
at every unit flagpole by time translation of the actual flow. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology Set
variable {m d : ℕ}

theorem actualNavigationAngularCurvatureAtMiddle
    (F : SphereMetric (Fin m)) (A : Matrix (Fin m) (Fin m) ℝ) (b : ℝ)
    (hA : Skew A) (hb : ConstantLength A b) (hNav : NavigationSupport F.F A)
    (hAtlas : HasAtlas (ι:=Fin m) d) (P : ActualUnitFlowFamily F hAtlas)
    (x y u : Vec (Fin m)) (hx : OnSphere x) (hy : Tangent x y)
    (hu : F.F x y=1) (hut : Tangent x u)
    (hun : dot (y-ambientAct A x) u=0)
    (C : SphereChart (Fin m) d)
    (ht : (P.flow (x,y) (Real.pi/2)).1∈C.X '' C.U) :
    let γ := fun s=>(P.flow (x,y) s).1
    let J := fun s=>(actualFamilyVariation P (x,y) (0,u) s).1
    let q := fun s=>C.Y (γ s)
    let j := fun s=>fderiv ℝ C.Y (γ s) (J s)
    let t := Real.pi/2
    let L := chartEnergy F C
    matrixAct (curvatureMatrix L (q t) (deriv q t)) (j t)=j t := by
  let γ := fun s=>(P.flow (x,y) s).1
  let J := fun s=>(actualFamilyVariation P (x,y) (0,u) s).1
  let q := fun s=>C.Y (γ s)
  let j := fun s=>fderiv ℝ C.Y (γ s) (J s)
  let t := Real.pi/2
  let L := chartEnergy F C
  let D := fun s=>coordinateCovariantAt L q (deriv q) j s
  have hz : (x,y)∈finslerUnitTangentLocus F := ⟨hx,hy,hu⟩
  have hγ := (P.geodesic (x,y) hz).1
  have horth := (actualNavigationNormalIff F A hA hNav x y u hx hy hu hut).2 hun
  obtain ⟨hJ,-⟩ := actualNormalAngularJacobi P x y u hx hy hut hu horth
  obtain ⟨V,hV,himage⟩ := C.relativelyOpen
  have htV : γ t∈V := by rw [himage] at ht;exact ht.1
  have hnear : ∀ᶠ s in nhds t,γ s∈C.X '' C.U := by
    filter_upwards [hγ.1.continuous.continuousAt.eventually (hV.mem_nhds htV)] with s hs
    rw [himage];exact ⟨hs,(hγ.2.1 s).1⟩
  have hsint : Real.sin t=1 := Real.sin_pi_div_two
  have hcost : Real.cos t=0 := Real.cos_pi_div_two
  have hsin : ∀ᶠ s in nhds t,Real.sin s≠0 :=
    Real.continuous_sin.continuousAt.eventually (isOpen_compl_singleton.mem_nhds (by rw [hsint];norm_num))
  have he : D=ᶠ[nhds t](fun s=>(Real.cos s/Real.sin s) • j s) := by
    filter_upwards [hnear,hsin] with s hs hs'
    have hq := geodesicChartVelocity F C γ hγ s hs
    have hc := actualNavigationAngularJacobiCovariance F A b hA hb hNav hAtlas P
      x y u hx hy hu hut hun s hs'
    change actualAmbientCovariant F γ J hγ hAtlas s=(Real.cos s/Real.sin s) • J s at hc
    rw [actualAmbientCovariantRegistration F C γ J hγ hJ hAtlas s hs] at hc
    have hj := chartJacobiLiftActual F C γ J hJ s hs
    apply chartTangentInjective C (q s) hq.1
    change fderiv ℝ C.X (q s) (D s)=fderiv ℝ C.X (q s) ((Real.cos s/Real.sin s) • j s)
    change fderiv ℝ C.X (q s) (j s)=J s at hj
    rw [map_smul,hj]
    exact hc
  have hDt : D t=0 := by rw [he.eq_of_nhds,hcost,zero_div,zero_smul]
  have hDs := actualCoordinateCovariantJacobiRate F C γ J hγ hJ t ht
  change HasDerivAt D (-fderiv ℝ (spray L (q t)) (deriv q t) (D t)-
      matrixAct (curvatureMatrix L (q t) (deriv q t)) (j t)) t at hDs
  rw [hDt,map_zero,neg_zero,zero_sub] at hDs
  have hk := (Real.hasDerivAt_cos t).div (Real.hasDerivAt_sin t) (by rw [hsint];norm_num)
  have hk' : HasDerivAt (fun s=>Real.cos s/Real.sin s) (-1:ℝ) t := by
    convert hk using 1
    rw [hsint,hcost];norm_num
  have hj := ((actualChartJacobiSmooth F C γ J hγ hJ t ht).differentiableAt (by simp)).hasDerivAt
  have hD' : HasDerivAt D (-j t) t := by
    have hh := hk'.smul hj
    have hh' : HasDerivAt (fun s=>(Real.cos s/Real.sin s) • j s) (-j t) t := by
      convert hh using 1
      rw [hcost,zero_div,zero_smul,zero_add,neg_one_smul]
    exact hh'.congr_of_eventuallyEq he
  exact neg_injective (hDs.unique hD')

theorem actualNavigationNormalCurvatureAtMiddle
    (F : SphereMetric (Fin m)) (A : Matrix (Fin m) (Fin m) ℝ) (b : ℝ)
    (hA : Skew A) (hb : ConstantLength A b) (hNav : NavigationSupport F.F A)
    (hAtlas : HasAtlas (ι:=Fin m) d) (P : ActualUnitFlowFamily F hAtlas)
    (x y : Vec (Fin m)) (hx : OnSphere x) (hy : Tangent x y)
    (hu : F.F x y=1)
    (C : SphereChart (Fin m) d)
    (ht : (P.flow (x,y) (Real.pi/2)).1∈C.X '' C.U) :
    let γ := fun s=>(P.flow (x,y) s).1
    let q := fun s=>C.Y (γ s)
    let t := Real.pi/2
    let L := chartEnergy F C
    ∀ a, bilinear (gMatrix L (q t) (deriv q t)) (deriv q t) a=0 →
      matrixAct (curvatureMatrix L (q t) (deriv q t)) a=a := by
  let γ := fun s=>(P.flow (x,y) s).1
  let q := fun s=>C.Y (γ s)
  let t := Real.pi/2
  let L := chartEnergy F C
  have hz : (x,y)∈finslerUnitTangentLocus F := ⟨hx,hy,hu⟩
  have hγ := (P.geodesic (x,y) hz).1
  have hq := geodesicChartVelocity F C γ hγ t ht
  have hbase : C.X (q t)=γ t := C.rightInverse _ ht
  change ∀ a, bilinear (gMatrix L (q t) (deriv q t)) (deriv q t) a=0 → matrixAct (curvatureMatrix L (q t) (deriv q t)) a=a
  intro a ha
  let Z := fderiv ℝ C.X (q t) a
  have hZt : Tangent (γ t) Z := by rw [←hbase];exact C.tangentImage _ hq.1 _
  have hZn : dot (deriv γ t-ambientAct A (γ t)) Z=0 := by
    obtain ⟨hxt,hyt,hut⟩ := hγ.2.1 t
    apply (actualNavigationNormalIff F A hA hNav (γ t) (deriv γ t) Z hxt hyt hut hZt).1
    have h := actualChartPairAmbientRegistration F C γ hγ t ht (deriv q t) a
    dsimp only at h
    rw [hq.2.2.1] at h
    exact h.symm.trans ha
  obtain ⟨u,hut,hun,hJt⟩ := actualNavigationAngularSpan F A b hA hb hNav hAtlas P x y hx hy hu t
    (by simp [t,Real.sin_pi_div_two]) Z ⟨hZt,hZn⟩
  have h := actualNavigationAngularCurvatureAtMiddle F A b hA hb hNav hAtlas P
    x y u hx hy hu hut hun C ht
  dsimp only at h
  rw [hJt] at h
  have hh : fderiv ℝ C.Y (γ t) Z = a := by rw [←hbase];exact chartDifferentialLeftInverse C (q t) a hq.1
  change matrixAct (curvatureMatrix L (q t) (deriv q t)) (fderiv ℝ C.Y (γ t) Z)=fderiv ℝ C.Y (γ t) Z at h
  rw [hh] at h
  exact h

/-- Unit-flag curvature is one at every original chart flagpole:
move the unit state backward by pi/2 in the actual complete flow. -/
theorem actualNavigationUnitFlagEquation
    (F : SphereMetric (Fin m)) (A : Matrix (Fin m) (Fin m) ℝ) (b : ℝ)
    (hA : Skew A) (hb : ConstantLength A b) (hNav : NavigationSupport F.F A)
    (hAtlas : HasAtlas (ι:=Fin m) d)
    (C : SphereChart (Fin m) d) (q v : Vec (Fin d)) (hq : q∈C.U)
    (hu : F.F (C.X q) (fderiv ℝ C.X q v)=1) :
    FlagEquation (chartEnergy F C) q v 1 := by
  let P := actualUnitFlowFamily F hAtlas
  let z := (C.X q,fderiv ℝ C.X q v)
  have hz : z∈finslerUnitTangentLocus F := ⟨C.sphereImage _ hq,C.tangentImage _ hq _,hu⟩
  let t := Real.pi/2
  let z₀ := P.flow z (-t)
  have hz₀ := P.unitInvariant z hz (-t)
  obtain ⟨L,hL⟩ := P.smoothA.lipschitzWith_of_hasCompactSupport P.compactA (by simp)
  have hflow := actualAutonomousGlobalFlowLaw P.A L hL P.flow P.initial P.solution z (-t) t
  have hback : P.flow z₀ t=z := by rw [←hflow,neg_add_cancel,P.initial]
  let γ := fun s=>(P.flow z₀ s).1
  have hγ := (P.geodesic z₀ hz₀).1
  have hxt : γ t=C.X q := congrArg Prod.fst hback
  have hyt : deriv γ t=fderiv ℝ C.X q v := by
    rw [(P.geodesic z₀ hz₀).2 t,hback]
  have ht : γ t∈C.X '' C.U := ⟨q,hq,hxt.symm⟩
  have hq' : C.Y (γ t)=q := by rw [hxt,C.leftInverse _ hq]
  have hv' : deriv (fun s=>C.Y (γ s)) t=v := by
    have h := geodesicChartVelocity F C γ hγ t ht
    apply chartTangentInjective C q hq
    simpa [hq',hyt] using h.2.2.1
  have hR := actualNavigationNormalCurvatureAtMiddle F A b hA hb hNav hAtlas P
    z₀.1 z₀.2 hz₀.1 hz₀.2.1 hz₀.2.2 C ht
  dsimp only at hR
  rw [hq',hv'] at hR
  intro a ha
  rw [hR a ha]
  have hE : 2*chartEnergy F C q v=1 := by unfold chartEnergy energy;rw [hu];norm_num
  rw [hE,one_mul,one_mul]

end
end HomogeneousRanders
