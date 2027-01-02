import HomogeneousRanders.ActualSU2CriticalEndpoint

/-! Actual support has critical global extrema on the compact
body sphere. The proof uses its explicit unit great-circle path,
not an assumed critical point or an assumed stationary trajectory. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

theorem su2BodySphereMember (v : Vec (Fin 3)) :
    v∈roundTangentSphere (0:Vec (Fin 3)) ↔ dot v v=1 := by
  simp [roundTangentSphere,Tangent,dot]

theorem su2BodySphereNonempty : (roundTangentSphere (0:Vec (Fin 3))).Nonempty := by
  refine ⟨fun i => if i.val=0 then 1 else 0,?_⟩
  rw [su2BodySphereMember]
  norm_num [dot,Fin.sum_univ_succ]

theorem su2BodySupportContinuousOnSphere (F : SphereMetric (QIndex 1)) :
    ContinuousOn (bodySupport F) (roundTangentSphere (0:Vec (Fin 3))) := by
  intro v hv
  exact (actualSU2BodySupportSmooth F v (su2BodySphereMember v |>.mp hv)).continuousAt.continuousWithinAt

theorem su2BodyExtremalGradientZero (F : SphereMetric (QIndex 1))
    (v : Vec (Fin 3)) (hv : dot v v=1)
    (he : (∀ u, dot u u=1 → bodySupport F u≤bodySupport F v) ∨
          (∀ u, dot u u=1 → bodySupport F v≤bodySupport F u)) :
    su2BodySphericalGrad F v=0 := by
  let g := su2BodySphericalGrad F v
  by_contra hg
  have hg0 : g≠0 := hg
  let r := roundLength g
  have hr : 0<r := roundLengthPositive g hg0
  let w := r⁻¹ • g
  have hvg : dot v g=0 := by
    simp [g,su2BodySphericalGrad,dotSubRight,dotSmulRight,hv]
  have hww : dot w w=1 := by
    have h2 : r^2=dot g g := Real.sq_sqrt (roundDotSelfNonneg g)
    unfold w
    rw [dotSmulLeft,dotSmulRight,←h2]
    field_simp [ne_of_gt hr]
  have hvw : dot v w=0 := by simp [w,dotSmulRight,hvg]
  have hwv : dot w v=0 := by rw [dotSwapActual,hvw]
  let γ := fun t : ℝ => Real.cos t • v+Real.sin t • w
  have hγ0 : γ 0=v := by simp [γ]
  have hγunit : ∀ t, dot (γ t) (γ t)=1 := by
    intro t
    simp only [γ,dotAddLeft,dotAddRight,dotSmulLeft,dotSmulRight,hv,hww,hvw,hwv,mul_zero,
      zero_add,add_zero,mul_one]
    nlinarith [Real.sin_sq_add_cos_sq t]
  have hγd : HasDerivAt γ w 0 := by
    have hs := ((Real.hasDerivAt_cos 0).smul (hasDerivAt_const 0 v)).add
      ((Real.hasDerivAt_sin 0).smul (hasDerivAt_const 0 w))
    simpa [γ] using hs
  have hF := (actualSU2BodySupportSmooth F v hv).differentiableAt (by simp)
  have hD : HasDerivAt (fun t => bodySupport F (γ t))
      (fderiv ℝ (bodySupport F) v w) 0 := by
    rw [←hγ0] at hF ⊢
    exact hF.hasFDerivAt.comp_hasDerivAt 0 hγd
  have hd0 : fderiv ℝ (bodySupport F) v w=0 := by
    rcases he with he|he
    · have hm : IsLocalMax (fun t => bodySupport F (γ t)) 0 :=
        Filter.Eventually.of_forall fun t => by dsimp only; rw [hγ0]; exact he _ (hγunit t)
      exact hm.hasDerivAt_eq_zero hD
    · have hm : IsLocalMin (fun t => bodySupport F (γ t)) 0 :=
        Filter.Eventually.of_forall fun t => by dsimp only; rw [hγ0]; exact he _ (hγunit t)
      exact hm.hasDerivAt_eq_zero hD
  have hgw : dot g w=0 := by
    change dot (su2BodyGrad F v-(dot v (su2BodyGrad F v)) • v) w=0
    rw [dotSubLeft,dotSmulLeft,hvw,mul_zero,sub_zero]
    rw [su2BodyGrad,roundGradientPairing,hd0]
  have h2 : r^2=dot g g := Real.sq_sqrt (roundDotSelfNonneg g)
  unfold w at hgw
  rw [dotSmulRight,←h2] at hgw
  have hpos : 0<r⁻¹*r^2 := mul_pos (inv_pos.mpr hr) (pow_pos hr 2)
  linarith

theorem actualSU2SupportCriticalExtrema (F : SphereMetric (QIndex 1)) :
    ∃ a b : Vec (Fin 3), dot a a=1 ∧ dot b b=1 ∧
      su2BodySphericalGrad F a=0 ∧ su2BodySphericalGrad F b=0 ∧
      ∀ u, dot u u=1 → bodySupport F a≤bodySupport F u ∧ bodySupport F u≤bodySupport F b := by
  have hc := roundTangentSphereCompact (0:Vec (Fin 3))
  have hne := su2BodySphereNonempty
  have hF := su2BodySupportContinuousOnSphere F
  obtain ⟨a,ha,hamin⟩ := hc.exists_isMinOn hne hF
  obtain ⟨b,hb,hbmax⟩ := hc.exists_isMaxOn hne hF
  have ha1 := (su2BodySphereMember a).mp ha
  have hb1 := (su2BodySphereMember b).mp hb
  have ha' : ∀ u, dot u u=1 → bodySupport F a≤bodySupport F u :=
    fun u hu => hamin ((su2BodySphereMember u).mpr hu)
  have hb' : ∀ u, dot u u=1 → bodySupport F u≤bodySupport F b :=
    fun u hu => hbmax ((su2BodySphereMember u).mpr hu)
  exact ⟨a,b,ha1,hb1,su2BodyExtremalGradientZero F a ha1 (Or.inr ha'),
    su2BodyExtremalGradientZero F b hb1 (Or.inl hb'),fun u hu => ⟨ha' u hu,hb' u hu⟩⟩

theorem actualSU2AntipodalCaseRigidity (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (a : Vec (QIndex 1))
    (hEnd : ∀ γ, UnitGeodesic 3 F γ → γ 0=baseX (by decide : 1≤1) →
      γ Real.pi=a ∧ ∀ t, 0<t → t≤Real.pi → γ t≠baseX (by decide : 1≤1))
    (ha : getQ1 a=Q4.neg Q4.one) :
    ∀ v, dot v v=1 → bodySupport F v=1 := by
  obtain ⟨u,w,hu,hw,huc,hwc,hbounds⟩ := actualSU2SupportCriticalExtrema F
  obtain ⟨hu0,hu2,hue⟩ := actualSU2CriticalEndpoint F hF hAtlas a hEnd u hu huc
  obtain ⟨hw0,hw2,hwe⟩ := actualSU2CriticalEndpoint F hF hAtlas a hEnd w hw hwc
  rw [ha] at hue hwe
  have h1 := su2CriticalAntipodalSupportOne u (bodySupport F u) hu hu0 hu2 hue
  have h2 := su2CriticalAntipodalSupportOne w (bodySupport F w) hw hw0 hw2 hwe
  intro v hv
  obtain ⟨hlo,hhi⟩ := hbounds v hv
  rw [h1] at hlo
  rw [h2] at hhi
  exact le_antisymm hhi hlo

end
end HomogeneousRanders
