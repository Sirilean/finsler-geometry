import HomogeneousRanders.AbstractActualRadialExponentialDifferential

/-! The actual nonzero radial differential is injective before
time pi. Its radial and normal summands are orthogonal, and
the proved sin² Gram identity detects every nonzero angular
initial derivative. The ordinary chart inverse theorem then
gives a local open embedding. -/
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

theorem abstractActualRadialInitialVelocityDerivative
    (w b : Vec (Fin n)) (hw : w≠0)
    (hRad : fderiv ℝ (abstractAtlasGauge A i q).N w b=0) :
    deriv (fun s : ℝ=>abstractStateVelocity A i
      (abstractActualRadialInitial A i q u₀ (w+s • b))) 0=
      ((abstractAtlasGauge A i q).N w)⁻¹ • b := by
  let N := abstractAtlasGauge A i q
  have hN := (A.normSlitSmooth i q.val w q.property hw).comp w
    (by fun_prop : ContDiffAt ℝ ∞ (fun z : Vec (Fin n)=>(q.val,z)) w)
  have hline := affineHasDerivAt w b 0
  have hd : HasFDerivAt N.N (fderiv ℝ N.N w) (w+(0:ℝ) • b) := by
    rw [zero_smul,add_zero]
    exact (hN.differentiableAt (by simp)).hasFDerivAt
  have hn := hd.comp_hasDerivAt 0 hline
  have hn' : HasDerivAt (fun s : ℝ=>N.N (w+s • b)) 0 0 := by change fderiv ℝ N.N w b=0 at hRad; rw [hRad] at hn; exact hn
  have hInv := hn'.inv (by simpa using (N.positiveN w hw).ne')
  have hD := hInv.smul hline
  have hD' : HasDerivAt (fun s : ℝ=>(N.N (w+s • b))⁻¹ • (w+s • b)) ((N.N w)⁻¹ • b) 0 := by
    simp at hD
    exact hD
  have he : (fun s : ℝ=>abstractStateVelocity A i (abstractActualRadialInitial A i q u₀ (w+s • b)))=ᶠ[nhds 0]
      (fun s=>(N.N (w+s • b))⁻¹ • (w+s • b)) := by
    filter_upwards [hline.continuousAt.eventually_ne (by simpa using hw)] with s hs
    exact congrArg Prod.snd (abstractActualRadialInitialPositionVelocity A i q u₀ _ hs)
  exact (hD'.congr_of_eventuallyEq he).deriv

theorem abstractActualRadialExponentialDerivativeInjective
    (hK : AbstractAtlasConstantFlag A 1)
    (w : Vec (Fin n)) (hw : w≠0) (hR : (abstractAtlasGauge A i q).N w<Real.pi)
    (j : I) (hj : abstractActualSignedExp A G i q u₀ 1 w∈(A.chart j).source) :
    Injective (fderiv ℝ ((A.chart j)∘abstractActualSignedExp A G i q u₀ 1) w) := by
  let N := abstractAtlasGauge A i q
  let D := fderiv ℝ ((A.chart j)∘abstractActualSignedExp A G i q u₀ 1) w
  have hi : ∀ b,D b=0→b=0 := by
    intro b hb
    let c := fun s : ℝ=>abstractActualRadialInitial A i q u₀ (w+s • b)
    let t := N.N w
    let γ := fun s=>G.flow s (c 0)
    let J := abstractActualInitialJacobi A G c
    let y := abstractStateVelocity A j (γ t)
    let z := abstractTangentCoordinateVelocity A j (J t)
    let B := gMatrix (abstractAtlasEnergy A j) (abstractStatePosition A j (γ t)) y
    let lam := fderiv ℝ N.N w b
    have hc := abstractActualRadialAffineInitialFamily A i q u₀ w b hw
    have hbase := abstractActualRadialAffineFixedBase A i q u₀ w b
    obtain ⟨hJ,hJ0⟩ := abstractActualFixedBaseNormalJacobi A G c hc hbase
    have hj' : abstractUnitStateBase A (γ t)∈(A.chart j).source := by simpa [γ,c,t,N,abstractActualSignedExp] using hj
    have hsplit := abstractActualRadialExponentialDerivative A G i q u₀ 1 w b hw j hj
    have he : D b=lam • y+z := by simpa [D,N,c,t,γ,J,y,z,lam] using hsplit
    rw [hb] at he
    have hnorm : bilinear B y z=0 := (hJ.2 j t hj').2.1
    have hunit : bilinear B y y=1 := by
      unfold B
      rw [abstractAtlasEnergyHessianEuler A j _ _ _ (abstractUnitStateSlit A j (γ t) hj').1
        (abstractUnitStateSlit A j (γ t) hj').2,derivativeCoordinateExpansion]
      have he := abstractAtlasEnergyEuler A j (abstractStatePosition A j (γ t)) y
        (abstractUnitStateSlit A j (γ t) hj').1 (abstractUnitStateSlit A j (γ t) hj').2
      have hL : abstractAtlasEnergy A j (abstractStatePosition A j (γ t)) y=1/2 := by
        unfold abstractAtlasEnergy abstractCoordinateEnergy
        rw [abstractAtlasUnitCoordinateNorm A j (γ t) hj'];norm_num
      rw [hL] at he
      convert he using 1
      · exact Finset.sum_congr rfl (fun k _=>mul_comm _ _)
      · norm_num
    have hlam := congrArg (bilinear B y) he
    rw [bilinearAddSecond,bilinearSmulSecondActual,hnorm,hunit,mul_one,add_zero] at hlam
    have hlam0 : lam=0 := hlam.symm.trans (by simp [bilinear])
    rw [hlam0,zero_smul,zero_add] at he
    have hz0 : z=0 := he.symm
    have hji : abstractUnitStateBase A (γ 0)∈(A.chart i).source := by
      unfold γ;rw [G.initial,abstractActualRadialInitialBase];exact (A.chart i).map_target q.property
    have hSin := abstractActualFixedBaseVariationSinSquare A G c hc hbase hK i hji t
    have hzGram : abstractAtlasGram A (γ t) (J t) (J t)=0 := by
      rw [abstractAtlasGramInChart A j _ _ _ (hJ.1 t) (hJ.1 t) hj']
      unfold abstractAtlasChartGram
      change bilinear B z z=0
      rw [hz0]
      simp [bilinear]
    rw [hzGram] at hSin
    have hsin : Real.sin t≠0 := (Real.sin_pos_of_pos_of_lt_pi (N.positiveN w hw) hR).ne'
    have hZ : bilinear (gMatrix (abstractAtlasEnergy A i) (abstractStatePosition A i (γ 0))
        (abstractStateVelocity A i (γ 0)))
        (deriv (abstractStateVelocity A i ∘ c) 0)
        (deriv (abstractStateVelocity A i ∘ c) 0)=0 :=
      (mul_eq_zero.mp hSin.symm).resolve_left (pow_ne_zero _ hsin)
    have hInit : deriv (abstractStateVelocity A i ∘ c) 0=0 := by
      by_contra hne
      exact (ne_of_gt (A.strongConvex i _ _ _ (abstractUnitStateSlit A i (γ 0) hji).1
        (abstractUnitStateSlit A i (γ 0) hji).2 hne)) hZ
    change deriv (fun s : ℝ=>abstractStateVelocity A i (abstractActualRadialInitial A i q u₀ (w+s • b))) 0 = 0 at hInit
    rw [abstractActualRadialInitialVelocityDerivative A i q u₀ w b hw hlam0] at hInit
    exact (smul_eq_zero.mp hInit).resolve_left (inv_ne_zero (N.positiveN w hw).ne')
  intro b c h
  have he : D (b-c)=0 := by rw [map_sub,h,sub_self]
  exact sub_eq_zero.mp (hi _ he)

theorem abstractActualRadialInteriorLocalHomeomorph
    (hn : 2≤n) (hK : AbstractAtlasConstantFlag A 1) :
    IsLocalHomeomorphOn (abstractActualSignedExp A G i q u₀ 1)
      {w | (abstractAtlasGauge A i q).N w<Real.pi} := by
  apply (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).mpr
  intro w hw
  by_cases hz : w=0
  · subst w
    obtain ⟨r,hr,hE⟩ := abstractActualZeroExponentialOpen A G i q u₀ hn 1 (by norm_num)
    let V := {v : Vec (Fin n) | (abstractAtlasGauge A i q).N v<r}
    have hVo : IsOpen V := isOpen_lt (abstractAtlasGauge A i q).continuousN continuous_const
    have hV0 : (0:Vec (Fin n))∈V := by
      change (abstractAtlasGauge A i q).N 0<r
      rw [(abstractAtlasGauge A i q).zeroN];exact hr
    exact ⟨V,hVo.mem_nhds hV0,hE⟩
  · obtain ⟨j,hj⟩ := A.cover (abstractActualSignedExp A G i q u₀ 1 w)
    obtain ⟨hC,hD⟩ := abstractActualRadialExponentialC1 A G i q u₀ 1 w hz j hj
    obtain ⟨W,hwW,hWo,hE⟩ := abstractTargetChartInverse _ w (A.chart j) hj hC hD
      (abstractActualRadialExponentialDerivativeInjective A G i q u₀ hK w hz hw j hj)
    exact ⟨W,hWo.mem_nhds hwW,hE⟩

end
end HomogeneousRanders
