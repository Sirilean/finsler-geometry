import HomogeneousRanders.AbstractActualRadialExponentialInverse
import HomogeneousRanders.AbstractActualScalarCommonEndpoint

/-! Actual radial inverse before a genuine first conjugate time.
Unlike the constant-curvature specialization, the proof uses
absence of actual normal Jacobi fields vanishing at the two
endpoints. No scalar sine formula is assumed. -/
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

theorem abstractActualNonconjugateRadialDerivativeInjective
    (w : Vec (Fin n)) (hw : w≠0)
    (hNC : ¬AbstractAtlasConjugateAt A
      (fun t=>G.flow t (abstractActualRadialInitial A i q u₀ w)) ((abstractAtlasGauge A i q).N w))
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
    have hZero : abstractNormalJacobiZeroAt A γ J t := by
      intro k hk
      have htrans := abstractTangentCoordinateTransition A (J t) j k
        (by rw [hJ.1 t]; exact hj') (by rw [hJ.1 t]; exact hk)
      have hzj : abstractTangentCoordinateVelocity A j (J t)=0 := hz0
      rw [htrans,hzj,map_zero]
    have hc0 : c 0=abstractActualRadialInitial A i q u₀ w := by simp [c]
    have hNo : ¬AbstractAtlasConjugateAt A γ t := by
      change ¬AbstractAtlasConjugateAt A (fun s => G.flow s (c 0)) (N.N w)
      rw [hc0]
      exact hNC
    have hAll : ∀ r,abstractNormalJacobiZeroAt A γ J r := by
      intro r
      by_contra hr
      exact hNo ⟨J,hJ,⟨r,hr⟩,hJ0,hZero⟩
    have hNear : ∀ᶠ r in nhds (0:ℝ),abstractUnitStateBase A (γ r)∈(A.chart i).source :=
      ((abstractUnitStateBaseContinuous A).continuousAt.comp
        (abstractAtlasCompleteFlowContinuous A G (c 0)).continuousAt).eventually
        ((A.chart i).open_source.mem_nhds hji)
    have he0 : (fun r=>abstractTangentCoordinateVelocity A i (J r))=ᶠ[nhds (0:ℝ)] fun _=>0 := by
      filter_upwards [hNear] with r hr
      exact hAll r i hr
    have hInit : deriv (fun s : ℝ => abstractStateVelocity A i (c s)) 0=0 := by
      rw [←abstractActualFixedBaseInitialDerivative A G c hc i hji]
      rw [he0.deriv_eq,deriv_const]
    change deriv (fun s : ℝ=>abstractStateVelocity A i (abstractActualRadialInitial A i q u₀ (w+s • b))) 0 = 0 at hInit
    rw [abstractActualRadialInitialVelocityDerivative A i q u₀ w b hw hlam0] at hInit
    exact (smul_eq_zero.mp hInit).resolve_left (inv_ne_zero (N.positiveN w hw).ne')
  intro b c h
  change D b = D c at h
  have he : D (b-c)=0 := by rw [map_sub,h,sub_self]
  exact sub_eq_zero.mp (hi _ he)

theorem abstractActualNonconjugateRadialInteriorLocalHomeomorph
    (hn : 2≤n) (T : ℝ)
    (hFirst : ∀ w : Vec (Fin n),w≠0→AbstractAtlasFirstConjugateAt A
      (fun t=>G.flow t (abstractActualRadialInitial A i q u₀ w)) T) :
    IsLocalHomeomorphOn (abstractActualSignedExp A G i q u₀ 1)
      {w | (abstractAtlasGauge A i q).N w<T} := by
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
      (abstractActualNonconjugateRadialDerivativeInjective A G i q u₀ w hz
        ((hFirst w hz).2.2 _ ((abstractAtlasGauge A i q).positiveN w hz) hw) j hj)
    exact ⟨W,hWo.mem_nhds hwW,hE⟩

end
end HomogeneousRanders
