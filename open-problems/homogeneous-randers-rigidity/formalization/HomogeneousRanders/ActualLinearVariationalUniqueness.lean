import HomogeneousRanders.ODEFlowC1Dependence

/-! A bounded continuous actual linear variational equation has
uniqueness in both time directions. This is the ordinary Gronwall
argument on a genuine compact interval, not an assumption about
Finsler Jacobi fields. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology

section LinearODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actualLinearVariationZeroForward (A : ℝ→E→L[ℝ]E) (w : ℝ→E)
    (a b K : ℝ) (hab : a≤b) (hK : 0≤K)
    (hA : ∀ t∈Icc a b,‖A t‖≤K)
    (hD : ∀ t∈Icc a b,HasDerivAt w (A t (w t)) t) (hw : w a=0) :
    ∀ t∈Icc a b,w t=0 := by
  intro t ht
  rcases hab.eq_or_lt with rfl | hab
  · rwa [show t = a from le_antisymm ht.2 ht.1]
  have hbound : ∀ r∈Ico a b,‖A r (w r)‖≤K*‖w r‖+0 := by
    intro r hr
    rw [add_zero]
    exact ((A r).le_opNorm (w r)).trans
      (mul_le_mul (hA r ⟨hr.1,hr.2.le⟩) le_rfl (norm_nonneg _) hK)
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun r hr=>(hD r hr).continuousAt.continuousWithinAt)
    (fun r hr=>(hD r ⟨hr.1,hr.2.le⟩).hasDerivWithinAt)
    (show ‖w a‖≤(0:ℝ) by rw [hw,norm_zero]) hbound t ht
  rw [gronwallBound_ε0,zero_mul] at h
  exact norm_le_zero_iff.mp h

theorem actualLinearVariationZeroBackward (A : ℝ→E→L[ℝ]E) (w : ℝ→E)
    (a b K : ℝ) (hab : a≤b) (hK : 0≤K)
    (hA : ∀ t∈Icc a b,‖A t‖≤K)
    (hD : ∀ t∈Icc a b,HasDerivAt w (A t (w t)) t) (hw : w b=0) :
    ∀ t∈Icc a b,w t=0 := by
  let v := fun t : ℝ=>w (-t)
  let B := fun t : ℝ=>-A (-t)
  have hI : ∀ r∈Icc (-b) (-a),-r∈Icc a b :=
    fun r hr=>⟨by linarith [hr.2],by linarith [hr.1]⟩
  have hB : ∀ r∈Icc (-b) (-a),‖B r‖≤K := by
    intro r hr
    simpa [B] using hA (-r) (hI r hr)
  have hV : ∀ r∈Icc (-b) (-a),HasDerivAt v (B r (v r)) r := by
    intro r hr
    simpa [v,B] using (hD (-r) (hI r hr)).scomp r ((hasDerivAt_id r).neg)
  have h0 : v (-b)=0 := by simpa [v] using hw
  intro t ht
  have h := actualLinearVariationZeroForward B v (-b) (-a) K (by linarith) hK hB hV h0
    (-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
  simpa [v] using h

theorem actualLinearVariationUniqueOnInterval (A : ℝ→E→L[ℝ]E) (u v : ℝ→E)
    (a b r K : ℝ) (hr : r∈Icc a b) (hK : 0≤K)
    (hA : ∀ t∈Icc a b,‖A t‖≤K)
    (hu : ∀ t∈Icc a b,HasDerivAt u (A t (u t)) t)
    (hv : ∀ t∈Icc a b,HasDerivAt v (A t (v t)) t) (h0 : u r=v r) :
    ∀ t∈Icc a b,u t=v t := by
  let w := fun t=>u t-v t
  have hD : ∀ t∈Icc a b,HasDerivAt w (A t (w t)) t := by
    intro t ht
    simpa [w,map_sub] using (hu t ht).sub (hv t ht)
  have hw : w r=0 := sub_eq_zero.mpr h0
  intro t ht
  apply sub_eq_zero.mp
  by_cases htr : t≤r
  · exact actualLinearVariationZeroBackward A w a r K hr.1 hK
      (fun s hs=>hA s ⟨hs.1,hs.2.trans hr.2⟩)
      (fun s hs=>hD s ⟨hs.1,hs.2.trans hr.2⟩) hw t ⟨ht.1,htr⟩
  · exact actualLinearVariationZeroForward A w r b K hr.2 hK
      (fun s hs=>hA s ⟨hr.1.trans hs.1,hs.2⟩)
      (fun s hs=>hD s ⟨hr.1.trans hs.1,hs.2⟩) hw t ⟨le_of_not_ge htr,ht.2⟩

end LinearODE
end
end HomogeneousRanders
