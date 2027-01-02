import HomogeneousRanders.LocalGeodesicEnergy

/-! A true local unit-speed geodesic through any actual unit
tangent initial condition: solve the genuine chart spray, keep
the solution in its slit chart, and use exact energy preservation.
The result is local and does not assume any global continuation. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology

theorem actualLocalUnitGeodesic {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q₀ : Vec (Fin n))
    (x y : Vec ι) (hq₀ : q₀∈C.U) (hx : C.X q₀=x)
    (hy : Tangent x y) (hunit : F.F x y=1) :
    ∃ Q V : ℝ → Vec (Fin n), Q 0=q₀ ∧ fderiv ℝ C.X q₀ (V 0)=y ∧
      ∃ ε>0, ∀ t∈Set.Ioo (-ε) ε,
        Q t∈C.U ∧ V t≠0 ∧ HasDerivAt Q (V t) t ∧
        HasDerivAt V ((-2:ℝ) • spray (chartEnergy F C) (Q t) (V t)) t ∧
        (C.X (Q t), fderiv ℝ C.X (Q t) (V t))∈finslerUnitTangentLocus F ∧
        HasDerivAt (fun r => C.X (Q r)) (fderiv ℝ C.X (Q t) (V t)) t := by
  have hxS : OnSphere x := by rw [←hx]; exact C.sphereImage q₀ hq₀
  have hyne : y≠0 := by
    intro h
    rw [h,F.zero x hxS] at hunit
    norm_num at hunit
  have hyt : Tangent (C.X q₀) y := by rwa [hx]
  obtain ⟨v₀,hv₀,_⟩ := C.tangentBijective q₀ hq₀ y hyt
  have hv₀n : v₀≠0 := by intro h; rw [h,map_zero] at hv₀; exact hyne hv₀.symm
  obtain ⟨Q,V,hQ0,hV0,δ,hδ,hODE⟩ := actualLocalCanonicalGeodesicSolution F C q₀ v₀ hq₀ hv₀n
  have h0 : (0:ℝ)∈Set.Ioo (-δ) δ := ⟨by linarith,hδ⟩
  have hQ : ∀ᶠ t in nhds 0, Q t∈C.U :=
    (hODE 0 h0).1.continuousAt.eventually
      (C.openU.mem_nhds (by rwa [hQ0]))
  have hV : ∀ᶠ t in nhds 0, V t≠0 :=
    (hODE 0 h0).2.continuousAt.eventually_ne (by rwa [hV0])
  obtain ⟨δ1,hδ1,hloc⟩ := eventuallyAtZeroSymmetricInterval _ (hQ.and hV)
  let ε := min δ δ1
  have hε : 0<ε := lt_min hδ hδ1
  have hεδ : ε≤δ := min_le_left _ _
  have hεδ1 : ε≤δ1 := min_le_right _ _
  have hI : ∀ t∈Set.Ioo (-ε) ε, t∈Set.Ioo (-δ) δ ∧ t∈Set.Ioo (-δ1) δ1 := by
    intro t ht
    exact ⟨⟨by linarith [ht.1],ht.2.trans_le hεδ⟩,
      ⟨by linarith [ht.1],ht.2.trans_le hεδ1⟩⟩
  let E := fun r => chartEnergy F C (Q r) (V r)
  have hE0 : E 0=1/2 := by
    unfold E chartEnergy energy
    rw [hQ0,hV0,hx,hv₀,hunit]
    norm_num
  have hEd : ∀ t∈Set.Ioo (-ε) ε, HasDerivAt E 0 t := by
    intro t ht
    obtain ⟨ht0,ht1⟩ := hI t ht
    exact actualChartEnergyDerivativeZero F C Q V t (hloc t ht1).1 (hloc t ht1).2
      (hODE t ht0).1 (hODE t ht0).2
  refine ⟨Q,V,hQ0,by rwa [hV0],ε,hε,?_⟩
  intro t ht
  obtain ⟨ht0,ht1⟩ := hI t ht
  obtain ⟨hq,hv⟩ := hloc t ht1
  obtain ⟨hqd,hvd⟩ := hODE t ht0
  have hEt : E t=1/2 := by
    by_cases h0t : 0≤t
    · have hh := zeroDerivativeOnInterval E 0 t h0t
        (fun r hr => hEd r ⟨by linarith [hr.1],hr.2.trans_lt ht.2⟩)
      rw [hE0] at hh
      exact hh.symm
    · have hh := zeroDerivativeOnInterval E t 0 (le_of_not_ge h0t)
        (fun r hr => hEd r ⟨ht.1.trans_le hr.1,hr.2.trans_lt hε⟩)
      rwa [hE0] at hh
  let z := C.X (Q t)
  let w := fderiv ℝ C.X (Q t) (V t)
  have hz : OnSphere z := C.sphereImage _ hq
  have hw : Tangent z w := C.tangentImage _ hq _
  have hwn : w≠0 := chartTangentNonzero C _ _ hq hv
  have hFw := F.positive z w hz hw hwn
  have hF2 : F.F z w ^2=1 := by
    change (F.F z w)^2/2=1/2 at hEt
    linarith
  have hF1 : F.F z w=1 := by nlinarith
  have hd := ((C.smoothX.contDiffAt (C.openU.mem_nhds hq)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt t hqd
  exact ⟨hq,hv,hqd,hvd,⟨hz,hw,hF1⟩,hd⟩

end
end HomogeneousRanders
