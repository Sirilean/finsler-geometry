import HomogeneousRanders.ActualGlobalAmbientFlow

/-! Complete candidate for the exact original unit-geodesic
existence obligation. A global intrinsic ambient integral curve
exists in the actual unit tangent locus. Uniqueness against each
actual local chart solution proves the original canonical spray
equation in every chart. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ContDiff

theorem actualGlobalUnitGeodesic {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hAtlas : HasAtlas (ι:=ι) n)
    (x y : Vec ι) (hx : OnSphere x) (hy : Tangent x y) (hu : F.F x y=1) :
    ∃ γ : ℝ → Vec ι, UnitGeodesic n F γ ∧ γ 0=x ∧ deriv γ 0=y := by
  let z := (x,y)
  have hz : z∈finslerUnitTangentLocus F := ⟨hx,hy,hu⟩
  obtain ⟨A,L,hL,hA,u,hu0,hus,hdu⟩ := actualGlobalAmbientUnitFlow F hAtlas z hz
  let γ := fun r => (u r).1
  let β := fun r => (u r).2
  have hγ0 : γ 0=x := congrArg Prod.fst hu0
  have hβ0 : β 0=y := congrArg Prod.snd hu0
  have hγs : ContDiff ℝ ∞ γ := contDiff_fst.comp hus
  have hγd : ∀ t, HasDerivAt γ (β t) t := by
    intro t
    have h := (ContinuousLinearMap.fst ℝ (Vec ι) (Vec ι)).hasFDerivAt.comp_hasDerivAt t (hdu t).2
    change HasDerivAt γ (A (u t)).1 t at h
    rw [←hA (hdu t).1,intrinsicAmbientFieldFirstComponent F hAtlas (u t) (hdu t).1] at h
    exact h
  have hunit : ∀ t, OnSphere (γ t) ∧ Tangent (γ t) (deriv γ t) ∧ F.F (γ t) (deriv γ t)=1 := by
    intro t
    rw [(hγd t).deriv]
    exact (hdu t).1
  refine ⟨γ,⟨hγs,hunit,?_⟩,hγ0,(hγd 0).deriv.trans hβ0⟩
  intro C t ht
  let q₀ := C.Y (γ t)
  have hq₀ : q₀∈C.U := chartInverseInDomain C _ ht
  have hbase : C.X q₀=γ t := C.rightInverse _ ht
  obtain ⟨Q,V,hQ0,hV0,ε,hε,hlocal⟩ := actualLocalUnitGeodesic F C q₀ (γ t) (β t)
    hq₀ hbase (hdu t).1.2.1 (hdu t).1.2.2
  let W := fun r => (C.X (Q (r-t)),fderiv ℝ C.X (Q (r-t)) (V (r-t)))
  have hW : ∀ r∈Set.Ioo (t-ε) (t+ε), HasDerivAt W (A (W r)) r ∧ W r∈finslerUnitTangentLocus F := by
    intro r hr
    have hrr : r-t∈Set.Ioo (-ε) ε := ⟨by linarith [hr.1],by linarith [hr.2]⟩
    obtain ⟨hqt,hvt,hQ,hV,hm,hd⟩ := hlocal (r-t) hrr
    have hvel := chartAmbientVelocityDerivative F C Q V (r-t) hqt hQ hV
    have hpair := hd.prodMk hvel
    have hchart : (W r).1∈C.X '' C.U := ⟨Q (r-t),hqt,rfl⟩
    have hAb : A (W r)= (fderiv ℝ C.X (Q (r-t)) (V (r-t)),
        chartAmbientAcceleration F C (Q (r-t)) (V (r-t))) := by
      rw [←hA hm,intrinsicAmbientFieldOnChart F hAtlas C (W r) hm hchart]
      unfold chartAmbientSprayExtension
      change (_,chartAmbientAcceleration F C (C.Y (C.X (Q (r-t))))
        (fderiv ℝ C.Y (C.X (Q (r-t))) (fderiv ℝ C.X (Q (r-t)) (V (r-t)))))=_
      rw [C.leftInverse _ hqt,chartDifferentialLeftInverse C _ _ hqt]
    have hclock : HasDerivAt (fun a : ℝ => a-t) 1 r := (hasDerivAt_id r).sub_const t
    refine ⟨?_,hm⟩
    rw [hAb]
    simpa [W] using hpair.scomp r hclock
  have hWt : u t=W t := by
    change u t=(C.X (Q (t-t)),fderiv ℝ C.X (Q (t-t)) (V (t-t)))
    rw [sub_self,hQ0,hbase,hV0]
  have he := ODE_solution_unique_of_mem_Ioo (v:=fun (_:ℝ) => A)
    (s:=fun _ => (Set.univ:Set (Vec ι × Vec ι)))
    (fun _ _ => hL.lipschitzOnWith)
    (show t∈Set.Ioo (t-ε) (t+ε) from ⟨by linarith,by linarith⟩)
    (fun r _ => ⟨(hdu r).2,Set.mem_univ _⟩)
    (fun r hr => ⟨(hW r hr).1,Set.mem_univ _⟩) hWt
  let q := fun r => C.Y (γ r)
  let Qs := fun r => Q (r-t)
  let Vs := fun r => V (r-t)
  have hqeq : q =ᶠ[nhds t] Qs := by
    filter_upwards [Ioo_mem_nhds (show t-ε<t by linarith) (show t<t+ε by linarith)] with r hr
    have hrr : r-t∈Set.Ioo (-ε) ε := ⟨by linarith [hr.1],by linarith [hr.2]⟩
    have hh := congrArg Prod.fst (he hr)
    change γ r=C.X (Q (r-t)) at hh
    change C.Y (γ r)=Q (r-t)
    rw [hh,C.leftInverse _ (hlocal (r-t) hrr).1]
  have hQderiv : ∀ r∈Set.Ioo (t-ε) (t+ε), HasDerivAt Qs (Vs r) r := by
    intro r hr
    have hrr : r-t∈Set.Ioo (-ε) ε := ⟨by linarith [hr.1],by linarith [hr.2]⟩
    have hclock : HasDerivAt (fun a : ℝ => a-t) 1 r := (hasDerivAt_id r).sub_const t
    simpa [Qs,Vs] using (hlocal (r-t) hrr).2.2.1.scomp r hclock
  have hdeq : deriv q =ᶠ[nhds t] Vs := by
    filter_upwards [hqeq.eventuallyEq_nhds,
      Ioo_mem_nhds (show t-ε<t by linarith) (show t<t+ε by linarith)] with r hr hrt
    exact hr.deriv_eq.trans (hQderiv r hrt).deriv
  have h0 : (0:ℝ)∈Set.Ioo (-ε) ε := ⟨by linarith,hε⟩
  have hclock : HasDerivAt (fun r : ℝ => r-t) 1 t := (hasDerivAt_id t).sub_const t
  have hVderiv : HasDerivAt Vs ((-2:ℝ) • spray (chartEnergy F C) (Qs t) (Vs t)) t := by
    simpa [Vs,Qs] using (hlocal 0 h0).2.2.2.1.scomp_of_eq t hclock (by simp)
  change deriv (deriv q) t=(-2:ℝ) • spray (chartEnergy F C) (q t) (deriv q t)
  rw [hdeq.deriv_eq,hqeq.eq_of_nhds,hdeq.eq_of_nhds]
  exact hVderiv.deriv

theorem actualUnitGeodesicExistence : ActualUnitGeodesicExistenceGoal := by
  intro k hk F hflag x y hx hy hu
  exact actualGlobalUnitGeodesic F hflag.1 x y hx hy hu

theorem actualMixedDScalar : MixedDScalarGoal :=
  mixedDScalarFromActualTransport actualUnitGeodesicExistence actualIsotropyJacobiTransport

end
end HomogeneousRanders
