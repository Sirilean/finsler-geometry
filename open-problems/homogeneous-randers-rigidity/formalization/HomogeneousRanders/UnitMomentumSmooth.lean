import HomogeneousRanders.ActualUnitMomentum

/-!
# Joint smoothness of the actual momentum on the slit tangent bundle

Only the original smooth ambient extension of F is used. The partial
energy derivative, round coordinate gradient and tangent projection
are smooth near each actual nonzero tangent pair. Normalizing its
nonzero momentum therefore gives the true smooth co-direction
along a unit geodesic.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff

theorem jointEnergySmooth {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x y : Vec ι)
    (hx : OnSphere x) (hy : Tangent x y) (hyn : y≠0) :
    ContDiffAt ℝ ∞ (fun z : Vec ι × Vec ι => energy F.F z.1 z.2) (x,y) := by
  have hs := F.smoothSlit.contDiffAt
    (slitAmbientOpen.mem_nhds (tangentSlitMember x y hx hy hyn))
  exact (hs.pow 2).div_const 2

theorem jointFibreDerivativeSmooth {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x y : Vec ι)
    (hx : OnSphere x) (hy : Tangent x y) (hyn : y≠0) :
    ContDiffAt ℝ ∞
      (fun z : Vec ι × Vec ι => fderiv ℝ (energy F.F z.1) z.2) (x,y) := by
  let E := fun z : Vec ι × Vec ι => energy F.F z.1 z.2
  let f := fun (z : Vec ι × Vec ι) (w : Vec ι) => energy F.F z.1 w
  let g := fun z : Vec ι × Vec ι => z.2
  have hs := jointEnergySmooth F x y hx hy hyn
  have hmap : ContDiffAt ℝ ∞ (fun z : (Vec ι × Vec ι) × Vec ι => (z.1.1,z.2))
      ((x,y),y) := by fun_prop
  have hf : ContDiffAt ℝ ∞ (Function.uncurry f) ((x,y),g (x,y)) :=
    by
      have he := hs.comp (f := fun z : (Vec ι × Vec ι) × Vec ι => (z.1.1,z.2)) ((x,y),y) hmap
      exact he
  have hg : ContDiffAt ℝ ∞ g (x,y) := by fun_prop
  exact hf.fderiv hg (by simp)

theorem actualMomentumJointSmooth {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x y : Vec ι)
    (hx : OnSphere x) (hy : Tangent x y) (hyn : y≠0) :
    ContDiffAt ℝ ∞ (fun z : Vec ι × Vec ι => primalMomentum F z.1 z.2) (x,y) := by
  let f := fun z : Vec ι × Vec ι => roundGradient (fderiv ℝ (energy F.F z.1) z.2)
  have hf : ContDiffAt ℝ ∞ f (x,y) :=
    (roundGradientLinear (ι:=ι)).toContinuousLinearMap.contDiff.contDiffAt.comp (x,y)
      (jointFibreDerivativeSmooth F x y hx hy hyn)
  have hg : ContDiffAt ℝ ∞ (fun z : Vec ι × Vec ι => dot z.1 (f z)) (x,y) := by
    unfold dot
    fun_prop
  have hh : ContDiffAt ℝ ∞ (fun z : Vec ι × Vec ι => dot z.1 z.1) (x,y) := by unfold dot; fun_prop
  have hden : dot x x≠0 := by rw [show dot x x=1 from hx]; norm_num
  have hd := hg.div hh hden
  have ht : ContDiffAt ℝ ∞ (fun z : Vec ι × Vec ι => f z-
      (dot z.1 (f z)/dot z.1 z.1) • z.1) (x,y) :=
    hf.sub (hd.smul contDiffAt_fst)
  exact ht

theorem actualRoundMomentumJointSmooth {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x y : Vec ι) (hx : OnSphere x)
    (hy : Tangent x y) (hunit : F.F x y=1) :
    ContDiffAt ℝ ∞ (fun z : Vec ι × Vec ι => roundUnitMomentum F z.1 z.2) (x,y) := by
  have hyn : y≠0 := by intro h; rw [h,F.zero x hx] at hunit; norm_num at hunit
  let P := fun z : Vec ι × Vec ι => primalMomentum F z.1 z.2
  have hs : ContDiffAt ℝ ∞ P (x,y) := actualMomentumJointSmooth F x y hx hy hyn
  have hPne : P (x,y)≠0 := actualUnitMomentumNonzero F x y hx hy hunit
  have hdot : ContDiffAt ℝ ∞ (fun z => dot (P z) (P z)) (x,y) := by unfold dot; fun_prop
  have hR : ContDiffAt ℝ ∞ (fun z => roundLength (P z)) (x,y) :=
    hdot.sqrt (ne_of_gt (roundDotSelfPositive _ hPne))
  exact (hR.inv (ne_of_gt (roundLengthPositive _ hPne))).smul hs

theorem actualMomentumAlongUnitGeodesic {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (n : ℕ) (γ : ℝ → Vec ι) (hγ : UnitGeodesic n F γ) :
    ContDiff ℝ ∞ (fun t => roundUnitMomentum F (γ t) (deriv γ t)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  have h1 := hγ.2.1 t
  have hd : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.mp hγ.1).2
  have hmap : ContDiffAt ℝ ∞ (fun s => (γ s,deriv γ s)) t :=
    hγ.1.contDiffAt.prodMk hd.contDiffAt
  exact (actualRoundMomentumJointSmooth F (γ t) (deriv γ t) h1.1 h1.2.1 h1.2.2).comp t hmap

end
end HomogeneousRanders
