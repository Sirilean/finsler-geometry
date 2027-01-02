import HomogeneousRanders.ActualContactChartMatrixCovariance

/-! Extend the complete unit flow along the actual positive F-radial
rays, keeping the radius fixed. Its Hilbert-form preservation on
slit-state curves follows from the unit variation theorem and
the proved degree-one fibre momentum. This is the appropriate
homogeneous symplectic flow for disintegration by F-radius. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set
open scoped ContDiff

def actualContactRadius {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (z : Vec ι×Vec ι) : ℝ := F.F z.1 z.2

def actualContactUnitNormalize {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (z : Vec ι×Vec ι) : Vec ι×Vec ι :=
  (z.1,(actualContactRadius F z)⁻¹ • z.2)

def actualContactRadialExpand {ι : Type*} [Fintype ι]
    (r : ℝ) (z : Vec ι×Vec ι) : Vec ι×Vec ι := (z.1,r • z.2)

def actualContactSlitLocus {ι : Type*} [Fintype ι] :
    Set (Vec ι×Vec ι) :=
  {z| OnSphere z.1 ∧ Tangent z.1 z.2 ∧ z.2≠0}

theorem actualContactNormalizeUnit {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (z : Vec ι×Vec ι)
    (hz : z∈actualContactSlitLocus) :
    actualContactUnitNormalize F z∈finslerUnitTangentLocus F := by
  let r := actualContactRadius F z
  have hr : 0<r := F.positive _ _ hz.1 hz.2.1 hz.2.2
  exact ⟨hz.1,tangentScaled z.1 z.2 _ hz.2.1,
    by change F.F z.1 (r⁻¹ • z.2)=1
       rw [F.posHomogeneous _ _ _ hz.1 hz.2.1 (inv_pos.mpr hr)];exact inv_mul_cancel₀ hr.ne'⟩

theorem actualContactNormalizeExpand {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (z : Vec ι×Vec ι)
    (hz : z∈actualContactSlitLocus) :
    actualContactRadialExpand (actualContactRadius F z) (actualContactUnitNormalize F z)=z := by
  have hr : 0<actualContactRadius F z := F.positive _ _ hz.1 hz.2.1 hz.2.2
  unfold actualContactRadialExpand actualContactUnitNormalize
  rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]

def actualContactSlitFlow {ι : Type*} [Fintype ι] {n : ℕ}
    {F : SphereMetric ι} {hAtlas : HasAtlas (ι:=ι) n}
    (P : ActualUnitFlowFamily F hAtlas) (t : ℝ) (z : Vec ι×Vec ι) : Vec ι×Vec ι :=
  actualContactRadialExpand (actualContactRadius F z)
    (P.flow (actualContactUnitNormalize F z) t)

theorem actualContactSlitFlowRadius {ι : Type*} [Fintype ι] {n : ℕ}
    {F : SphereMetric ι} {hAtlas : HasAtlas (ι:=ι) n}
    (P : ActualUnitFlowFamily F hAtlas) (t : ℝ) (z : Vec ι×Vec ι)
    (hz : z∈actualContactSlitLocus) :
    actualContactRadius F (actualContactSlitFlow P t z)=actualContactRadius F z := by
  let r := actualContactRadius F z
  let a := P.flow (actualContactUnitNormalize F z) t
  have ha := P.unitInvariant _ (actualContactNormalizeUnit F z hz) t
  have hr : 0<r := F.positive _ _ hz.1 hz.2.1 hz.2.2
  change F.F a.1 (r • a.2)=r
  rw [F.posHomogeneous _ _ _ ha.1 ha.2.1 hr,ha.2.2,mul_one]

theorem actualContactSlitFlowOnCurve {ι : Type*} [Fintype ι] {n : ℕ}
    {F : SphereMetric ι} {hAtlas : HasAtlas (ι:=ι) n}
    (P : ActualUnitFlowFamily F hAtlas)
    (c : ℝ→Vec ι×Vec ι) (hc : ∀ᶠ s in nhds 0,c s∈actualContactSlitLocus)
    (u w : Vec ι×Vec ι) (hD : HasDerivAt c u 0)
    (hN : HasDerivAt (fun s=>actualContactUnitNormalize F (c s)) w 0)
    (t : ℝ) :
    fderiv ℝ (energy F.F (actualContactSlitFlow P t (c 0)).1)
      (actualContactSlitFlow P t (c 0)).2
      (deriv (fun s=>(actualContactSlitFlow P t (c s)).1) 0)
    =actualHilbertForm F (c 0) u := by
  let z := c 0
  let a := actualContactUnitNormalize F z
  let r := actualContactRadius F z
  have hz : z∈actualContactSlitLocus := hc.self_of_nhds
  have hr : 0<r := F.positive _ _ hz.1 hz.2.1 hz.2.2
  have ha := actualContactNormalizeUnit F z hz
  have hK : ∀ᶠ s in nhds 0,actualContactUnitNormalize F (c s)∈finslerUnitTangentLocus F := by
    filter_upwards [hc] with s hs
    exact actualContactNormalizeUnit F (c s) hs
  let b := P.flow a t
  let U := actualFamilyVariation P a w t
  have hb := P.unitInvariant a ha t
  have hflow := actualFamilyVariationFromCurve P a w _ rfl hN t
  have hbase : deriv (fun s=>(actualContactSlitFlow P t (c s)).1) 0=U.1 :=
    ((ContinuousLinearMap.fst ℝ (Vec ι) (Vec ι)).hasFDerivAt.comp_hasDerivAt 0 hflow).deriv
  have hwu : w.1=u.1 := by
    have h1 := (ContinuousLinearMap.fst ℝ (Vec ι) (Vec ι)).hasFDerivAt.comp_hasDerivAt 0 hD
    have h2 := (ContinuousLinearMap.fst ℝ (Vec ι) (Vec ι)).hasFDerivAt.comp_hasDerivAt 0 hN
    exact h2.unique h1
  have hU := actualFamilyVariationTangent P a w ha _ rfl hN hK t
  have hw := actualFamilyVariationTangent P a w ha _ rfl hN hK 0
  rw [P.initial,actualFamilyVariationInitial] at hw
  have hbn : b.2≠0 := by
    intro h
    have h1 := hb.2.2
    rw [show (P.flow a t).2=0 from h,F.zero _ hb.1] at h1
    norm_num at h1
  have han : a.2≠0 := by
    intro h
    have h1 := ha.2.2
    rw [h,F.zero _ ha.1] at h1
    norm_num at h1
  have hpres := actualHilbertFormFlowPreserved P a w ha _ rfl hN hK t
  rw [hbase]
  change fderiv ℝ (energy F.F b.1) (r • b.2) U.1=actualHilbertForm F z u
  rw [energyDerivativePositiveScale F b.1 b.2 U.1 r hb.1 hb.2.1 hU hbn hr]
  change r*actualHilbertForm F b U=actualHilbertForm F z u
  rw [hpres]
  have hz' := actualContactNormalizeExpand F z hz
  change (a.1,r • a.2)=z at hz'
  rw [←hz']
  unfold actualHilbertForm
  rw [←hwu]
  exact (energyDerivativePositiveScale F a.1 a.2 w.1 r ha.1 ha.2.1 hw han hr).symm

end
end HomogeneousRanders
