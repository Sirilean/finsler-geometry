import HomogeneousRanders.ActualContactSlitFlowInverse
import HomogeneousRanders.CompactUnitTangent

/-! A compact positive-radius shell is a genuine image of the
F-unit tangent locus times a compact interval. Its pushforward
to unit directions will carry the finite contact measure, avoiding
any use of the nonsmooth zero section. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set
open scoped ContDiff

def actualContactShellLocus {ι : Type*} [Fintype ι] (F : SphereMetric ι) :
    Set (Vec ι×Vec ι) :=
  {z | z∈actualContactSlitLocus ∧ actualContactRadius F z∈Icc 1 2}

abbrev ActualContactShell {ι : Type*} [Fintype ι] (F : SphereMetric ι) :=
  {z // z∈actualContactShellLocus F}

theorem actualContactShellImage {ι : Type*} [Fintype ι] (F : SphereMetric ι) :
    actualContactShellLocus F =
      (fun p : (Vec ι×Vec ι)×ℝ=>actualContactRadialExpand p.2 p.1) ''
        (finslerUnitTangentLocus F ×ˢ Icc 1 2) := by
  ext z
  constructor
  · intro hz
    refine ⟨(actualContactUnitNormalize F z,actualContactRadius F z),
      ⟨actualContactNormalizeUnit F z hz.1,hz.2⟩,actualContactNormalizeExpand F z hz.1⟩
  · rintro ⟨⟨a,r⟩,⟨ha,hr⟩,rfl⟩
    have hrp : 0<r := lt_of_lt_of_le (by norm_num) hr.1
    have hn : a.2≠0 := by
      intro h
      have hh := ha.2.2
      rw [h,F.zero _ ha.1] at hh
      norm_num at hh
    refine ⟨⟨ha.1,tangentScaled _ _ _ ha.2.1,smul_ne_zero hrp.ne' hn⟩,?_⟩
    change F.F a.1 (r • a.2)∈Icc 1 2
    rw [F.posHomogeneous _ _ _ ha.1 ha.2.1 hrp,ha.2.2,mul_one]
    exact hr

theorem actualContactShellCompact {ι : Type*} [Fintype ι] (F : SphereMetric ι) :
    IsCompact (actualContactShellLocus F) := by
  rw [actualContactShellImage]
  exact ((actualFinslerUnitTangentCompact F).prod isCompact_Icc).image
    (by unfold actualContactRadialExpand;fun_prop)

def actualContactShellNormalize {ι : Type*} [Fintype ι] (F : SphereMetric ι)
    (z : ActualContactShell F) : UnitTangent F :=
  ⟨actualContactUnitNormalize F z.val,actualContactNormalizeUnit F z.val z.property.1⟩

theorem actualContactShellNormalizeContinuous {ι : Type*} [Fintype ι] (F : SphereMetric ι) :
    Continuous (actualContactShellNormalize F) := by
  apply Continuous.subtype_mk
  apply continuous_iff_continuousAt.mpr
  intro z
  exact (actualContactUnitNormalizeSmooth F z.val z.property.1).continuousAt.comp
    continuous_subtype_val.continuousAt

def actualContactShellFlow {ι : Type*} [Fintype ι] {n : ℕ}
    {F : SphereMetric ι} {hAtlas : HasAtlas (ι:=ι) n}
    (P : ActualUnitFlowFamily F hAtlas) (t : ℝ) (z : ActualContactShell F) :
    ActualContactShell F :=
  ⟨actualContactSlitFlow P t z.val,actualContactSlitFlowInvariant P t z.val z.property.1,
    by rw [actualContactSlitFlowRadius P t z.val z.property.1];exact z.property.2⟩

theorem actualContactShellFlowContinuous {ι : Type*} [Fintype ι] {n : ℕ}
    {F : SphereMetric ι} {hAtlas : HasAtlas (ι:=ι) n}
    (P : ActualUnitFlowFamily F hAtlas) (t : ℝ) :
    Continuous (actualContactShellFlow P t) := by
  apply Continuous.subtype_mk
  apply continuous_iff_continuousAt.mpr
  intro z
  exact (actualContactSlitFlowSmooth P t z.val z.property.1).continuousAt.comp
    continuous_subtype_val.continuousAt

theorem actualContactShellNormalizeFlow {ι : Type*} [Fintype ι] {n : ℕ}
    {F : SphereMetric ι} {hAtlas : HasAtlas (ι:=ι) n}
    (P : ActualUnitFlowFamily F hAtlas) (t : ℝ) (z : ActualContactShell F) :
    (actualContactShellNormalize F (actualContactShellFlow P t z)).val=
      P.flow (actualContactShellNormalize F z).val t := by
  let a := actualContactUnitNormalize F z.val
  let r := actualContactRadius F z.val
  have ha := P.unitInvariant a (actualContactNormalizeUnit F z.val z.property.1) t
  have hr := F.positive _ _ z.property.1.1 z.property.1.2.1 z.property.1.2.2
  exact actualContactNormalizeRadialExpand F _ ha r hr

end
end HomogeneousRanders
