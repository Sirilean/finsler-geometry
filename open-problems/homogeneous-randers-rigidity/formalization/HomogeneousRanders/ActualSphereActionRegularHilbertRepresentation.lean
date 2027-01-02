import HomogeneousRanders.ActualSphereActionHaarSeparatingEigenspace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Topology.UrysohnsBounded
import Mathlib.Topology.CompactOpen

/-! Actual regular real Hilbert representation of a compact
group on its Haar L² space. Translation is measure-preserving,
the group law is proved on almost-everywhere representatives,
and continuity uses the v4.24 Lp composition theorem. Haar
open positivity and Urysohn separation prove faithfulness. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

section
variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

abbrev HaarRealL2 (μ:Measure G):=Lp ℝ 2 μ

def actualRegularHilbertLinear (μ:Measure G) [μ.IsMulLeftInvariant] (g:G):
    HaarRealL2 μ→ₗᵢ[ℝ]HaarRealL2 μ:=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x:G=>g⁻¹*x) (measurePreserving_mul_left μ g⁻¹)

end

theorem actualRegularHilbertLinear_ae {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ:Measure G) [μ.IsMulLeftInvariant] (g:G) (v:HaarRealL2 μ):
    (actualRegularHilbertLinear μ g v: G→ℝ)=ᵐ[μ] fun x=>v (g⁻¹*x):=
  Lp.coeFn_compMeasurePreserving v (measurePreserving_mul_left μ g⁻¹)

theorem actualRegularHilbertLinear_one {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ:Measure G) [μ.IsMulLeftInvariant] (v:HaarRealL2 μ):
    actualRegularHilbertLinear μ 1 v=v:=by
  apply Lp.ext
  filter_upwards [actualRegularHilbertLinear_ae μ 1 v] with x hx
  simpa using hx

theorem actualRegularHilbertLinear_mul {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ:Measure G) [μ.IsMulLeftInvariant]
    (g h:G) (v:HaarRealL2 μ):
    actualRegularHilbertLinear μ (g*h) v=actualRegularHilbertLinear μ g (actualRegularHilbertLinear μ h v):=by
  apply Lp.ext
  have hh:∀ᵐ x∂μ,(actualRegularHilbertLinear μ h v:G→ℝ) (g⁻¹*x)=v (h⁻¹*(g⁻¹*x)):=
    (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae
      (actualRegularHilbertLinear_ae μ h v)
  filter_upwards [actualRegularHilbertLinear_ae μ (g*h) v,
    actualRegularHilbertLinear_ae μ g (actualRegularHilbertLinear μ h v),hh] with x h1 h2 h3
  rw [h1,h2,h3,mul_inv_rev,mul_assoc]

section
variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

def actualRegularHilbertEquiv (μ:Measure G) [μ.IsMulLeftInvariant] (g:G):
    HaarRealL2 μ≃ₗᵢ[ℝ]HaarRealL2 μ where
  toLinearEquiv:=
    {toLinearMap:=(actualRegularHilbertLinear μ g).toLinearMap
     invFun:=actualRegularHilbertLinear μ g⁻¹
     left_inv:=by intro v;change actualRegularHilbertLinear μ g⁻¹ (actualRegularHilbertLinear μ g v) = v;rw [←actualRegularHilbertLinear_mul,inv_mul_cancel,actualRegularHilbertLinear_one]
     right_inv:=by intro v;change actualRegularHilbertLinear μ g (actualRegularHilbertLinear μ g⁻¹ v) = v;rw [←actualRegularHilbertLinear_mul,mul_inv_cancel,actualRegularHilbertLinear_one]}
  norm_map':=(actualRegularHilbertLinear μ g).norm_map

def actualRegularHilbertRepresentation (μ:Measure G) [μ.IsMulLeftInvariant]:
    G→*(HaarRealL2 μ≃ₗᵢ[ℝ]HaarRealL2 μ) where
  toFun:=actualRegularHilbertEquiv μ
  map_one':=by apply LinearIsometryEquiv.ext;intro v;exact actualRegularHilbertLinear_one μ v
  map_mul':=by intro a b;apply LinearIsometryEquiv.ext;intro v;exact actualRegularHilbertLinear_mul μ a b v

end

theorem actualRegularHilbertRepresentation_orbitContinuous {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ:Measure G)
    [μ.IsMulLeftInvariant] [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ] (v:HaarRealL2 μ):
    Continuous (fun g:G=>actualRegularHilbertRepresentation μ g v):=by
  let f:=fun g:G=>(⟨fun x:G=>g⁻¹*x,continuous_const.mul continuous_id⟩:C(G,G))
  have hf:Continuous f:=ContinuousMap.continuous_of_continuous_uncurry f
    ((continuous_inv.comp continuous_fst).mul continuous_snd)
  exact continuous_const.compMeasurePreservingLp hf (fun g=>measurePreserving_mul_left μ g⁻¹) (by norm_num)

theorem actualRegularHilbertRepresentation_separates {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ:Measure G)
    [μ.IsMulLeftInvariant] [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    (a:G) (ha:a≠1):
    ∃ v:HaarRealL2 μ,actualRegularHilbertRepresentation μ a v≠v:=by
  have haInv:a⁻¹≠1:=by simpa using ha
  obtain ⟨f,hf0,hf1,hfI⟩:=exists_continuous_zero_one_of_isClosed
    (s:=({1}:Set G)) (t:=({a⁻¹}:Set G)) isClosed_singleton isClosed_singleton
    (Set.disjoint_singleton_right.mpr (show a⁻¹ ∉ ({1}:Set G) from haInv))
  have hf:MemLp (f:G→ℝ) 2 μ:=f.continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  let v:=hf.toLp f
  refine ⟨v,?_⟩
  intro h
  have h1:(actualRegularHilbertRepresentation μ a v:G→ℝ)=ᵐ[μ] v:=by rw [h]
  have h2:(actualRegularHilbertRepresentation μ a v:G→ℝ)=ᵐ[μ] (fun x=>v (a⁻¹*x)):=
    actualRegularHilbertLinear_ae μ a v
  have hv:(v:G→ℝ)=ᵐ[μ] f:=hf.coeFn_toLp
  have h3:∀ᵐ x∂μ,v (a⁻¹*x)=f (a⁻¹*x):=
    (measurePreserving_mul_left μ a⁻¹).quasiMeasurePreserving.ae hv
  have he:(fun x:G=>f (a⁻¹*x))=ᵐ[μ] f:=by
    filter_upwards [h3,h2,h1,hv] with x h3x h2x h1x hvx
    exact h3x.symm.trans (h2x.symm.trans (h1x.trans hvx))
  have heq:(fun x:G=>f (a⁻¹*x))=f:=
    (f.continuous.comp (continuous_const.mul continuous_id)).ae_eq_iff_eq μ f.continuous |>.mp he
  have H:=congrFun heq (1:G)
  rw [mul_one,hf1 (mem_singleton _),hf0 (mem_singleton _)] at H
  norm_num at H

end
end HomogeneousRanders
