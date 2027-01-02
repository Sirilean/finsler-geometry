import HomogeneousRanders.ActualSU2TraceDetSqueeze
import HomogeneousRanders.SU2HamiltonAreaFlow

/-! The zero integral gap on the open rectangle implies it is
zero at every interior point (positive measure on nonempty
open subsets), and continuity plus the exact periodic
longitude chart covers the whole sphere. This is the original
trace equality case, with no pointwise hypothesis added. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped Interval
open Filter Topology Set MeasureTheory

private theorem polarAeContinuousZero (g : ℝ × ℝ → ℝ)
    (h : g =ᵐ[su2PolarProductMeasure] (fun _ => (0:ℝ)))
    (hc : ContinuousOn g (Ioo (0:ℝ) (2*Real.pi) ×ˢ Ioo (-1:ℝ) 1)) :
    EqOn g (fun _ => (0:ℝ)) (Ioo (0:ℝ) (2*Real.pi) ×ˢ Ioo (-1:ℝ) 1) := by
  unfold su2PolarProductMeasure su2PolarThetaMeasure su2PolarHeightMeasure at h
  rw [Measure.prod_restrict] at h
  exact Measure.eqOn_open_of_ae_eq h (isOpen_Ioo.prod isOpen_Ioo) hc continuousOn_const

theorem actualSU2GapZeroOpenRectangle (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F)
    (hmean : bodyAreaIntegral F=4*Real.pi)
    (hlower : 4*Real.pi≤∫ q, Real.sqrt (su2AmbientHessianDet F (bodyDirection q.1 q.2))
      ∂su2PolarProductMeasure)
    (θ z : ℝ) (hθ : 0<θ) (hθ' : θ<2*Real.pi) (hz : -1<z) (hz' : z<1) :
    su2GlobalTraceGap F (bodyDirection θ z)=0 := by
  let S := Ioo (0:ℝ) (2*Real.pi) ×ˢ Ioo (-1:ℝ) 1
  have hdir : Continuous (fun q : ℝ×ℝ => bodyDirection q.1 q.2) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [bodyDirection] <;> fun_prop
  have hm : MapsTo (fun q : ℝ × ℝ => bodyDirection q.1 q.2) S su2UnitBodySphere :=
    fun q hq => su2BodyDirectionUnit q.1 q.2 hq.2.1 hq.2.2
  let g := fun q : ℝ×ℝ => su2GlobalTraceGap F (bodyDirection q.1 q.2)
  have hc : ContinuousOn g S := (su2GlobalTraceGapContinuous F).comp hdir.continuousOn hm
  have ha : g =ᵐ[su2PolarProductMeasure] (fun _ => (0:ℝ)) := actualSU2GapIntegralNonnegative F hF hmean hlower
  have he := polarAeContinuousZero g ha hc
  exact @he (θ,z) ⟨⟨hθ,hθ'⟩,⟨hz,hz'⟩⟩

theorem actualSU2GapZeroClosedRectangle (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F)
    (hmean : bodyAreaIntegral F=4*Real.pi)
    (hlower : 4*Real.pi≤∫ q, Real.sqrt (su2AmbientHessianDet F (bodyDirection q.1 q.2))
      ∂su2PolarProductMeasure)
    (θ z : ℝ) (hθ : 0≤θ) (hθ' : θ≤2*Real.pi) (hz : -1≤z) (hz' : z≤1) :
    su2GlobalTraceGap F (bodyDirection θ z)=0 := by
  let S := Ioo (0:ℝ) (2*Real.pi) ×ˢ Ioo (-1:ℝ) 1
  let T := Icc (0:ℝ) (2*Real.pi) ×ˢ Icc (-1:ℝ) 1
  let g := fun q : ℝ×ℝ => su2GlobalTraceGap F (bodyDirection q.1 q.2)
  have hdir : Continuous (fun q : ℝ×ℝ => bodyDirection q.1 q.2) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [bodyDirection] <;> fun_prop
  have hcont : ContinuousOn g T := by
    apply (su2GlobalTraceGapContinuous F).comp hdir.continuousOn
    intro q hq
    exact su2BodyDirectionUnitClosed q.1 q.2 hq.2.1 hq.2.2
  have hTS : S⊆T := by intro q hq; exact ⟨⟨hq.1.1.le,hq.1.2.le⟩,⟨hq.2.1.le,hq.2.2.le⟩⟩
  have hST : closure S=T := by
    unfold S T
    rw [closure_prod_eq,closure_Ioo (ne_of_lt (by positivity : (0:ℝ)<2*Real.pi)),
      closure_Ioo (by norm_num : (-1:ℝ)≠1)]
  let l := nhdsWithin (θ,z) S
  have hne : NeBot l := by
    unfold l
    rw [←mem_closure_iff_nhdsWithin_neBot,hST]
    exact ⟨⟨hθ,hθ'⟩,⟨hz,hz'⟩⟩
  haveI := hne
  have hc := (hcont (θ,z) (show (θ,z)∈T from ⟨⟨hθ,hθ'⟩,⟨hz,hz'⟩⟩)).mono hTS
  have he : g=ᶠ[l] (fun _ => (0:ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact actualSU2GapZeroOpenRectangle F hF hmean hlower q.1 q.2
      hq.1.1 hq.1.2 hq.2.1 hq.2.2
  exact tendsto_nhds_unique (hc.tendsto.congr' he) tendsto_const_nhds

theorem actualSU2LongitudeReduce (θ z : ℝ) :
    ∃ a : ℝ, 0≤a ∧ a<2*Real.pi ∧ bodyDirection a z=bodyDirection θ z := by
  let T := 2*Real.pi
  have hT : 0<T := by unfold T; positivity
  let k := Int.floor (θ/T)
  let a := θ-(k:ℝ)*T
  have h₁ := Int.floor_le (θ/T)
  have h₂ := Int.lt_floor_add_one (θ/T)
  have h₁' := (le_div_iff₀ hT).mp h₁
  have h₂' := (div_lt_iff₀ hT).mp h₂
  refine ⟨a,by dsimp [a,k] at *;linarith,by dsimp [a,k] at *;nlinarith,?_⟩
  have h := (su2HamiltonLongitudeBranch (-k) (θ,z)).1
  simpa [a,T,sub_eq_add_neg] using h

theorem actualSU2GapZeroAllDirections (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F)
    (hmean : bodyAreaIntegral F=4*Real.pi)
    (hlower : 4*Real.pi≤∫ q, Real.sqrt (su2AmbientHessianDet F (bodyDirection q.1 q.2))
      ∂su2PolarProductMeasure) (n : Vec (Fin 3)) (hn : dot n n=1) :
    su2GlobalTraceGap F n=0 := by
  obtain ⟨θ,z,hz,hz',he⟩ := actualBodyDirectionSurjective n hn
  obtain ⟨a,ha,ha',he'⟩ := actualSU2LongitudeReduce θ z
  rw [←he,←he']
  exact actualSU2GapZeroClosedRectangle F hF hmean hlower a z ha ha'.le hz hz'

theorem actualSU2TraceAreaMeanConclusion (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F)
    (hmean : bodyAreaIntegral F=4*Real.pi)
    (hlower : 4*Real.pi≤∫ q, Real.sqrt (su2AmbientHessianDet F (bodyDirection q.1 q.2))
      ∂su2PolarProductMeasure) :
    QuaternionicConclusion F := by
  apply actualSU2ScalarHessianNormalizedConclusion F hF _ hmean
  intro n hn
  exact actualSU2TraceGapZeroScalar F hF n hn
    (actualSU2GapZeroAllDirections F hF hmean hlower n hn)

end
end HomogeneousRanders
