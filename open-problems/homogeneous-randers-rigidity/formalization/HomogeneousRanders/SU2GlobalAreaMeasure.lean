import HomogeneousRanders.SU2GlobalCylinderLift
import Mathlib.MeasureTheory.Function.Floor

/-! Patching the full-time unwrapped maps across the periodic
longitude cuts, and then ignoring the proved null exceptional set.
The images of different pieces cannot overlap, by the genuine
inverse body flow and injectivity of the fundamental cylinder. -/
namespace HomogeneousRanders
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped ContDiff Interval
noncomputable section

def su2HamiltonFundamentalCylinder : Set HamiltonPlane :=
  Ico 0 (2*Real.pi) ×ˢ Ioo (-1) 1

theorem su2HamiltonFundamentalMeasurable : MeasurableSet su2HamiltonFundamentalCylinder :=
  measurableSet_Ico.prod measurableSet_Ioo

theorem su2HamiltonFundamentalStrip : su2HamiltonFundamentalCylinder⊆su2HamiltonCylinderStrip :=
  fun _ h => h.2

theorem su2HamiltonFundamentalBodyInjective :
    InjOn (fun q : HamiltonPlane => bodyDirection q.1 q.2) su2HamiltonFundamentalCylinder := by
  intro p hp q hq he
  have hz : p.2=q.2 := by simpa [bodyDirection] using congrArg (fun v : Vec (Fin 3) => v 2) he
  let r := Real.sqrt (1-p.2^2)
  have hr : 0<r := Real.sqrt_pos.mpr (by nlinarith [hp.2.1,hp.2.2])
  have hc : r*Real.cos p.1=r*Real.cos q.1 := by
    simpa [bodyDirection,←hz,r] using congrArg (fun v : Vec (Fin 3) => v 0) he
  have hs : r*Real.sin p.1=r*Real.sin q.1 := by
    simpa [bodyDirection,←hz,r] using congrArg (fun v : Vec (Fin 3) => v 1) he
  have hcos := mul_left_cancel₀ hr.ne' hc
  have hsin := mul_left_cancel₀ hr.ne' hs
  have h1 : Real.cos (p.1-q.1)=1 := by
    rw [Real.cos_sub,hcos,hsin]
    nlinarith [Real.sin_sq_add_cos_sq q.1]
  have hθ : p.1=q.1 := sub_eq_zero.mp
    ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hp.1.1,hq.1.2])
      (by linarith [hp.1.2,hq.1.1])).mp h1)
  exact Prod.ext hθ hz

def su2HamiltonWrap (q : HamiltonPlane) : HamiltonPlane :=
  (q.1-(⌊q.1/(2*Real.pi)⌋:ℤ)*(2*Real.pi),q.2)

theorem su2HamiltonWrapFundamental (q : HamiltonPlane)
    (hq : q∈su2HamiltonCylinderStrip) :
    su2HamiltonWrap q∈su2HamiltonFundamentalCylinder := by
  let L := 2*Real.pi
  have hL : 0<L := by dsimp [L]; positivity
  let k := ⌊q.1/L⌋
  change (q.1-(k:ℝ)*L,q.2)∈Ico 0 L ×ˢ Ioo (-1:ℝ) 1
  refine ⟨⟨?_,?_⟩,hq⟩
  · have he := (le_div_iff₀ hL).mp (Int.floor_le (q.1/L))
    exact sub_nonneg.mpr he
  · have he := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (q.1/L))
    change q.1<((k:ℝ)+1)*L at he
    linarith

theorem su2HamiltonWrapBody (q : HamiltonPlane) :
    bodyDirection (su2HamiltonWrap q).1 (su2HamiltonWrap q).2=bodyDirection q.1 q.2 := by
  let k := ⌊q.1/(2*Real.pi)⌋
  change bodyDirection (q.1-(k:ℝ)*(2*Real.pi)) q.2=_
  funext i
  fin_cases i <;> simp [bodyDirection]

theorem su2HamiltonWrapMeasurable : Measurable su2HamiltonWrap := by
  unfold su2HamiltonWrap
  fun_prop

def su2ActualCylinderReturn (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3) (T : ℝ) :
    HamiltonPlane → HamiltonPlane := by
  classical
  exact su2HamiltonWrap ∘ (su2ActualCylinderGoodWindow F hF hAtlas T).piecewise
    (fun q => su2ActualCylinderUnwrapped F hF hAtlas q T) (fun _ => (0,0))

theorem su2ActualCylinderReturnMeasurable (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3) (T : ℝ) (hT : 0≤T) :
    Measurable (su2ActualCylinderReturn F hF hAtlas T) := by
  classical
  have hcont : ContinuousOn (fun q => su2ActualCylinderUnwrapped F hF hAtlas q T)
      (su2ActualCylinderGoodWindow F hF hAtlas T) := by
    intro q hq
    obtain ⟨J,hJ,_⟩ := su2ActualCylinderUnwrappedAreaAt F hF hAtlas T hT q hq
    exact hJ.continuousAt.continuousWithinAt
  exact su2HamiltonWrapMeasurable.comp (hcont.measurable_piecewise continuous_const.continuousOn
    (su2ActualCylinderGoodWindowOpen F hF hAtlas T hT).measurableSet)

theorem su2ActualCylinderReturnSpec (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3) (T : ℝ) (hT : 0≤T)
    (q : HamiltonPlane) (hq : q∈su2ActualCylinderGoodWindow F hF hAtlas T) :
    let g := su2ActualCylinderReturn F hF hAtlas T
    g q∈su2HamiltonFundamentalCylinder ∧
    ∃ hqS : q∈su2HamiltonCylinderStrip,
      bodyDirection (g q).1 (g q).2=(actualSU2BodyFlow F hF hAtlas T
      (su2HamiltonCylinderPoint q hqS)).val := by
  have hwin := hq
  obtain ⟨hqS,hqPole⟩ := hq
  have he := su2ActualCylinderUnwrappedSpec F hF hAtlas q hqS (-1) (T+1)
    (by norm_num) (by linarith) hqPole T ⟨by linarith,by linarith⟩
  have hg : su2ActualCylinderReturn F hF hAtlas T q=
      su2HamiltonWrap (su2ActualCylinderUnwrapped F hF hAtlas q T) := by
    classical
    simp [su2ActualCylinderReturn,Set.piecewise,hwin]
  refine ⟨by rw [hg]; exact su2HamiltonWrapFundamental _ he.1,hqS,?_⟩
  rw [hg,su2HamiltonWrapBody]
  exact he.2.2

theorem su2ActualCylinderReturnInjective (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3) (T : ℝ) (hT : 0≤T) :
    InjOn (su2ActualCylinderReturn F hF hAtlas T)
      (su2HamiltonFundamentalCylinder ∩ su2ActualCylinderGoodWindow F hF hAtlas T) := by
  intro p hp q hq he
  obtain ⟨_,hpS,hp'⟩ := su2ActualCylinderReturnSpec F hF hAtlas T hT p hp.2
  obtain ⟨_,hqS,hq'⟩ := su2ActualCylinderReturnSpec F hF hAtlas T hT q hq.2
  have hb : actualSU2BodyFlow F hF hAtlas T (su2HamiltonCylinderPoint p hpS)=
      actualSU2BodyFlow F hF hAtlas T (su2HamiltonCylinderPoint q hqS) :=
    Subtype.ext (by rw [←hp',←hq',he])
  have he' := congrArg (actualSU2BodyFlow F hF hAtlas (-T)) hb
  rw [su2ActualBodyFlowInverse,su2ActualBodyFlowInverse] at he'
  exact su2HamiltonFundamentalBodyInjective hp.1 hq.1 (congrArg Subtype.val he')

/-- On the good part of the fundamental cylinder the full-time
periodic map preserves every measurable area, without requiring
global differentiability of the floor remainder at cuts. -/
theorem su2ActualCylinderReturnImageMeasure (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3) (T : ℝ) (hT : 0≤T)
    (s : Set HamiltonPlane) (hs : MeasurableSet s)
    (hsub : s⊆su2HamiltonFundamentalCylinder ∩ su2ActualCylinderGoodWindow F hF hAtlas T) :
    MeasurableSet (su2ActualCylinderReturn F hF hAtlas T '' s) ∧
      volume (su2ActualCylinderReturn F hF hAtlas T '' s)=volume s := by
  classical
  let U := su2ActualCylinderGoodWindow F hF hAtlas T
  let g := su2ActualCylinderReturn F hF hAtlas T
  let f := fun q => su2ActualCylinderUnwrapped F hF hAtlas q T
  let f₀ := U.piecewise f (fun _ => ((0,0) : HamiltonPlane))
  have hfC : ContinuousOn f U := by
    intro q hq
    obtain ⟨J,hJ,_⟩ := su2ActualCylinderUnwrappedAreaAt F hF hAtlas T hT q hq
    exact hJ.continuousAt.continuousWithinAt
  have hf₀ : Measurable f₀ := hfC.measurable_piecewise continuous_const.continuousOn
    (su2ActualCylinderGoodWindowOpen F hF hAtlas T hT).measurableSet
  let k := fun q : HamiltonPlane => ⌊(f₀ q).1/(2*Real.pi)⌋
  have hk : Measurable k := by dsimp [k]; fun_prop
  let S := fun i : ℤ => s∩{q | k q=i}
  let G := fun i : ℤ => fun q : HamiltonPlane => (-((i:ℝ)*(2*Real.pi)),(0:ℝ))+f q
  have hSm : ∀ i, MeasurableSet (S i) :=
    fun i => hs.inter (hk (measurableSet_singleton i))
  have hSd : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro q hqi hqj
    exact hij (hqi.2.symm.trans hqj.2)
  have hSsub : ∀ i, S i⊆s := fun _ => inter_subset_left
  have hSall : (⋃ i,S i)=s := by
    ext q
    constructor
    · rintro hq
      obtain ⟨i,hi⟩ := mem_iUnion.mp hq
      exact hi.1
    · intro hq
      exact mem_iUnion.mpr ⟨k q,hq,rfl⟩
  have hG : ∀ i, EqOn (G i) g (S i) := by
    intro i q hq
    have hqU := (hsub hq.1).2
    have hkq : (⌊(f q).1/(2*Real.pi)⌋:ℤ)=i := by simpa [k,f₀,Set.piecewise,U,hqU] using hq.2
    simp only [G,g,su2ActualCylinderReturn,Function.comp_apply,Set.piecewise,hqU,if_true,su2HamiltonWrap]
    unfold f at hkq ⊢
    rw [hkq]
    ext <;> simp; ring
  have hArea : ∀ i, ∀ q∈S i, hamiltonPlaneAreaMapAt (G i) q := by
    intro i q hq
    exact hamiltonPlaneAreaMapAtComp _ _ q
      (su2ActualCylinderUnwrappedAreaAt F hF hAtlas T hT q (hsub hq.1).2)
      (hamiltonPlaneTranslateArea (-((i:ℝ)*(2*Real.pi)),0) (f q))
  have hi : InjOn g s := (su2ActualCylinderReturnInjective F hF hAtlas T hT).mono hsub
  have hpieces : ∀ i, MeasurableSet (g '' S i) ∧ volume (g '' S i)=volume (S i) := by
    intro i
    let J := fun q : HamiltonPlane => if hq : q∈S i then Classical.choose (hArea i q hq) else 0
    have hJ : ∀ q∈S i, HasFDerivAt (G i) (J q) q := by
      intro q hq
      simpa [J,hq] using (Classical.choose_spec (hArea i q hq)).1
    have hd : ∀ q∈S i, hamiltonPlaneDet (J q)=1 := by
      intro q hq
      simpa [J,hq] using (Classical.choose_spec (hArea i q hq)).2
    have hgi : InjOn (G i) (S i) := (hi.mono (hSsub i)).congr (hG i).symm
    rw [←(hG i).image_eq]
    exact ⟨measurable_image_of_fderivWithin (hSm i) (fun q hq => (hJ q hq).hasFDerivWithinAt) hgi,
      hamiltonPlaneMeasurePreservation (G i) J (S i) (hSm i) hJ hd hgi⟩
  have hdis : Pairwise (fun i j => Disjoint (g '' S i) (g '' S j)) :=
    fun i j hij => (hSd hij).image hi (hSsub i) (hSsub j)
  change MeasurableSet (g '' s) ∧ volume (g '' s)=volume s
  rw [←hSall,image_iUnion]
  refine ⟨MeasurableSet.iUnion (fun i => (hpieces i).1),?_⟩
  rw [measure_iUnion hdis (fun i => (hpieces i).1),measure_iUnion hSd hSm]
  simp_rw [(fun i => (hpieces i).2)]


theorem su2ActualCylinderReturnMeasurePreserving (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3) (T : ℝ) (hT : 0≤T) :
    Measure.map (su2ActualCylinderReturn F hF hAtlas T) (volume.restrict su2HamiltonFundamentalCylinder)=
      volume.restrict su2HamiltonFundamentalCylinder := by
  let D := su2HamiltonFundamentalCylinder
  let U := su2ActualCylinderGoodWindow F hF hAtlas T
  let Q := D∩U
  let g := su2ActualCylinderReturn F hF hAtlas T
  have hDm : MeasurableSet D := su2HamiltonFundamentalMeasurable
  have hUm : MeasurableSet U := (su2ActualCylinderGoodWindowOpen F hF hAtlas T hT).measurableSet
  have hQm : MeasurableSet Q := hDm.inter hUm
  have hnull : volume (D\U)=0 :=
    le_antisymm ((measure_mono (diff_subset_diff_left su2HamiltonFundamentalStrip)).trans
      (le_of_eq (su2ActualCylinderGoodWindowConull F hF hAtlas T))) (zero_le _)
  have hQnull : volume (D\Q)=0 := by
    have he : D\Q=D\U := by
      ext x
      simp only [Q,mem_diff,mem_inter_iff]
      tauto
    rw [he]
    exact hnull
  have hQD : volume Q=volume D :=
    measure_eq_measure_of_null_diff inter_subset_left hQnull
  obtain ⟨hgm,hgQ⟩ := su2ActualCylinderReturnImageMeasure F hF hAtlas T hT Q hQm Subset.rfl
  have hgD : g '' Q⊆D := by
    rintro _ ⟨q,hq,rfl⟩
    exact (su2ActualCylinderReturnSpec F hF hAtlas T hT q hq.2).1
  have hDfin : volume D≠⊤ := by
    have hsub : D⊆Icc 0 (2*Real.pi) ×ˢ Icc (-1:ℝ) 1 := fun q hq =>
      ⟨⟨hq.1.1,hq.1.2.le⟩,⟨hq.2.1.le,hq.2.2.le⟩⟩
    exact ne_of_lt ((measure_mono hsub).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top)
  have hgQfin : volume (g '' Q)≠⊤ := by rw [hgQ,hQD]; exact hDfin
  have himNull : volume (D\(g '' Q))=0 := by
    rw [measure_diff hgD hgm.nullMeasurableSet hgQfin,hgQ,hQD,tsub_self]
  have hgMeas : Measurable g := su2ActualCylinderReturnMeasurable F hF hAtlas T hT
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hgMeas hs,Measure.restrict_apply (hgMeas hs),Measure.restrict_apply hs]
  change volume (g ⁻¹' s∩D)=volume (s∩D)
  let A := g ⁻¹' s ∩ Q
  have hAm : MeasurableSet A := (hgMeas hs).inter hQm
  have hAQ : A⊆Q := inter_subset_right
  have hAs : A⊆g ⁻¹' s∩D := fun _ hx => ⟨hx.1,hx.2.1⟩
  have hAnull : volume ((g ⁻¹' s∩D)\A)=0 := by
    apply le_antisymm _ (zero_le _)
    refine (measure_mono ?_).trans (le_of_eq hQnull)
    intro x hx
    exact ⟨hx.1.2,fun hxQ => hx.2 ⟨hx.1.1,hxQ⟩⟩
  have hAeq : volume A=volume (g ⁻¹' s∩D) := measure_eq_measure_of_null_diff hAs hAnull
  have him : g '' A=s∩(g '' Q) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hx.1,⟨x,hx.2,rfl⟩⟩
    · rintro ⟨hy,x,hx,rfl⟩
      exact ⟨x,⟨hy,hx⟩,rfl⟩
  have hSnull : volume ((s∩D)\(s∩(g '' Q)))=0 := by
    apply le_antisymm _ (zero_le _)
    refine (measure_mono ?_).trans (le_of_eq himNull)
    intro x hx
    exact ⟨hx.1.2,fun hxin => hx.2 ⟨hx.1.1,hxin⟩⟩
  have hsEq : volume (s∩(g '' Q))=volume (s∩D) :=
    measure_eq_measure_of_null_diff (fun _ hx => ⟨hx.1,hgD hx.2⟩) hSnull
  have hAmeasure := (su2ActualCylinderReturnImageMeasure F hF hAtlas T hT A hAm hAQ).2
  calc
    volume (g ⁻¹' s∩D)=volume A := hAeq.symm
    _=volume (g '' A) := hAmeasure.symm
    _=volume (s∩(g '' Q)) := congrArg volume him
    _=volume (s∩D) := hsEq

open Classical in
def su2HamiltonCylinderBodyTotal (q : HamiltonPlane) : SU2BodySphere :=
  if hq : q∈su2HamiltonCylinderStrip then su2HamiltonCylinderPoint q hq else su2HamiltonPole true

theorem su2HamiltonCylinderBodyTotalMeasurable : Measurable su2HamiltonCylinderBodyTotal := by
  classical
  have hC : ContinuousOn su2HamiltonCylinderBodyTotal su2HamiltonCylinderStrip := by
    rw [continuousOn_iff_continuous_restrict]
    have he : su2HamiltonCylinderStrip.restrict su2HamiltonCylinderBodyTotal=
        fun q : su2HamiltonCylinderStrip => su2HamiltonCylinderPoint q.val q.property := by
      funext q
      simp [su2HamiltonCylinderBodyTotal,q.property]
    rw [he]
    apply Continuous.subtype_mk
    have hc : ContinuousOn (fun q : HamiltonPlane => bodyDirection q.1 q.2) su2HamiltonCylinderStrip :=
      fun q hq => (su2CylinderDirectionSmooth q.1 q.2 hq.1 hq.2).continuousAt.continuousWithinAt
    exact continuousOn_iff_continuous_restrict.mp hc
  have hC' : ContinuousOn su2HamiltonCylinderBodyTotal su2HamiltonCylinderStripᶜ := by
    apply (continuous_const (y := su2HamiltonPole true)).continuousOn.congr
    intro q hq
    have hnot : q∉su2HamiltonCylinderStrip := hq
    simp [su2HamiltonCylinderBodyTotal,hnot]
  simpa [Set.piecewise] using hC.measurable_piecewise hC' su2HamiltonCylinderStripOpen.measurableSet

/-- The unnormalized spherical area of total mass 4π, represented
by the original longitude-height product measure. -/
def su2ActualSphereArea : Measure SU2BodySphere :=
  Measure.map su2HamiltonCylinderBodyTotal (volume.restrict su2HamiltonFundamentalCylinder)

theorem su2ActualFundamentalProductMeasure :
    (volume : Measure HamiltonPlane).restrict su2HamiltonFundamentalCylinder =
      (volume.restrict (Ioo (0:ℝ) (2*Real.pi))).prod (volume.restrict (Ioo (-1:ℝ) 1)) := by
  change (volume : Measure (ℝ×ℝ)).restrict (Ico 0 (2*Real.pi) ×ˢ Ioo (-1:ℝ) 1)=_
  rw [Measure.volume_eq_prod,←Measure.prod_restrict]
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]

/-- Global preservation of the actual spherical area. The orbit map
is the already constructed complete original body flow, not an
auxiliary cylinder dynamics. -/
theorem su2ActualSphereAreaPreserved (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3) (T : ℝ) (hT : 0≤T) :
    Measure.map (actualSU2BodyFlow F hF hAtlas T) su2ActualSphereArea=su2ActualSphereArea := by
  let D := su2HamiltonFundamentalCylinder
  let U := su2ActualCylinderGoodWindow F hF hAtlas T
  let g := su2ActualCylinderReturn F hF hAtlas T
  let n := su2HamiltonCylinderBodyTotal
  let f := actualSU2BodyFlow F hF hAtlas T
  obtain ⟨L,hL⟩ := su2ActualBodyFlowLipschitz F hF hAtlas T
  have hf : Measurable f := hL.continuous.measurable
  have hn : Measurable n := su2HamiltonCylinderBodyTotalMeasurable
  have hg : Measurable g := su2ActualCylinderReturnMeasurable F hF hAtlas T hT
  have hnull : volume (D\U)=0 :=
    le_antisymm ((measure_mono (diff_subset_diff_left su2HamiltonFundamentalStrip)).trans
      (le_of_eq (su2ActualCylinderGoodWindowConull F hF hAtlas T))) (zero_le _)
  have heq : (f ∘ n) =ᵐ[volume.restrict D] (n ∘ g) := by
    apply (ae_restrict_iff' (show MeasurableSet D from su2HamiltonFundamentalMeasurable)).mpr
    filter_upwards [ae_le_set.mpr hnull] with q hq
    intro hqD
    obtain ⟨hgD,hqS,hbody⟩ := su2ActualCylinderReturnSpec F hF hAtlas T hT q (hq hqD)
    have hgS := su2HamiltonFundamentalStrip hgD
    apply Subtype.ext
    simpa [Function.comp_def,n,f,g,su2HamiltonCylinderBodyTotal,hqS,hgS,su2HamiltonCylinderPoint] using hbody.symm
  change Measure.map f (Measure.map n (volume.restrict D))=Measure.map n (volume.restrict D)
  rw [Measure.map_map hf hn,Measure.map_congr heq,←Measure.map_map hn hg]
  rw [su2ActualCylinderReturnMeasurePreserving F hF hAtlas T hT]

end
end HomogeneousRanders
