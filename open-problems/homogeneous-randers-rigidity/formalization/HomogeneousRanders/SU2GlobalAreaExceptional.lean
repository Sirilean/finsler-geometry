import HomogeneousRanders.SU2HamiltonAreaFlow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Algebra.Order.Floor.Ring

/-! The actual complete SU(2) body flow is a bi-Lipschitz
homeomorphism. Initial cylinder points whose trajectories meet
either fixed pole comprise a null set: the inverse flow puts such
points on the pole's actual differentiable orbit, and every such
curve has a null cylinder preimage by local arctangent coordinates
and the two-dimensional zero-determinant image theorem. -/
namespace HomogeneousRanders
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped NNReal ContDiff
noncomputable section

theorem su2ActualBodyFlowDistance (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (K : NNReal)
    (hK : LipschitzOnWith K (su2BodyField F) (roundTangentSphere (0:Vec (Fin 3))))
    (t : ℝ) (x y : SU2BodySphere) :
    dist (actualSU2BodyFlow F hF hAtlas t x) (actualSU2BodyFlow F hF hAtlas t y) ≤
      Real.exp ((K:ℝ)*|t|)*dist x y := by
  let u := actualSU2BodyOrbit F hF hAtlas x
  let v := actualSU2BodyOrbit F hF hAtlas y
  let S := roundTangentSphere (0:Vec (Fin 3))
  have hu := actualSU2BodyOrbitSpec F hF hAtlas x
  have hv := actualSU2BodyOrbitSpec F hF hAtlas y
  have hu0 : u 0=x.val := hu.1
  have hv0 : v 0=y.val := hv.1
  by_cases ht : 0≤t
  · have hg := dist_le_of_trajectories_ODE_of_mem
      (v:=fun (_:ℝ) => su2BodyField F) (s:=fun _ => S) (a:=0) (b:=t)
      (fun _ _ => hK)
      (fun r _ => (hu.2.2.1 r).continuousAt.continuousWithinAt)
      (fun r _ => (hu.2.2.1 r).hasDerivWithinAt)
      (fun r _ => (su2BodySphereMember (u r)).mpr (hu.2.1 r))
      (fun r _ => (hv.2.2.1 r).continuousAt.continuousWithinAt)
      (fun r _ => (hv.2.2.1 r).hasDerivWithinAt)
      (fun r _ => (su2BodySphereMember (v r)).mpr (hv.2.1 r))
      (show dist (u 0) (v 0)≤dist x y by
        rw [hu0,hv0]
        exact le_rfl)
      t ⟨ht,le_rfl⟩
    simpa [actualSU2BodyFlow,abs_of_nonneg ht,sub_zero,mul_comm] using hg
  · have ht' : 0≤-t := neg_nonneg.mpr (le_of_not_ge ht)
    let U := fun r => u (-r)
    let V := fun r => v (-r)
    have hU : ∀ r : ℝ, HasDerivAt U (-su2BodyField F (U r)) r := by
      intro r
      simpa [U] using (hu.2.2.1 (-r)).scomp r (hasDerivAt_neg r)
    have hV : ∀ r : ℝ, HasDerivAt V (-su2BodyField F (V r)) r := by
      intro r
      simpa [V] using (hv.2.2.1 (-r)).scomp r (hasDerivAt_neg r)
    have hneg : LipschitzOnWith K (fun z => -su2BodyField F z) S := by
      simpa using LipschitzWith.id.neg.comp_lipschitzOnWith hK
    have hg := dist_le_of_trajectories_ODE_of_mem
      (v:=fun (_:ℝ) z => -su2BodyField F z) (s:=fun _ => S) (a:=0) (b:= -t)
      (fun _ _ => hneg)
      (fun r _ => (hU r).continuousAt.continuousWithinAt)
      (fun r _ => (hU r).hasDerivWithinAt)
      (fun r _ => (su2BodySphereMember (U r)).mpr (hu.2.1 (-r)))
      (fun r _ => (hV r).continuousAt.continuousWithinAt)
      (fun r _ => (hV r).hasDerivWithinAt)
      (fun r _ => (su2BodySphereMember (V r)).mpr (hv.2.1 (-r)))
      (show dist (U 0) (V 0)≤dist x y by
        change dist (u (-0)) (v (-0))≤dist x y
        rw [neg_zero,hu0,hv0]
        exact le_rfl)
      (-t) ⟨ht',le_rfl⟩
    simpa [U,V,actualSU2BodyFlow,abs_of_neg (lt_of_not_ge ht),sub_zero,mul_comm] using hg

theorem su2ActualBodyFlowLipschitz (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3) (t : ℝ) :
    ∃ L : NNReal, LipschitzWith L (actualSU2BodyFlow F hF hAtlas t) := by
  obtain ⟨K,hK⟩ := su2HamiltonBodyFieldLipschitzOnSphere F
  let L : NNReal := ⟨Real.exp ((K:ℝ)*|t|),by positivity⟩
  exact ⟨L,LipschitzWith.of_dist_le_mul (su2ActualBodyFlowDistance F hF hAtlas K hK t)⟩

theorem su2ActualBodyFlowInverse (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3) (t : ℝ) (x : SU2BodySphere) :
    actualSU2BodyFlow F hF hAtlas (-t) (actualSU2BodyFlow F hF hAtlas t x)=x := by
  rw [←actualSU2BodyFlowAdd,add_neg_cancel,actualSU2BodyFlowZero]

def su2ActualBodyFlowHomeomorph (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3) (t : ℝ) :
    SU2BodySphere ≃ₜ SU2BodySphere where
  toFun := actualSU2BodyFlow F hF hAtlas t
  invFun := actualSU2BodyFlow F hF hAtlas (-t)
  left_inv := su2ActualBodyFlowInverse F hF hAtlas t
  right_inv := fun x => by simpa using su2ActualBodyFlowInverse F hF hAtlas (-t) x
  continuous_toFun := (Classical.choose_spec (su2ActualBodyFlowLipschitz F hF hAtlas t)).continuous
  continuous_invFun := (Classical.choose_spec (su2ActualBodyFlowLipschitz F hF hAtlas (-t))).continuous

/-- An actual differentiable real-parameter curve has planar area zero.
The ordinary Sard theorem in equal dimensions applies to the map
that forgets the second input coordinate. -/
theorem hamiltonDifferentiableCurveImageNull (γ : ℝ → HamiltonPlane) (s : Set ℝ)
    (hγ : ∀ t∈s, DifferentiableAt ℝ γ t) : volume (γ '' s)=0 := by
  let f := fun q : HamiltonPlane => γ q.1
  let D : Set HamiltonPlane := Prod.fst ⁻¹' s
  let P := ContinuousLinearMap.fst ℝ ℝ ℝ
  let A := fun q : HamiltonPlane => (fderiv ℝ γ q.1).comp P
  have hA : ∀ q∈D, HasFDerivWithinAt f (A q) D q := by
    intro q hq
    exact ((hγ q.1 hq).hasFDerivAt.comp q P.hasFDerivAt).hasFDerivWithinAt
  have hd : ∀ q∈D, (A q).det=0 := by
    intro q _
    rw [hamiltonPlaneDetEq]
    simp [A,P,hamiltonPlaneDet,hamiltonPlaneArea]
  letI : (volume : Measure HamiltonPlane).IsAddHaarMeasure := inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure)
  have hzero := addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
    (volume : Measure HamiltonPlane) hA hd
  have hsub : γ '' s⊆f '' D := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨(t,0),ht,rfl⟩
  exact le_antisymm ((measure_mono hsub).trans (le_of_eq hzero)) (zero_le _)

def su2HamiltonLongitudeCos (c : ℝ) (n : Vec (Fin 3)) : ℝ :=
  n 0*Real.cos c+n 1*Real.sin c

def su2HamiltonLongitudeSin (c : ℝ) (n : Vec (Fin 3)) : ℝ :=
  n 1*Real.cos c-n 0*Real.sin c

def su2HamiltonLongitudeRead (c : ℝ) (n : Vec (Fin 3)) : HamiltonPlane :=
  (c+Real.arctan (su2HamiltonLongitudeSin c n/su2HamiltonLongitudeCos c n),n 2)

theorem su2HamiltonLongitudeReadBody (c : ℝ) (q : HamiltonPlane)
    (hq : q∈su2HamiltonCylinderStrip)
    (hθ : -(Real.pi/2)<q.1-c) (hθ' : q.1-c<Real.pi/2) :
    0<su2HamiltonLongitudeCos c (bodyDirection q.1 q.2) ∧
    su2HamiltonLongitudeRead c (bodyDirection q.1 q.2)=q := by
  let r := Real.sqrt (1-q.2^2)
  have hr : 0<r := Real.sqrt_pos.mpr (by nlinarith [hq.1,hq.2])
  have hc : 0<Real.cos (q.1-c) := Real.cos_pos_of_mem_Ioo ⟨hθ,hθ'⟩
  have hcos : su2HamiltonLongitudeCos c (bodyDirection q.1 q.2)=r*Real.cos (q.1-c) := by
    simp [su2HamiltonLongitudeCos,bodyDirection,r,Real.cos_sub]
    ring
  have hsin : su2HamiltonLongitudeSin c (bodyDirection q.1 q.2)=r*Real.sin (q.1-c) := by
    simp [su2HamiltonLongitudeSin,bodyDirection,r,Real.sin_sub]
    ring
  refine ⟨by rw [hcos]; exact mul_pos hr hc,?_⟩
  apply Prod.ext
  · change c+Real.arctan (su2HamiltonLongitudeSin c (bodyDirection q.1 q.2)/
      su2HamiltonLongitudeCos c (bodyDirection q.1 q.2))=q.1
    rw [hsin,hcos]
    have heq : (r*Real.sin (q.1-c))/(r*Real.cos (q.1-c))=Real.tan (q.1-c) := by
      rw [Real.tan_eq_sin_div_cos]
      field_simp [hr.ne',hc.ne']
    rw [heq,Real.arctan_tan hθ hθ']
    ring
  · simp [su2HamiltonLongitudeRead,bodyDirection]

theorem su2HamiltonLongitudeReadDifferentiable (c : ℝ) (n : Vec (Fin 3))
    (hn : su2HamiltonLongitudeCos c n≠0) :
    DifferentiableAt ℝ (su2HamiltonLongitudeRead c) n := by
  have hcos : DifferentiableAt ℝ (su2HamiltonLongitudeCos c) n := by
    unfold su2HamiltonLongitudeCos
    fun_prop
  have hsin : DifferentiableAt ℝ (su2HamiltonLongitudeSin c) n := by
    unfold su2HamiltonLongitudeSin
    fun_prop
  have hdiv : DifferentiableAt ℝ (fun y => su2HamiltonLongitudeSin c y / su2HamiltonLongitudeCos c y) n := by fun_prop (disch := assumption)
  have harg := (Real.differentiableAt_arctan _).comp n hdiv
  exact ((differentiableAt_const c).add harg).prodMk (show DifferentiableAt ℝ (fun y : Vec (Fin 3) => y 2) n by fun_prop)

theorem su2HamiltonLongitudeBranchesCover (θ : ℝ) :
    ∃ k : ℤ, -(Real.pi/2)<θ-(k:ℝ)*(Real.pi/2) ∧ θ-(k:ℝ)*(Real.pi/2)<Real.pi/2 := by
  let a := Real.pi/2
  have ha : 0<a := by dsimp [a]; positivity
  let k := ⌊θ/a⌋
  refine ⟨k,?_⟩
  have h1 := Int.floor_le (θ/a)
  have h2 := Int.lt_floor_add_one (θ/a)
  have h1' : (k:ℝ)*a≤θ := (le_div_iff₀ ha).mp h1
  have h2' : θ<((k:ℝ)+1)*a := (div_lt_iff₀ ha).mp h2
  change -a<θ-(k:ℝ)*a ∧ θ-(k:ℝ)*a<a
  constructor <;> linarith

/-- Every differentiable ambient curve has a zero-area cylinder
preimage away from the two poles, even if it crosses a branch cut. -/
theorem su2HamiltonDifferentiableCurvePreimageNull
    (γ : ℝ → Vec (Fin 3)) (hγ : Differentiable ℝ γ) :
    volume {q : HamiltonPlane | q∈su2HamiltonCylinderStrip ∧
      bodyDirection q.1 q.2∈range γ}=0 := by
  let G := fun k : ℤ => su2HamiltonLongitudeRead ((k:ℝ)*(Real.pi/2)) ∘ γ
  let D := fun k : ℤ => {t : ℝ | su2HamiltonLongitudeCos ((k:ℝ)*(Real.pi/2)) (γ t)≠0}
  have hnull : ∀ k, volume (G k '' D k)=0 := by
    intro k
    exact hamiltonDifferentiableCurveImageNull (G k) (D k)
      (fun t ht => (su2HamiltonLongitudeReadDifferentiable _ _ ht).comp t (hγ t))
  have hsub : {q : HamiltonPlane | q∈su2HamiltonCylinderStrip ∧
      bodyDirection q.1 q.2∈range γ}⊆⋃ k, G k '' D k := by
    intro q hq
    obtain ⟨t,ht⟩ := hq.2
    obtain ⟨k,hk,hk'⟩ := su2HamiltonLongitudeBranchesCover q.1
    obtain ⟨hpos,he⟩ := su2HamiltonLongitudeReadBody ((k:ℝ)*(Real.pi/2)) q hq.1 hk hk'
    apply mem_iUnion.mpr
    refine ⟨k,t,?_,?_⟩
    · change su2HamiltonLongitudeCos ((k:ℝ)*(Real.pi/2)) (γ t)≠0
      rw [ht]
      exact hpos.ne'
    · change su2HamiltonLongitudeRead ((k:ℝ)*(Real.pi/2)) (γ t)=q
      rwa [ht]
  apply le_antisymm _ (zero_le _)
  calc
    _ ≤ volume (⋃ k, G k '' D k) := measure_mono hsub
    _ ≤ ∑' k, volume (G k '' D k) := measure_iUnion_le _
    _ = 0 := by simp_rw [hnull,tsum_zero]


/-- The time and initial point really vary jointly continuously;
the bound is uniform on bounded time intervals. -/
theorem su2ActualBodyFlowJointContinuous (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3) :
    Continuous (fun z : ℝ × SU2BodySphere => actualSU2BodyFlow F hF hAtlas z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let t := z.1
  let x := z.2
  obtain ⟨K,hK⟩ := su2HamiltonBodyFieldLipschitzOnSphere F
  let C := Real.exp ((K:ℝ)*(|t|+1))
  have hC : 0<C := Real.exp_pos _
  have hx : Continuous (fun s => actualSU2BodyFlow F hF hAtlas s x) := by
    apply Continuous.subtype_mk
    exact continuous_iff_continuousAt.mpr
      (fun s => ((actualSU2BodyOrbitSpec F hF hAtlas x).2.2.1 s).continuousAt)
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  have hxt : ContinuousAt (fun s => actualSU2BodyFlow F hF hAtlas s x) t := hx.continuousAt
  obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousAt_iff.mp hxt (ε/2)
    (by positivity)
  let d := min 1 (min δ (ε/(2*C)))
  have hd : 0<d := lt_min zero_lt_one (lt_min hδ (by positivity))
  refine ⟨d,hd,?_⟩
  intro w hw
  have htime : dist w.1 t<d := (le_max_left _ _).trans_lt hw
  have hpoint : dist w.2 x<d := (le_max_right _ _).trans_lt hw
  have ht1 : dist w.1 t<1 := htime.trans_le (min_le_left _ _)
  have htimeδ : dist w.1 t<δ := htime.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hpointε : dist w.2 x<ε/(2*C) := hpoint.trans_le
    ((min_le_right _ _).trans (min_le_right _ _))
  have habs : |w.1|≤|t|+1 := by
    rw [Real.dist_eq] at ht1
    calc
      |w.1|=|(w.1-t)+t| := by rw [sub_add_cancel]
      _ ≤ |w.1-t|+|t| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hexp : Real.exp ((K:ℝ)*|w.1|)≤C :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs K.2)
  have hsmall : C*dist w.2 x<ε/2 := by
    have h := (lt_div_iff₀ (by positivity : 0<2*C)).mp hpointε
    nlinarith
  calc
    dist (actualSU2BodyFlow F hF hAtlas w.1 w.2) (actualSU2BodyFlow F hF hAtlas t x)
        ≤ dist (actualSU2BodyFlow F hF hAtlas w.1 w.2) (actualSU2BodyFlow F hF hAtlas w.1 x)+
          dist (actualSU2BodyFlow F hF hAtlas w.1 x) (actualSU2BodyFlow F hF hAtlas t x) := dist_triangle _ _ _
    _ ≤ C*dist w.2 x+dist (actualSU2BodyFlow F hF hAtlas w.1 x)
          (actualSU2BodyFlow F hF hAtlas t x) :=
      add_le_add_right ((su2ActualBodyFlowDistance F hF hAtlas K hK w.1 w.2 x).trans
        (mul_le_mul_of_nonneg_right hexp dist_nonneg)) _
    _ < ε/2+ε/2 := add_lt_add hsmall (hδ' htimeδ)
    _ = ε := by ring

theorem su2ActualBodyFlowJointMeasurable (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3) :
    Measurable (fun z : ℝ × SU2BodySphere => actualSU2BodyFlow F hF hAtlas z.1 z.2) :=
  (su2ActualBodyFlowJointContinuous F hF hAtlas).measurable

/-- All initial cylinder points that ever hit any one specified body
point are null, using the inverse of the actual complete flow.
This includes non-stationary poles. -/
theorem su2ActualBodyPointHittingNull (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3) (n : SU2BodySphere) :
    volume {q : HamiltonPlane | ∃ hq : q∈su2HamiltonCylinderStrip,
      ∃ t : ℝ, actualSU2BodyFlow F hF hAtlas t (su2HamiltonCylinderPoint q hq)=n}=0 := by
  let γ := actualSU2BodyOrbit F hF hAtlas n
  have hγ : Differentiable ℝ γ := fun t =>
    ((actualSU2BodyOrbitSpec F hF hAtlas n).2.2.1 t).differentiableAt
  have hnull := su2HamiltonDifferentiableCurvePreimageNull γ hγ
  have hsub : {q : HamiltonPlane | ∃ hq : q∈su2HamiltonCylinderStrip,
      ∃ t : ℝ, actualSU2BodyFlow F hF hAtlas t (su2HamiltonCylinderPoint q hq)=n}
      ⊆ {q : HamiltonPlane | q∈su2HamiltonCylinderStrip ∧ bodyDirection q.1 q.2∈range γ} := by
    intro q hq
    obtain ⟨hq,t,ht⟩ := hq
    refine ⟨hq,-t,?_⟩
    have he := su2ActualBodyFlowInverse F hF hAtlas t (su2HamiltonCylinderPoint q hq)
    rw [ht] at he
    exact congrArg Subtype.val he
  exact le_antisymm ((measure_mono hsub).trans (le_of_eq hnull)) (zero_le _)

def su2HamiltonPole (sign : Bool) : SU2BodySphere :=
  ⟨fun i => if i.val=2 then (if sign then 1 else -1) else 0,by
    cases sign <;> norm_num [dot,Fin.sum_univ_succ]⟩

def su2ActualBodyPoleExceptional (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3) : Set HamiltonPlane :=
  {q | ∃ hq : q∈su2HamiltonCylinderStrip, ∃ sign : Bool, ∃ t : ℝ,
    actualSU2BodyFlow F hF hAtlas t (su2HamiltonCylinderPoint q hq)=su2HamiltonPole sign}

theorem su2ActualBodyPoleExceptionalNull (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3) :
    volume (su2ActualBodyPoleExceptional F hF hAtlas)=0 := by
  let S := fun sign : Bool => {q : HamiltonPlane | ∃ hq : q∈su2HamiltonCylinderStrip,
    ∃ t : ℝ, actualSU2BodyFlow F hF hAtlas t (su2HamiltonCylinderPoint q hq)=su2HamiltonPole sign}
  have hs : ∀ sign, volume (S sign)=0 :=
    fun sign => su2ActualBodyPointHittingNull F hF hAtlas (su2HamiltonPole sign)
  have hsub : su2ActualBodyPoleExceptional F hF hAtlas⊆⋃ sign,S sign := by
    rintro q ⟨hq,sign,t,ht⟩
    exact mem_iUnion.mpr ⟨sign,hq,t,ht⟩
  apply le_antisymm _ (zero_le _)
  calc
    _ ≤ volume (⋃ sign,S sign) := measure_mono hsub
    _ ≤ ∑' sign, volume (S sign) := measure_iUnion_le _
    _ = 0 := by simp_rw [hs,tsum_zero]

end
end HomogeneousRanders
