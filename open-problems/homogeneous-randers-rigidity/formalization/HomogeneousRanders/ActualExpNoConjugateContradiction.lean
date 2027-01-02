import HomogeneousRanders.ActualExpForwardLiftCompact
import HomogeneousRanders.ActualCollapsedPolarDomain
import HomogeneousRanders.ActualRadialExpLocalHomeomorph
import HomogeneousRanders.ActualScalarConjugateEquivalence

/-! Genuine radial coordinate paths in a fixed round hemisphere
supply both directions of the covering section construction. Their
forward F-speed is bounded using the original compact round unit
tangent locus. Thus the no-conjugate assumption produces a covering
of the simply connected compact sphere by its noncompact tangent
space, a contradiction. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff

theorem actualGlobalForwardRoundUpper {ι : Type*} [Fintype ι] (F : SphereMetric ι) :
    ∃ B : ℝ,0<B ∧ ∀ x y : Vec ι,OnSphere x→Tangent x y→F.F x y≤B*roundLength y := by
  have hC := F.smoothSlit.continuousOn.mono roundUnitTangentInSlit
  have hBound := (roundUnitTangentLocusCompact.image_of_continuousOn hC).bddAbove
  obtain ⟨B,hB⟩ := hBound
  refine ⟨max B 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro x y hx hy
  by_cases h : y=0
  · rw [h,F.zero x hx];simp [roundLength,dot]
  · let r := roundLength y
    have hr : 0<r := roundLengthPositive y h
    let u := r⁻¹ • y
    have hu : (x,u)∈roundUnitTangentLocus := ⟨hx,tangentScaled _ _ _ hy,normalizedRoundDirection y h⟩
    have hU : F.F x u≤max B 1 := (hB ⟨(x,u),hu,rfl⟩).trans (le_max_left _ _)
    have he := F.posHomogeneous x u r hx hu.2.1 hr
    rw [scaledNormalizedDirection y h] at he
    rw [he]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hU hr.le

def actualExpClamp (t : ℝ) : ℝ := max 0 (min t 1)

theorem actualExpClampMem (t : ℝ) : actualExpClamp t∈Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩

theorem actualExpClampEq (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : actualExpClamp t=t := by
  unfold actualExpClamp
  rw [min_eq_left ht.2,max_eq_right ht.1]

theorem actualExpClampContinuous : Continuous actualExpClamp :=
  continuous_const.max (continuous_id.min continuous_const)

theorem actualProjectedBallScaleMem {n : ℕ} (x : Vec (Fin (n+1)))
    (w : actualBoundaryProjectedBall x) (t : ℝ) (ht : t∈Icc 0 1) :
    t • w.val∈actualBoundaryProjectedBall x := by
  change dot (t • w.val.val) (t • w.val.val)<1
  rw [dotSmulLeft,dotSmulRight]
  have hd := roundDotSelfNonneg w.val.val
  have ht2 : t*t≤1 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  calc
    t*(t*dot w.val.val w.val.val)=(t*t)*dot w.val.val w.val.val:=by ring
    _≤dot w.val.val w.val.val:=mul_le_of_le_one_left hd ht2
    _<1:=w.property

/-- The actual coordinate radial contraction in the open hemisphere.
The clamped time extension is only for global continuity; the path
is genuinely smooth in the open time interval. -/
def actualExpHemisphereRadialFamily {n : ℕ} (x : RoundSphereType n)
    (p : actualBoundaryHemisphere x.val×ℝ) : RoundSphereType n :=
  let e := actualBoundaryHemisphereHomeo x.val x.property
  let w := e p.1
  (e.symm ⟨actualExpClamp p.2 • w.val,
    actualProjectedBallScaleMem x.val w _ (actualExpClampMem p.2)⟩).val

theorem actualExpHemisphereRadialContinuous {n : ℕ} (x : RoundSphereType n) :
    Continuous (actualExpHemisphereRadialFamily x) := by
  let e := actualBoundaryHemisphereHomeo x.val x.property
  have hC : Continuous (fun p : actualBoundaryHemisphere x.val×ℝ =>
      actualExpClamp p.2 • (e p.1).val) :=
    (actualExpClampContinuous.comp continuous_snd).smul
      (continuous_subtype_val.comp (e.continuous.comp continuous_fst))
  exact continuous_subtype_val.comp (e.symm.continuous.comp (hC.subtype_mk _))

theorem actualExpHemisphereRadialZero {n : ℕ} (x : RoundSphereType n)
    (u : actualBoundaryHemisphere x.val) :
    actualExpHemisphereRadialFamily x (u,0)=x := by
  apply Subtype.ext
  change actualExpClamp 0 • (actualBoundaryHemisphereHomeo x.val x.property u).val.val+
    Real.sqrt (1-dot (actualExpClamp 0 • (actualBoundaryHemisphereHomeo x.val x.property u).val.val)
      (actualExpClamp 0 • (actualBoundaryHemisphereHomeo x.val x.property u).val.val)) • x.val=x.val
  simp [actualExpClamp,dot]

theorem actualExpHemisphereRadialOne {n : ℕ} (x : RoundSphereType n)
    (u : actualBoundaryHemisphere x.val) :
    actualExpHemisphereRadialFamily x (u,1)=u.val := by
  let e := actualBoundaryHemisphereHomeo x.val x.property
  change (e.symm ⟨actualExpClamp 1 • (e u).val,_⟩).val=u.val
  have h : (⟨actualExpClamp 1 • (e u).val,actualProjectedBallScaleMem x.val (e u) _
      (actualExpClampMem 1)⟩:actualBoundaryProjectedBall x.val)=e u := by
    apply Subtype.ext
    simp [actualExpClamp]
  rw [h,e.symm_apply_apply]

def actualExpHemisphereCoordinateCurve {n : ℕ} (x : RoundSphereType n)
    (u : actualBoundaryHemisphere x.val) (t : ℝ) : Vec (Fin (n+1)) :=
  let w := (actualBoundaryHemisphereHomeo x.val x.property u).val.val
  t • w+Real.sqrt (1-t^2*dot w w) • x.val

def actualExpHemisphereCoordinateVelocity {n : ℕ} (x : RoundSphereType n)
    (u : actualBoundaryHemisphere x.val) (t : ℝ) : Vec (Fin (n+1)) :=
  let w := (actualBoundaryHemisphereHomeo x.val x.property u).val.val
  w+(-t*dot w w/Real.sqrt (1-t^2*dot w w)) • x.val

theorem actualExpHemisphereCurveEq {n : ℕ} (x : RoundSphereType n)
    (u : actualBoundaryHemisphere x.val) (t : ℝ) (ht : t∈Icc 0 1) :
    (actualExpHemisphereRadialFamily x (u,t)).val=actualExpHemisphereCoordinateCurve x u t := by
  let w := (actualBoundaryHemisphereHomeo x.val x.property u).val.val
  change actualExpClamp t • w+Real.sqrt (1-dot (actualExpClamp t • w) (actualExpClamp t • w)) • x.val=
    t • w+Real.sqrt (1-t^2*dot w w) • x.val
  rw [actualExpClampEq t ht,dotSmulLeft,dotSmulRight]
  congr 2
  ring

theorem actualExpHemisphereSqrtPositive {n : ℕ} (x : RoundSphereType n)
    (u : actualBoundaryHemisphere x.val) (t : ℝ) (ht : t∈Icc 0 1) :
    0<1-t^2*dot (actualBoundaryHemisphereHomeo x.val x.property u).val.val
      (actualBoundaryHemisphereHomeo x.val x.property u).val.val := by
  let w := (actualBoundaryHemisphereHomeo x.val x.property u)
  have h := actualProjectedBallScaleMem x.val w t ht
  change dot (t • w.val.val) (t • w.val.val)<1 at h
  rw [dotSmulLeft,dotSmulRight] at h
  change 0<1-t^2*dot w.val.val w.val.val
  nlinarith

theorem actualExpHemisphereCoordinateDerivative {n : ℕ} (x : RoundSphereType n)
    (u : actualBoundaryHemisphere x.val) (t : ℝ) (ht : t∈Icc 0 1) :
    HasDerivAt (actualExpHemisphereCoordinateCurve x u)
      (actualExpHemisphereCoordinateVelocity x u t) t := by
  let w := (actualBoundaryHemisphereHomeo x.val x.property u).val.val
  let d := dot w w
  have hp : 0<1-t^2*d := actualExpHemisphereSqrtPositive x u t ht
  have hD : HasDerivAt (fun r : ℝ=>1-r^2*d) (-(2*t)*d) t := by
    convert (hasDerivAt_const t (1:ℝ)).sub (((hasDerivAt_id t).pow 2).mul_const d) using 1; simp only [id_eq]; ring
  have hS := hD.sqrt hp.ne'
  have hS' : HasDerivAt (fun r : ℝ=>Real.sqrt (1-r^2*d)) (-t*d/Real.sqrt (1-t^2*d)) t := by
    convert hS using 1
    field_simp [(Real.sqrt_pos.mpr hp).ne']
  have h := ((hasDerivAt_id t).smul_const w).add (hS'.smul_const x.val)
  simpa [actualExpHemisphereCoordinateCurve,actualExpHemisphereCoordinateVelocity,w,d] using h

theorem actualExpHemisphereRadialDerivative {n : ℕ} (x : RoundSphereType n)
    (u : actualBoundaryHemisphere x.val) (t : ℝ) (ht : t∈Ioo 0 1) :
    HasDerivAt (fun t=>(actualExpHemisphereRadialFamily x (u,t)).val)
      (actualExpHemisphereCoordinateVelocity x u t) t := by
  have he : actualExpHemisphereCoordinateCurve x u=ᶠ[nhds t]
      (fun s=>(actualExpHemisphereRadialFamily x (u,s)).val) :=
    Filter.Eventually.mono (Icc_mem_nhds ht.1 ht.2) (fun s hs=>(actualExpHemisphereCurveEq x u s hs).symm)
  exact (actualExpHemisphereCoordinateDerivative x u t ⟨ht.1.le,ht.2.le⟩).congr_of_eventuallyEq he.symm

theorem actualExpHemisphereVelocityContinuous {n : ℕ} (x : RoundSphereType n)
    (u : actualBoundaryHemisphere x.val) :
    ContinuousOn (actualExpHemisphereCoordinateVelocity x u) (Icc 0 1) := by
  let w := (actualBoundaryHemisphereHomeo x.val x.property u).val.val
  let d := dot w w
  change ContinuousOn (fun t : ℝ=>w+(-t*d/Real.sqrt (1-t^2*d)) • x.val) _
  have hC : Continuous (fun t : ℝ=>Real.sqrt (1-t^2*d)) := by fun_prop
  have hN (t : ℝ) (ht : t∈Icc 0 1) : Real.sqrt (1-t^2*d)≠0 :=
    (Real.sqrt_pos.mpr (actualExpHemisphereSqrtPositive x u t ht)).ne'
  exact continuousOn_const.add (((by fun_prop : Continuous (fun t : ℝ=> -t*d)).continuousOn.div
    hC.continuousOn hN).smul continuousOn_const)

/-- The concrete chart segments and their reverses both have
bounded original forward F-speed; this uses compactness of their
coordinate velocities and the true full unit tangent bundle. -/
theorem actualExpHemisphereBothSpeedBounds {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (x : RoundSphereType n) (u : actualBoundaryHemisphere x.val) :
    ∃ M : ℝ,0≤M ∧
      (∀ t∈Ioo (0:ℝ) 1,F.F (actualExpHemisphereRadialFamily x (u,t)).val
        (deriv (fun t=>(actualExpHemisphereRadialFamily x (u,t)).val) t)≤M) ∧
      (∀ t∈Ioo (0:ℝ) 1,F.F (actualExpHemisphereRadialFamily x (u,1-t)).val
        (deriv (fun t=>(actualExpHemisphereRadialFamily x (u,1-t)).val) t)≤M) := by
  obtain ⟨B,hB,hupper⟩ := actualGlobalForwardRoundUpper F
  let v := actualExpHemisphereCoordinateVelocity x u
  have hC := roundLengthContinuous.comp_continuousOn (actualExpHemisphereVelocityContinuous x u)
  obtain ⟨D,hD⟩ := (isCompact_Icc.image_of_continuousOn (f:=fun t=>roundLength (v t)) hC).bddAbove
  let M := B*max D 0
  have hM : 0≤M := mul_nonneg hB.le (le_max_right _ _)
  have hnorm (t : ℝ) (ht : t∈Icc 0 1) : roundLength (v t)≤max D 0 :=
    (hD ⟨t,ht,rfl⟩).trans (le_max_left _ _)
  have htang (t : ℝ) (ht : t∈Ioo 0 1) :
      Tangent (actualExpHemisphereRadialFamily x (u,t)).val (v t) := by
    let c := fun t=>(actualExpHemisphereRadialFamily x (u,t)).val
    have hd := actualExpHemisphereRadialDerivative x u t ht
    have h := dotCurveDerivativeActual c c t (v t) (v t) hd hd
    have he : (fun t=>dot (c t) (c t))=(fun _=>(1:ℝ)) :=
      funext (fun t=>(actualExpHemisphereRadialFamily x (u,t)).property)
    rw [he] at h
    have hh := h.unique (hasDerivAt_const t (1:ℝ))
    change dot (c t) (v t)=0
    rw [dotComm (v t) (c t)] at hh
    linarith
  refine ⟨M,hM,?_,?_⟩
  · intro t ht
    have hd := actualExpHemisphereRadialDerivative x u t ht
    rw [hd.deriv]
    exact (hupper _ _ (actualExpHemisphereRadialFamily x (u,t)).property (htang t ht)).trans
      (mul_le_mul_of_nonneg_left (hnorm t ⟨ht.1.le,ht.2.le⟩) hB.le)
  · intro t ht
    have htr : 1-t∈Ioo (0:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have hclock : HasDerivAt (fun t : ℝ=>1-t) (-1) t := by
      simpa using (hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)
    have hd := (actualExpHemisphereRadialDerivative x u (1-t) htr).scomp t hclock
    have hd' : HasDerivAt (fun t=>(actualExpHemisphereRadialFamily x (u,1-t)).val)
        (-v (1-t)) t := by simpa using hd
    rw [hd'.deriv]
    have htan : Tangent (actualExpHemisphereRadialFamily x (u,1-t)).val (-v (1-t)) := by
      simpa using tangentScaled _ _ (-1:ℝ) (htang (1-t) htr)
    have hn : roundLength (-v (1-t))=roundLength (v (1-t)) := by
      unfold roundLength
      simp [dot]
    exact (hupper _ _ (actualExpHemisphereRadialFamily x (u,1-t)).property htan).trans (by
      rw [hn];exact mul_le_mul_of_nonneg_left (hnorm (1-t) ⟨htr.1.le,htr.2.le⟩) hB.le)

/-- The actual exponential would be a covering if no actual
positive conjugate time existed in any direction. -/
theorem actualNoConjugateExponentialCovering {n : ℕ} (hn : 1<n)
    {F : SphereMetric (Fin (n+1))} {hAtlas : HasAtlas (ι:=Fin (n+1)) n}
    (P : ActualUnitFlowFamily F hAtlas) (x : Vec (Fin (n+1))) (hx : OnSphere x)
    (hf : IsLocalHomeomorph (actualRadialExp P x hx))
    (hNC : ∀ v : collapseTangentSubmodule x,v.val≠0 →
      ¬ConjugateAt n F (fun t=>(P.flow (x,(F.F x v.val)⁻¹ • v.val) t).1) (F.F x v.val)) :
    IsCoveringMap (actualRadialExp P x hx) := by
  apply actualLocalHomeomorphCoveringFromRadialLifts hf
  intro y
  let U := actualBoundaryHemisphere y.val
  let H := actualExpHemisphereRadialFamily y
  have hy : y∈U := by change 0<dot y.val y.val;rw [show dot y.val y.val=1 from y.property];norm_num
  refine ⟨U,hy,actualBoundaryHemisphereOpen y.val,H,actualExpHemisphereRadialContinuous y,
    actualExpHemisphereRadialZero y,actualExpHemisphereRadialOne y,?_,?_⟩
  · intro i u
    obtain ⟨M,hM,hforward,hbackward⟩ := actualExpHemisphereBothSpeedBounds F y u
    have hc : Continuous (fun t=>H (u,t)) := (actualExpHemisphereRadialContinuous y).comp
      (continuous_const.prodMk continuous_id)
    have ha : actualRadialExp P x hx i.val=H (u,0) := by unfold H;rw [actualExpHemisphereRadialZero];exact mem_singleton_iff.mp i.property
    exact actualNoConjugatePathLiftComplete hn P x hx hf hNC _ hc
      (fun t ht=>(actualExpHemisphereRadialDerivative y u t ht).differentiableAt) M hM hforward i.val ha
  · intro a
    let u : U := ⟨actualRadialExp P x hx a.val,a.property⟩
    obtain ⟨M,hM,hforward,hbackward⟩ := actualExpHemisphereBothSpeedBounds F y u
    have hc : Continuous (fun t=>H (u,1-t)) := (actualExpHemisphereRadialContinuous y).comp
      (continuous_const.prodMk (continuous_const.sub continuous_id))
    have hdiff (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) :
        DifferentiableAt ℝ (fun r=>(H (u,1-r)).val) t :=
      (actualExpHemisphereRadialDerivative y u (1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩).differentiableAt.comp t
        ((differentiableAt_const (1:ℝ)).sub differentiableAt_id)
    have ha : actualRadialExp P x hx a.val=H (u,1-0) := by unfold H;rw [sub_zero,actualExpHemisphereRadialOne]
    exact actualNoConjugatePathLiftComplete hn P x hx hf hNC _ hc hdiff M hM hbackward a.val ha

/-- Noncompactness of the actual tangent space is witnessed by
one genuine nonzero tangent vector and its unbounded ray. -/
theorem actualTangentNotCompact {n : ℕ} (hn : 1≤n)
    (F : SphereMetric (Fin (n+1))) (hAtlas : HasAtlas (ι:=Fin (n+1)) n)
    (x : Vec (Fin (n+1))) (hx : OnSphere x) :
    ¬ CompactSpace (collapseTangentSubmodule x) := by
  intro hc
  letI := hc
  let u := Classical.choice (boundaryIndicatrixNonempty hn F hAtlas x hx)
  let v : collapseTangentSubmodule x := ⟨u.val,u.property.1⟩
  have hv : v≠0 := by
    intro h
    have h0 : u.val=0 := congrArg Subtype.val h
    have h1 := u.property.2
    rw [h0,F.zero x hx] at h1
    norm_num at h1
  have hnv : 0<‖v‖ := norm_pos_iff.mpr hv
  obtain ⟨B,hB⟩ := ((isCompact_univ : IsCompact (univ:Set (collapseTangentSubmodule x))).image continuous_norm).bddAbove
  let t := (max B 0+1)/‖v‖
  have ht : 0<t := by dsimp [t];positivity
  have h := hB ⟨t • v,mem_univ _,rfl⟩
  change ‖t • v‖ ≤ B at h
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht] at h
  have he : t*‖v‖=max B 0+1 := div_mul_cancel₀ _ hnv.ne'
  rw [he] at h
  linarith [le_max_left B 0]

theorem actualNoConjugateExpImpossible {n : ℕ} (hn : 1<n)
    {F : SphereMetric (Fin (n+1))} {hAtlas : HasAtlas (ι:=Fin (n+1)) n}
    (P : ActualUnitFlowFamily F hAtlas) (x : Vec (Fin (n+1))) (hx : OnSphere x)
    (hf : IsLocalHomeomorph (actualRadialExp P x hx))
    (hNC : ∀ v : collapseTangentSubmodule x,v.val≠0 →
      ¬ConjugateAt n F (fun t=>(P.flow (x,(F.F x v.val)⁻¹ • v.val) t).1) (F.F x v.val)) :
    False := by
  let E := collapseTangentSubmodule x
  let X := RoundSphereType n
  let f := actualRadialExp P x hx
  letI : CompactSpace X := actualCoordinateSphereCompactSpace n
  letI : SimplyConnectedSpace X := sphereCoordinateSimplyConnected n (by omega)
  letI : PathConnectedSpace X := sphereCoordinatePathConnected n (by omega)
  have hCover : IsCoveringMap f := actualNoConjugateExponentialCovering hn P x hx hf hNC
  have hi : Injective f := coveringSimplyConnectedInjective hCover
  have hs : Surjective f := by
    intro y
    let p : Path (f (0:E)) y := PathConnectedSpace.somePath (f (0:E)) y
    obtain ⟨L⟩ := coveringPathLiftExists hCover p (0:E) rfl
    exact ⟨L.endpoint,coverPathLiftEndpoint L⟩
  let e : E≃ₜ X := (Equiv.ofBijective f ⟨hi,hs⟩).toHomeomorphOfContinuousOpen
    hf.continuous hf.isOpenMap
  have hcomp : IsCompact (univ:Set E) := by
    have h := (isCompact_univ : IsCompact (univ:Set X)).image e.symm.continuous
    simpa [Set.image_univ,e.symm.surjective.range_eq] using h
  exact actualTangentNotCompact (by omega) F hAtlas x hx (isCompact_univ_iff.mp hcomp)


/-- The only no-conjugate input is about the actual orbit.
At zero use the independent strictly differentiable exponential
proof; away from zero use the actual radial/Jacobi linearization
and its ordinary inverse-function theorem. -/
theorem actualNoConjugateGlobalLocalHomeomorph {n : ℕ} (hn : 1<n)
    {F : SphereMetric (Fin (n+1))} {hAtlas : HasAtlas (ι:=Fin (n+1)) n}
    (P : ActualUnitFlowFamily F hAtlas) (x : Vec (Fin (n+1))) (hx : OnSphere x)
    (hNC : ∀ v : collapseTangentSubmodule x,v.val≠0 →
      ¬ConjugateAt n F (fun t=>(P.flow (x,(F.F x v.val)⁻¹ • v.val) t).1) (F.F x v.val)) :
    IsLocalHomeomorph (actualRadialExp P x hx) := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro v
  by_cases hv : v.val=0
  · obtain ⟨ε,hε,hE⟩ := actualBoundaryZeroExponentialOpen hn F hAtlas x hx 1 (by norm_num)
      P.A P.smoothA P.compactA P.registerA P.flow P.initial P.solution P.unitInvariant
    let U : Set (collapseTangentSubmodule x) := {w | F.F x w.val<ε}
    have hU : IsOpen U := isOpen_lt (actualBoundaryTangentNormContinuous (by omega) F hAtlas x hx) continuous_const
    have hvU : v∈U := by change F.F x v.val<ε;rw [hv,F.zero x hx];exact hε
    exact ⟨U,hU.mem_nhds hvU,hE⟩
  · obtain ⟨U,hvU,hU,hE⟩ := actualRadialExpLocalNonconjugate P x hx v hv (hNC v hv)
    exact ⟨U,hU.mem_nhds hvU,hE⟩

/-- At least one true positive conjugate time at an actual unit
initial direction exists. The proof did not assume flag curvature
positive, nor even scalar; that hypothesis is needed subsequently
to identify the common first time. -/
theorem actualPositiveConjugateDirectionExists {n : ℕ} (hn : 1<n)
    {F : SphereMetric (Fin (n+1))} {hAtlas : HasAtlas (ι:=Fin (n+1)) n}
    (P : ActualUnitFlowFamily F hAtlas) (x : Vec (Fin (n+1))) (hx : OnSphere x) :
    ∃ u : BoundaryUnitIndicatrix F x,∃ T : ℝ,0<T ∧
      ConjugateAt n F (fun t=>(P.flow (x,u.val) t).1) T := by
  by_contra h
  have hNC (v : collapseTangentSubmodule x) (hv : v.val≠0) :
      ¬ConjugateAt n F (fun t=>(P.flow (x,(F.F x v.val)⁻¹ • v.val) t).1) (F.F x v.val) := by
    intro hconj
    have hr := F.positive x v.val hx v.property hv
    let u := boundaryNormalize F x v.val hx v.property hr
    exact h ⟨u,F.F x v.val,hr,hconj⟩
  exact actualNoConjugateExpImpossible hn P x hx (actualNoConjugateGlobalLocalHomeomorph hn P x hx hNC) hNC

/-- An attained positive zero of the actual scalar sine solution
has a genuine *first* positive zero. The derivative equal to one
at zero prevents accumulation of positive zeros there, and a
compact zero set supplies its minimum. -/
theorem actualFirstPositiveScalarZero
    (g gp : ℝ→ℝ) (hg : ∀ t,HasDerivAt g (gp t) t)
    (hg0 : g 0=0) (hgp0 : gp 0=1) (T : ℝ) (hT : 0<T) (hzero : g T=0) :
    ∃ t : ℝ,0<t ∧ g t=0 ∧ ∀ r,0<r→ r<t→g r≠0 := by
  have hpos := initialScalarJacobiPositive g (by rw [←hgp0];exact hg 0) hg0
  obtain ⟨δ,hδ,hnear⟩ := Metric.mem_nhdsWithin_iff.mp hpos
  let a := min (δ/2) (T/2)
  have ha : 0<a := lt_min (by positivity) (by positivity)
  have haT : a<T := (min_le_right _ _).trans_lt (by linarith)
  have haδ : a<δ := (min_le_left _ _).trans_lt (by linarith)
  have hsmall (r : ℝ) (hr : 0<r) (hra : r≤a) : 0<g r := by
    apply hnear
    exact ⟨by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hr];exact hra.trans_lt haδ,hr⟩
  have hC : Continuous g := continuous_iff_continuousAt.mpr (fun t=>(hg t).continuousAt)
  let Z : Set ℝ := Icc a T ∩ g ⁻¹' {0}
  have hZ : IsCompact Z := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.inter (isClosed_singleton.preimage hC)) inter_subset_left
  have hZNE : Z.Nonempty := ⟨T,⟨haT.le,le_rfl⟩,hzero⟩
  obtain ⟨t,ht,hmin⟩ := hZ.exists_isMinOn hZNE continuous_id.continuousOn
  refine ⟨t,ha.trans_le ht.1.1,ht.2,?_⟩
  intro r hr hrt hz
  by_cases hra : r≤a
  · exact (hsmall r hr hra).ne' hz
  · have hrZ : r∈Z := ⟨⟨le_of_not_ge hra,hrt.le.trans ht.1.2⟩,hz⟩
    exact (not_le_of_gt hrt) (hmin hrZ)

/-- The true scalar-conjugacy equivalence transfers the genuine
minimum just proved to the paper's actual FirstConjugateAt relation. -/
theorem actualFirstConjugateFromScalarZero {n : ℕ} {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (γ : ℝ→Vec ι) (g gp : ℝ→ℝ)
    (hg : ∀ t,HasDerivAt g (gp t) t) (hg0 : g 0=0) (hgp0 : gp 0=1)
    (hIff : ∀ t,ConjugateAt n F γ t↔g t=0)
    (T : ℝ) (hT : 0<T) (hConj : ConjugateAt n F γ T) :
    ∃ t : ℝ,FirstConjugateAt n F γ t := by
  obtain ⟨t,ht,hgT,hfirst⟩ := actualFirstPositiveScalarZero g gp hg hg0 hgp0 T hT ((hIff T).1 hConj)
  exact ⟨t,ht,(hIff t).2 hgT,fun r hr hrt hc=>hfirst r hr hrt ((hIff r).1 hc)⟩

end
end HomogeneousRanders
