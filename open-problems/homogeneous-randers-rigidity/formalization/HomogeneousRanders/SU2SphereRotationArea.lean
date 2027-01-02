import HomogeneousRanders.SU2GlobalAreaMeasure
import HomogeneousRanders.ActualSU2RotatedCoordinates

/-! The actual spherical area is independent of the chosen oriented
orthonormal frame. The local coordinate change has determinant one
because its derivative preserves the actual dot-cross area, and the
same countable measurable cut argument yields the global measure. -/
namespace HomogeneousRanders
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped ContDiff
noncomputable section

def su2SpherePrincipalCoordinates (v : Vec (Fin 3)) : HamiltonPlane :=
  let r := Real.sqrt (1-(v 2)^2)
  let α := Real.arccos (v 0/r)
  (if 0≤v 1 then α else 2*Real.pi-α,v 2)

theorem su2SpherePrincipalCoordinatesMeasurable : Measurable su2SpherePrincipalCoordinates := by
  unfold su2SpherePrincipalCoordinates
  apply Measurable.prodMk
  · apply Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply 1)) <;> fun_prop
  · exact measurable_pi_apply _

theorem su2SpherePrincipalCoordinatesSpec (v : SU2BodySphere)
    (hv : 0<(v.val 0)^2+(v.val 1)^2) :
    su2SpherePrincipalCoordinates v.val∈su2HamiltonFundamentalCylinder ∧
    bodyDirection (su2SpherePrincipalCoordinates v.val).1
      (su2SpherePrincipalCoordinates v.val).2=v.val := by
  let u := v.val
  let r := Real.sqrt (1-(u 2)^2)
  let x := u 0/r
  let y := u 1/r
  let α := Real.arccos x
  have hu := v.property
  simp [dot,Fin.sum_univ_succ] at hu
  have hr2 : 0<1-(u 2)^2 := by change 0<(u 0)^2+(u 1)^2 at hv; nlinarith
  have hr : 0<r := Real.sqrt_pos.mpr hr2
  have hrsq : r^2=(u 0)^2+(u 1)^2 := by
    rw [Real.sq_sqrt hr2.le]
    nlinarith
  have hxy : x^2+y^2=1 := by
    dsimp [x,y]
    field_simp [hr.ne']
    nlinarith
  have hx : -1≤x ∧ x≤1 := by constructor <;> nlinarith [sq_nonneg y]
  have hcos : Real.cos α=x := Real.cos_arccos hx.1 hx.2
  have hsin : Real.sin α=|y| := by
    rw [Real.sin_arccos,show 1-x^2=y^2 by linarith,Real.sqrt_sq_eq_abs]
  have hz : -1<u 2 ∧ u 2<1 := by constructor <;> nlinarith
  by_cases hsign : 0≤u 1
  · have hy : 0≤y := div_nonneg hsign hr.le
    have hα : α∈Ico 0 (2*Real.pi) := ⟨Real.arccos_nonneg _,(Real.arccos_le_pi _).trans_lt (by linarith [Real.pi_pos])⟩
    refine ⟨?_,?_⟩
    · simpa [su2SpherePrincipalCoordinates,u,r,x,α,hsign] using (show (α,u 2)∈su2HamiltonFundamentalCylinder from ⟨hα,hz⟩)
    · change bodyDirection (su2SpherePrincipalCoordinates u).1 (su2SpherePrincipalCoordinates u).2=u
      simp only [su2SpherePrincipalCoordinates,hsign,if_pos]
      change bodyDirection α (u 2)=u
      funext i
      fin_cases i
      · change r*Real.cos α=u 0; rw [hcos]
        dsimp [x]; field_simp
      · change r*Real.sin α=u 1; rw [hsin,abs_of_nonneg hy]
        dsimp [y]; field_simp
      · rfl
  · have hy : y<0 := div_neg_of_neg_of_pos (lt_of_not_ge hsign) hr
    have hxlt : x<1 := by nlinarith
    have hαpos : 0<α := Real.arccos_pos.mpr hxlt
    have hα : 2*Real.pi-α∈Ico 0 (2*Real.pi) :=
      ⟨by linarith [Real.arccos_le_pi x,Real.pi_pos],by linarith⟩
    refine ⟨?_,?_⟩
    · simpa [su2SpherePrincipalCoordinates,u,r,x,α,hsign] using
        (show (2*Real.pi-α,u 2)∈su2HamiltonFundamentalCylinder from ⟨hα,hz⟩)
    · change bodyDirection (su2SpherePrincipalCoordinates u).1 (su2SpherePrincipalCoordinates u).2=u
      simp only [su2SpherePrincipalCoordinates,hsign]
      change bodyDirection (2*Real.pi-α) (u 2)=u
      funext i
      fin_cases i
      · change r*Real.cos (2*Real.pi-α)=u 0
        rw [Real.cos_two_pi_sub,hcos]
        dsimp [x]; field_simp
      · change r*Real.sin (2*Real.pi-α)=u 1
        rw [Real.sin_two_pi_sub,hsin,abs_of_neg hy,neg_neg]
        dsimp [y]; field_simp
      · rfl

theorem su2HamiltonLongitudeReadSphere (c : ℝ) (u : Vec (Fin 3))
    (hu : dot u u=1) (hc : 0<su2HamiltonLongitudeCos c u) :
    su2HamiltonLongitudeRead c u∈su2HamiltonCylinderStrip ∧
    bodyDirection (su2HamiltonLongitudeRead c u).1 (su2HamiltonLongitudeRead c u).2=u := by
  let x := su2HamiltonLongitudeCos c u
  let y := su2HamiltonLongitudeSin c u
  let r := Real.sqrt (1-(u 2)^2)
  have hx : 0<x := hc
  have htr := Real.sin_sq_add_cos_sq c
  have hxy : x^2+y^2=(u 0)^2+(u 1)^2 := by
    dsimp [x,y,su2HamiltonLongitudeCos,su2HamiltonLongitudeSin]
    nlinarith [congrArg (fun z=> (u 0)^2*z) htr,congrArg (fun z=> (u 1)^2*z) htr]
  have hu' : (u 0)^2+(u 1)^2+(u 2)^2=1 := by
    simpa [dot,Fin.sum_univ_succ,pow_two,add_assoc] using hu
  have hr2 : 0<1-(u 2)^2 := by nlinarith [sq_pos_of_pos hx,sq_nonneg y]
  have hr : 0<r := Real.sqrt_pos.mpr hr2
  have hrsq : r^2=x^2+y^2 := by rw [Real.sq_sqrt hr2.le]; linarith
  have hroot : Real.sqrt (1+(y/x)^2)=r/x := by
    have hh : (Real.sqrt (1+(y/x)^2))^2=(r/x)^2 := by
      rw [Real.sq_sqrt (by positivity)]
      field_simp [hx.ne']
      nlinarith
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hh).resolve_right
      (by linarith [Real.sqrt_nonneg (1+(y/x)^2),div_pos hr hx])
  have hcos : Real.cos (Real.arctan (y/x))=x/r := by
    rw [Real.cos_arctan,hroot]
    field_simp [hr.ne',hx.ne']
  have hsin : Real.sin (Real.arctan (y/x))=y/r := by
    rw [Real.sin_arctan,hroot]
    field_simp [hr.ne',hx.ne']
  change (-1<u 2 ∧ u 2<1) ∧ _
  refine ⟨⟨by nlinarith,by nlinarith⟩,?_⟩
  change bodyDirection (c+Real.arctan (y/x)) (u 2)=u
  funext i
  fin_cases i
  · change r*Real.cos (c+Real.arctan (y/x))=u 0
    rw [Real.cos_add,hcos,hsin]
    field_simp [hr.ne']
    dsimp [x,y,su2HamiltonLongitudeCos,su2HamiltonLongitudeSin]
    nlinarith [congrArg (fun z=>u 0*z) htr]
  · change r*Real.sin (c+Real.arctan (y/x))=u 1
    rw [Real.sin_add,hcos,hsin]
    field_simp [hr.ne']
    dsimp [x,y,su2HamiltonLongitudeCos,su2HamiltonLongitudeSin]
    nlinarith [congrArg (fun z=>u 1*z) htr]
  · rfl

def su2SphereRotatedBody (R : Vec (Fin 3) →L[ℝ] Vec (Fin 3))
    (hR : ∀ u v, dot (R u) (R v)=dot u v) (v : SU2BodySphere) : SU2BodySphere :=
  ⟨R v.val,(hR v.val v.val).trans v.property⟩

theorem su2SphereRotatedBodyMeasurable (R : Vec (Fin 3) →L[ℝ] Vec (Fin 3))
    (hR : ∀ u v, dot (R u) (R v)=dot u v) :
    Measurable (su2SphereRotatedBody R hR) := by
  apply Continuous.measurable
  apply Continuous.subtype_mk
  exact R.continuous.comp continuous_subtype_val

/-- The local real coordinate derivative preserves area for every
orientation-preserving dot isometry. -/
theorem su2SphereRotationLocalArea
    (R : Vec (Fin 3) →L[ℝ] Vec (Fin 3))
    (hR : ∀ u v, dot (R u) (R v)=dot u v)
    (hCross : ∀ u v, su2BodyCross (R u) (R v)=R (su2BodyCross u v))
    (c : ℝ) (q : HamiltonPlane) (hq : q∈su2HamiltonCylinderStrip)
    (hc : 0<su2HamiltonLongitudeCos c (R (bodyDirection q.1 q.2))) :
    hamiltonPlaneAreaMapAt (fun p => su2HamiltonLongitudeRead c (R (bodyDirection p.1 p.2))) q := by
  let d := fun p : HamiltonPlane => bodyDirection p.1 p.2
  let G := fun p => su2HamiltonLongitudeRead c (R (d p))
  have hD := (su2CylinderDirectionSmooth q.1 q.2 hq.1 hq.2).differentiableAt (by simp)
  have hU : dot (R (d q)) (R (d q))=1 := (hR _ _).trans (su2BodyDirectionUnit q.1 q.2 hq.1 hq.2)
  obtain ⟨hGS,hG⟩ := su2HamiltonLongitudeReadSphere c (R (d q)) hU hc
  have hDiffG : DifferentiableAt ℝ G q :=
    (su2HamiltonLongitudeReadDifferentiable c (R (d q)) hc.ne').comp (f := fun p => R (d p)) (g := su2HamiltonLongitudeRead c) q (R.differentiableAt.comp q hD)
  let A := fderiv ℝ G q
  have hA : HasFDerivAt G A q := hDiffG.hasFDerivAt
  have hC : ContinuousAt (fun p => su2HamiltonLongitudeCos c (R (d p))) q := by
    have hf : Continuous (su2HamiltonLongitudeCos c) := by unfold su2HamiltonLongitudeCos;fun_prop
    exact hf.continuousAt.comp (R.continuous.continuousAt.comp hD.continuousAt)
  have hPos : ∀ᶠ p in nhds q, 0<su2HamiltonLongitudeCos c (R (d p)) :=
    hC.eventually (Ioi_mem_nhds hc)
  have hEq : (fun p => d (G p)) =ᶠ[nhds q] (fun p => R (d p)) := by
    filter_upwards [hPos,su2HamiltonCylinderStripOpen.mem_nhds hq] with p hp hs
    exact (su2HamiltonLongitudeReadSphere c _ ((hR _ _).trans
      (su2BodyDirectionUnit p.1 p.2 hs.1 hs.2)) hp).2
  have hDD := (su2CylinderDirectionSmooth (G q).1 (G q).2 hGS.1 hGS.2).differentiableAt (by simp)
  have h1 := hDD.hasFDerivAt.comp q hA
  have h2 := R.hasFDerivAt.comp q hD.hasFDerivAt
  have hh := (h1.congr_of_eventuallyEq hEq.symm).unique h2
  have hlin : ∀ u : HamiltonPlane,
      fderiv ℝ d (G q) (A u)=R (fderiv ℝ d q u) := by
    intro u
    exact congrArg (fun B : HamiltonPlane →L[ℝ] Vec (Fin 3) => B u) hh
  have he := su2HamiltonCylinderAreaPullback (G q) hGS (A (1,0)) (A (0,1))
  have he' := su2HamiltonCylinderAreaPullback q hq (1,0) (0,1)
  change dot (d (G q)) (su2BodyCross (fderiv ℝ d (G q) (A (1,0)))
    (fderiv ℝ d (G q) (A (0,1))))=hamiltonPlaneDet A at he
  change d (G q)=R (d q) at hG
  rw [hlin,hlin,hCross,hG,hR] at he
  refine ⟨A,hA,?_⟩
  rw [←he]
  simpa [hamiltonPlaneArea] using he'


theorem su2SphereRotationInjective
    (R : Vec (Fin 3) →L[ℝ] Vec (Fin 3))
    (hR : ∀ u v, dot (R u) (R v)=dot u v) : Function.Injective R := by
  intro u v he
  apply sub_eq_zero.mp
  apply roundDotSelfZero
  rw [←hR,map_sub,he,sub_self]
  simp [dot]

def su2SphereRotationReturn
    (R : Vec (Fin 3) →L[ℝ] Vec (Fin 3)) (hR : ∀ u v, dot (R u) (R v)=dot u v)
    (q : HamiltonPlane) : HamiltonPlane :=
  su2SpherePrincipalCoordinates (su2SphereRotatedBody R hR (su2HamiltonCylinderBodyTotal q)).val

def su2SphereRotationGood
    (R : Vec (Fin 3) →L[ℝ] Vec (Fin 3)) (hR : ∀ u v, dot (R u) (R v)=dot u v) :
    Set HamiltonPlane := su2HamiltonFundamentalCylinder ∩
      {q | let v := su2SphereRotatedBody R hR (su2HamiltonCylinderBodyTotal q)
           0<(v.val 0)^2+(v.val 1)^2}

theorem su2SphereRotationReturnMeasurable
    (R : Vec (Fin 3) →L[ℝ] Vec (Fin 3)) (hR : ∀ u v, dot (R u) (R v)=dot u v) :
    Measurable (su2SphereRotationReturn R hR) :=
  su2SpherePrincipalCoordinatesMeasurable.comp
    (measurable_subtype_coe.comp ((su2SphereRotatedBodyMeasurable R hR).comp
      su2HamiltonCylinderBodyTotalMeasurable))

theorem su2SphereRotationGoodMeasurable
    (R : Vec (Fin 3) →L[ℝ] Vec (Fin 3)) (hR : ∀ u v, dot (R u) (R v)=dot u v) :
    MeasurableSet (su2SphereRotationGood R hR) := by
  let v := fun q => (su2SphereRotatedBody R hR (su2HamiltonCylinderBodyTotal q)).val
  have hv : Measurable v := measurable_subtype_coe.comp
    ((su2SphereRotatedBodyMeasurable R hR).comp su2HamiltonCylinderBodyTotalMeasurable)
  exact su2HamiltonFundamentalMeasurable.inter
    (measurableSet_lt measurable_const (by fun_prop : Measurable (fun q => (v q 0)^2+(v q 1)^2)))

theorem su2SphereRotationGoodConull
    (R : Vec (Fin 3) →L[ℝ] Vec (Fin 3)) (hR : ∀ u v, dot (R u) (R v)=dot u v) :
    volume (su2HamiltonFundamentalCylinder\su2SphereRotationGood R hR)=0 := by
  let D := su2HamiltonFundamentalCylinder
  let n := su2HamiltonCylinderBodyTotal
  let S := fun sign : Bool => {q∈D | su2SphereRotatedBody R hR (n q)=su2HamiltonPole sign}
  have hnull : ∀ sign, volume (S sign)=0 := by
    intro sign
    letI : (volume : Measure HamiltonPlane).IsAddHaarMeasure := inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure)
    apply Set.Subsingleton.measure_zero
    intro p hp q hq
    have he := hp.2.trans hq.2.symm
    have h := su2SphereRotationInjective R hR (congrArg Subtype.val he)
    exact su2HamiltonFundamentalBodyInjective hp.1 hq.1 (by
      simpa [n,su2HamiltonCylinderBodyTotal,su2HamiltonFundamentalStrip hp.1,
        su2HamiltonFundamentalStrip hq.1,su2HamiltonCylinderPoint] using h)
  have hsub : D\su2SphereRotationGood R hR⊆⋃ sign,S sign := by
    intro q hq
    rcases su2BodyUnitHorizontalOrPole (su2SphereRotatedBody R hR (n q)) with hpos|⟨sign,he⟩
    · exact False.elim (hq.2 ⟨hq.1,hpos⟩)
    · exact mem_iUnion.mpr ⟨sign,hq.1,he⟩
  apply le_antisymm _ (zero_le _)
  calc
    _ ≤ volume (⋃ sign,S sign) := measure_mono hsub
    _ ≤ ∑' sign, volume (S sign) := measure_iUnion_le _
    _ = 0 := by simp_rw [hnull,tsum_zero]

theorem su2SphereRotationReturnSpec
    (R : Vec (Fin 3) →L[ℝ] Vec (Fin 3)) (hR : ∀ u v, dot (R u) (R v)=dot u v)
    (q : HamiltonPlane) (hq : q∈su2SphereRotationGood R hR) :
    su2SphereRotationReturn R hR q∈su2HamiltonFundamentalCylinder ∧
      bodyDirection (su2SphereRotationReturn R hR q).1 (su2SphereRotationReturn R hR q).2
      =R (bodyDirection q.1 q.2) := by
  have h := su2SpherePrincipalCoordinatesSpec (su2SphereRotatedBody R hR (su2HamiltonCylinderBodyTotal q)) hq.2
  exact ⟨h.1,by simpa [su2SphereRotationReturn,su2SphereRotatedBody,
    su2HamiltonCylinderBodyTotal,su2HamiltonFundamentalStrip hq.1,su2HamiltonCylinderPoint] using h.2⟩

theorem su2SphereRotationReturnInjective
    (R : Vec (Fin 3) →L[ℝ] Vec (Fin 3)) (hR : ∀ u v, dot (R u) (R v)=dot u v) :
    InjOn (su2SphereRotationReturn R hR) (su2SphereRotationGood R hR) := by
  intro p hp q hq he
  have h1 := (su2SphereRotationReturnSpec R hR p hp).2
  have h2 := (su2SphereRotationReturnSpec R hR q hq).2
  exact su2HamiltonFundamentalBodyInjective hp.1 hq.1 (su2SphereRotationInjective R hR
    (by rw [←h1,←h2,he]))

theorem su2SphereRotationReturnImageMeasure
    (R : Vec (Fin 3) →L[ℝ] Vec (Fin 3))
    (hR : ∀ u v, dot (R u) (R v)=dot u v)
    (hCross : ∀ u v, su2BodyCross (R u) (R v)=R (su2BodyCross u v))
    (s : Set HamiltonPlane) (hs : MeasurableSet s) (hsub : s⊆su2SphereRotationGood R hR) :
    MeasurableSet (su2SphereRotationReturn R hR '' s) ∧
      volume (su2SphereRotationReturn R hR '' s)=volume s := by
  let g := su2SphereRotationReturn R hR
  let L := Real.pi/2
  have hL : 0<L := by dsimp [L]; positivity
  let k := fun q => ⌊(g q).1/L⌋₊
  have hk : Measurable k := by
    have hg : Measurable g := su2SphereRotationReturnMeasurable R hR
    dsimp [k]; fun_prop
  let S := fun i : ℕ => s∩{q | k q=i}
  let G := fun i : ℕ => fun q : HamiltonPlane => su2HamiltonLongitudeRead ((i:ℝ)*L) (R (bodyDirection q.1 q.2))
  have hSm : ∀ i, MeasurableSet (S i) :=
    fun i => hs.inter (hk (measurableSet_singleton i))
  have hdis : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro q hqi hqj
    exact hij (hqi.2.symm.trans hqj.2)
  have hSunion : (⋃ i,S i)=s := by
    ext q
    constructor
    · intro hq
      obtain ⟨i,hi⟩ := mem_iUnion.mp hq
      exact hi.1
    · intro hq
      exact mem_iUnion.mpr ⟨k q,hq,rfl⟩
  have hRead : ∀ i, ∀ q∈S i, 0<su2HamiltonLongitudeCos ((i:ℝ)*L) (R (bodyDirection q.1 q.2))
      ∧ G i q=g q := by
    intro i q hq
    obtain ⟨hgD,hgB⟩ := su2SphereRotationReturnSpec R hR q (hsub hq.1)
    have hnonneg : 0≤(g q).1/L := div_nonneg hgD.1.1 hL.le
    have hlow := (le_div_iff₀ hL).mp (Nat.floor_le hnonneg)
    have hhigh := (div_lt_iff₀ hL).mp (Nat.lt_floor_add_one ((g q).1/L))
    have hi : ⌊(g q).1/L⌋₊=i := hq.2
    have hlow' : (i:ℝ)*L≤(g q).1 := by simpa [hi] using hlow
    have hhigh' : (g q).1<((i:ℝ)+1)*L := by simpa [hi] using hhigh
    have hθ : -L<(g q).1-(i:ℝ)*L := by linarith
    have hθ' : (g q).1-(i:ℝ)*L<L := by nlinarith
    have he := su2HamiltonLongitudeReadBody ((i:ℝ)*L) (g q)
      (su2HamiltonFundamentalStrip hgD) hθ hθ'
    rw [hgB] at he
    exact he
  have hG : ∀ i, EqOn (G i) g (S i) := fun i q hq => (hRead i q hq).2
  have hA : ∀ i, ∀ q∈S i, hamiltonPlaneAreaMapAt (G i) q := by
    intro i q hq
    exact su2SphereRotationLocalArea R hR hCross _ q
      (su2HamiltonFundamentalStrip (hsub hq.1).1) (hRead i q hq).1
  have hi : InjOn g s := (su2SphereRotationReturnInjective R hR).mono hsub
  have hiU : InjOn g (⋃ i,S i) := by rwa [hSunion]
  have hmeasure := hamiltonPlaneAreaGlueCountable g S G hSm hdis hG hA hiU
  rw [hSunion] at hmeasure
  refine ⟨?_,hmeasure⟩
  have hm : ∀ i, MeasurableSet (g '' S i) := by
    intro i
    have hC : ContinuousOn (G i) (S i) := by
      intro q hq
      obtain ⟨_,hJ,_⟩ := hA i q hq
      exact hJ.continuousAt.continuousWithinAt
    have hinj : InjOn (G i) (S i) := (hi.mono inter_subset_left).congr (hG i).symm
    rw [←(hG i).image_eq]
    exact (hSm i).image_of_continuousOn_injOn hC hinj
  change MeasurableSet (g '' s)
  rw [←hSunion,image_iUnion]
  exact MeasurableSet.iUnion hm

/-- Abstract final step: preserving image measure on a measurable
conull injecting part of a finite domain implies measure preservation
of the global map. The assumptions here concern actual proved image
measures, not an invariant measure axiom. -/
theorem su2FiniteConullImagePreservesMeasure
    (g : HamiltonPlane → HamiltonPlane) (D Q : Set HamiltonPlane)
    (hD : MeasurableSet D) (hQ : MeasurableSet Q) (hsub : Q⊆D)
    (hfin : volume D≠⊤) (hnull : volume (D\Q)=0)
    (hg : Measurable g) (hgD : MapsTo g Q D)
    (hm : ∀ s⊆Q, MeasurableSet s → MeasurableSet (g '' s) ∧ volume (g '' s)=volume s) :
    Measure.map g (volume.restrict D)=volume.restrict D := by
  have _ : NullMeasurableSet D volume := hD.nullMeasurableSet
  have hQD := measure_eq_measure_of_null_diff hsub hnull
  obtain ⟨hIm,hVol⟩ := hm Q Subset.rfl hQ
  have hID : g '' Q⊆D := hgD.image_subset
  have hI0 : volume (D\(g '' Q))=0 := by
    rw [measure_diff hID hIm.nullMeasurableSet (by rw [hVol,hQD]; exact hfin),hVol,hQD,tsub_self]
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hg hs,Measure.restrict_apply (hg hs),Measure.restrict_apply hs]
  let A := g ⁻¹' s ∩ Q
  have hAm := (hg hs).inter hQ
  have hA0 : volume ((g ⁻¹' s∩D)\A)=0 :=
    measure_mono_null (t := D\Q) (fun x hx => ⟨hx.1.2,fun hq => hx.2 ⟨hx.1.1,hq⟩⟩) hnull
  have hAs : volume A=volume (g ⁻¹' s∩D) :=
    measure_eq_measure_of_null_diff (fun _ hx => ⟨hx.1,hsub hx.2⟩) hA0
  have he : g '' A=s∩(g '' Q) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hx.1,⟨x,hx.2,rfl⟩⟩
    · rintro ⟨hy,x,hx,rfl⟩
      exact ⟨x,⟨hy,hx⟩,rfl⟩
  have hs0 : volume ((s∩D)\(s∩(g '' Q)))=0 :=
    measure_mono_null (t := D\(g '' Q)) (fun x hx => ⟨hx.1.2,fun hq => hx.2 ⟨hx.1.1,hq⟩⟩) hI0
  have hsEq : volume (s∩(g '' Q))=volume (s∩D) := measure_eq_measure_of_null_diff (fun x hx => ⟨hx.1,hID hx.2⟩) hs0
  exact hAs.symm.trans ((hm A inter_subset_right hAm).2.symm.trans ((congrArg volume he).trans hsEq))

/-- The actual unnormalized sphere area is invariant under every
orientation-preserving round linear rotation. -/
theorem su2ActualSphereAreaRotationPreserved
    (R : Vec (Fin 3) →L[ℝ] Vec (Fin 3))
    (hR : ∀ u v, dot (R u) (R v)=dot u v)
    (hCross : ∀ u v, su2BodyCross (R u) (R v)=R (su2BodyCross u v)) :
    Measure.map (su2SphereRotatedBody R hR) su2ActualSphereArea=su2ActualSphereArea := by
  let D := su2HamiltonFundamentalCylinder
  let Q := su2SphereRotationGood R hR
  let g := su2SphereRotationReturn R hR
  let n := su2HamiltonCylinderBodyTotal
  let f := su2SphereRotatedBody R hR
  have hDfin : volume D≠⊤ := by
    have hsub : D⊆Icc 0 (2*Real.pi) ×ˢ Icc (-1:ℝ) 1 := fun q hq =>
      ⟨⟨hq.1.1,hq.1.2.le⟩,⟨hq.2.1.le,hq.2.2.le⟩⟩
    exact ne_of_lt ((measure_mono hsub).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top)
  have hg : Measurable g := su2SphereRotationReturnMeasurable R hR
  have hnull := su2SphereRotationGoodConull R hR
  have hmeasure := su2FiniteConullImagePreservesMeasure g D Q su2HamiltonFundamentalMeasurable
    (su2SphereRotationGoodMeasurable R hR) inter_subset_left hDfin hnull hg
    (fun q hq => (su2SphereRotationReturnSpec R hR q hq).1)
    (fun s hs hsm => su2SphereRotationReturnImageMeasure R hR hCross s hsm hs)
  have heq : (f ∘ n) =ᵐ[volume.restrict D] (n ∘ g) := by
    apply (ae_restrict_iff' (show MeasurableSet D from su2HamiltonFundamentalMeasurable)).mpr
    filter_upwards [ae_le_set.mpr hnull] with q hq
    intro hqD
    obtain ⟨hgD,hbody⟩ := su2SphereRotationReturnSpec R hR q (hq hqD)
    have hgS := su2HamiltonFundamentalStrip hgD
    have hqS := su2HamiltonFundamentalStrip hqD
    apply Subtype.ext
    simpa [Function.comp_def,n,f,g,su2SphereRotatedBody,su2HamiltonCylinderBodyTotal,
      hqS,hgS,su2HamiltonCylinderPoint] using hbody.symm
  have hf : Measurable f := su2SphereRotatedBodyMeasurable R hR
  have hn : Measurable n := su2HamiltonCylinderBodyTotalMeasurable
  change Measure.map f (Measure.map n (volume.restrict D))=Measure.map n (volume.restrict D)
  rw [Measure.map_map hf hn,Measure.map_congr heq,←Measure.map_map hn hg,hmeasure]

theorem su2ActualSphereAreaFrameRotationPreserved (e f n : Vec (Fin 3))
    (he : dot e e=1) (hf : dot f f=1) (hn : dot n n=1)
    (hef : dot e f=0) (hne : dot n e=0) (hnf : dot n f=0)
    (hor : su2BodyCross e f=n) :
    Measure.map
      (su2SphereRotatedBody (su2FrameRotation e f n).toContinuousLinearMap
        (su2FrameRotationPair e f n he hf hn hef hne hnf)) su2ActualSphereArea=su2ActualSphereArea :=
  su2ActualSphereAreaRotationPreserved _ (su2FrameRotationPair e f n he hf hn hef hne hnf)
    (su2FrameRotationCross e f n he hf hef hor)

end
end HomogeneousRanders
