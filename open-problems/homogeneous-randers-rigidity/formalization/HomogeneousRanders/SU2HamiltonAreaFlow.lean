import HomogeneousRanders.ODEFlowC1Dependence
import HomogeneousRanders.ActualSU2CylinderVector
import HomogeneousRanders.ActualSU2BodyFlow
import HomogeneousRanders.LocalODE
import HomogeneousRanders.ActualSU2CriticalExtrema
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The actual Hamiltonian flow preserves the oriented spherical area
in longitude-height coordinates. The Jacobian is the genuine derivative
of the solution with respect to its initial point. Its determinant
is constant by the variational equation and the actual divergence
identity. No invertibility or area preservation is assumed. -/
namespace HomogeneousRanders
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped NNReal
open scoped ContDiff BigOperators
noncomputable section

abbrev HamiltonPlane := ℝ × ℝ

def hamiltonPlaneArea (u v : HamiltonPlane) : ℝ :=
  u.1*v.2-u.2*v.1

def hamiltonPlaneDet (A : HamiltonPlane →L[ℝ] HamiltonPlane) : ℝ :=
  hamiltonPlaneArea (A (1,0)) (A (0,1))

def hamiltonPlaneTrace (A : HamiltonPlane →L[ℝ] HamiltonPlane) : ℝ :=
  (A (1,0)).1+(A (0,1)).2

theorem hamiltonPlaneLinearBasis {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : HamiltonPlane →L[ℝ] E) (v : HamiltonPlane) :
    A v=v.1 • A (1,0)+v.2 • A (0,1) := by
  rw [←map_smul,←map_smul,←map_add]
  congr 1
  ext <;> simp

theorem hamiltonPlaneAreaLinear (A : HamiltonPlane →L[ℝ] HamiltonPlane)
    (u v : HamiltonPlane) :
    hamiltonPlaneArea (A u) (A v)=hamiltonPlaneDet A*hamiltonPlaneArea u v := by
  rw [hamiltonPlaneLinearBasis A u,hamiltonPlaneLinearBasis A v]
  simp [hamiltonPlaneArea,hamiltonPlaneDet,smul_eq_mul]
  ring

theorem hamiltonPlaneDetComp (A B : HamiltonPlane →L[ℝ] HamiltonPlane) :
    hamiltonPlaneDet (A.comp B)=hamiltonPlaneDet A*hamiltonPlaneDet B := by
  change hamiltonPlaneArea (A (B (1,0))) (A (B (0,1)))=_
  exact hamiltonPlaneAreaLinear A _ _

theorem hamiltonPlaneDetId : hamiltonPlaneDet (ContinuousLinearMap.id ℝ HamiltonPlane)=1 := by
  norm_num [hamiltonPlaneDet,hamiltonPlaneArea]

/-- Liouville's determinant identity without an inverse-matrix
formula, so it remains valid before nondegeneracy is proved. -/
theorem hamiltonPlaneDetDerivative
    (A J : ℝ → HamiltonPlane →L[ℝ] HamiltonPlane) (t : ℝ)
    (hJ : HasDerivAt J ((A t).comp (J t)) t) :
    HasDerivAt (fun r => hamiltonPlaneDet (J r))
      (hamiltonPlaneTrace (A t)*hamiltonPlaneDet (J t)) t := by
  let u : HamiltonPlane := (1,0)
  let v : HamiltonPlane := (0,1)
  have hu : HasDerivAt (fun r => J r u) (A t (J t u)) t := by
    simpa using hJ.clm_apply (hasDerivAt_const t u)
  have hv : HasDerivAt (fun r => J r v) (A t (J t v)) t := by
    simpa using hJ.clm_apply (hasDerivAt_const t v)
  let P := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Q := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hu1 := P.hasFDerivAt.comp_hasDerivAt t hu
  have hu2 := Q.hasFDerivAt.comp_hasDerivAt t hu
  have hv1 := P.hasFDerivAt.comp_hasDerivAt t hv
  have hv2 := Q.hasFDerivAt.comp_hasDerivAt t hv
  have hh := (hu1.mul hv2).sub (hu2.mul hv1)
  change HasDerivAt (fun r => (J r u).1*(J r v).2-(J r u).2*(J r v).1)
    ((A t (J t u)).1*(J t v).2+(J t u).1*(A t (J t v)).2-
      ((A t (J t u)).2*(J t v).1+(J t u).2*(A t (J t v)).1)) t at hh
  have heq : hamiltonPlaneTrace (A t)*hamiltonPlaneDet (J t) =
      (A t (J t u)).1*(J t v).2+(J t u).1*(A t (J t v)).2-
      ((A t (J t u)).2*(J t v).1+(J t u).2*(A t (J t v)).1) := by
    rw [hamiltonPlaneLinearBasis (A t) (J t u),hamiltonPlaneLinearBasis (A t) (J t v)]
    simp [hamiltonPlaneTrace,hamiltonPlaneDet,hamiltonPlaneArea,u,v,smul_eq_mul]
    ring
  rw [heq]
  exact hh

theorem hamiltonPlaneDetPreserved
    (A J : ℝ → HamiltonPlane →L[ℝ] HamiltonPlane) (T : ℝ) (hT : 0≤T)
    (hA : ∀ t∈Icc 0 T, hamiltonPlaneTrace (A t)=0)
    (hJ0 : J 0=ContinuousLinearMap.id ℝ HamiltonPlane)
    (hJ : ∀ t∈Icc 0 T, HasDerivAt J ((A t).comp (J t)) t) :
    ∀ t∈Icc 0 T, hamiltonPlaneDet (J t)=1 := by
  have _ := hJ 0 ⟨le_rfl,hT⟩
  intro t ht
  have hd : ∀ r∈Icc 0 t, HasDerivAt (fun r => hamiltonPlaneDet (J r)) 0 r := by
    intro r hr
    have hr' : r∈Icc 0 T := ⟨hr.1,hr.2.trans ht.2⟩
    have h := hamiltonPlaneDetDerivative A J r (hJ r hr')
    simpa [hA r hr'] using h
  have he := zeroDerivativeOnInterval (fun r => hamiltonPlaneDet (J r)) 0 t ht.1 hd
  dsimp only at he
  rw [hJ0,hamiltonPlaneDetId] at he
  exact he.symm

def su2HamiltonCylinderField (F : SphereMetric (QIndex 1)) (p : HamiltonPlane) : HamiltonPlane :=
  (-2*su2CylinderDHeight F p.1 p.2,2*su2CylinderDTheta F p.1 p.2)

def su2HamiltonCylinderStrip : Set HamiltonPlane := {p | -1<p.2 ∧ p.2<1}

theorem su2HamiltonCylinderStripOpen : IsOpen su2HamiltonCylinderStrip := by
  change IsOpen (Prod.snd ⁻¹' Ioo (-1:ℝ) 1)
  exact isOpen_Ioo.preimage continuous_snd

theorem su2HamiltonCylinderFieldSmooth (F : SphereMetric (QIndex 1)) (p : HamiltonPlane)
    (hp : p∈su2HamiltonCylinderStrip) :
    ContDiffAt ℝ ∞ (su2HamiltonCylinderField F) p := by
  have hD := (su2CylinderSupportSmooth F p.1 p.2 hp.1 hp.2).fderiv_right (m := ∞) (by simp)
  have hθ := hD.clm_apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : HamiltonPlane => ((1,0):HamiltonPlane)) p)
  have hz := hD.clm_apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : HamiltonPlane => ((0,1):HamiltonPlane)) p)
  exact (hz.const_smul (-2:ℝ)).prodMk (hθ.const_smul (2:ℝ))

theorem su2HamiltonCylinderFieldTrace (F : SphereMetric (QIndex 1)) (p : HamiltonPlane)
    (hp : p∈su2HamiltonCylinderStrip) :
    hamiltonPlaneTrace (fderiv ℝ (su2HamiltonCylinderField F) p)=0 := by
  let f := su2HamiltonCylinderField F
  let A := fderiv ℝ f p
  have hd := (su2HamiltonCylinderFieldSmooth F p hp).differentiableAt (by simp)
  have hθline : HasDerivAt (fun r : ℝ => (r,p.2)) (1,0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hzline : HasDerivAt (fun r : ℝ => (p.1,r)) (0,1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have hθ := hd.hasFDerivAt.comp_hasDerivAt p.1 hθline
  have hz := hd.hasFDerivAt.comp_hasDerivAt p.2 hzline
  have hθ1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.1 hθ
  have hz2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.2 hz
  change HasDerivAt (fun r => -2*su2CylinderDHeight F r p.2) (A (1,0)).1 p.1 at hθ1
  change HasDerivAt (fun r => 2*su2CylinderDTheta F p.1 r) (A (0,1)).2 p.2 at hz2
  change (A (1,0)).1+(A (0,1)).2=0
  rw [←hθ1.deriv,←hz2.deriv]
  exact su2CylinderHamiltonianDivergenceZero F p.1 p.2 hp.1 hp.2

theorem su2HamiltonBodyDirectionDerivative (p : HamiltonPlane)
    (hp : p∈su2HamiltonCylinderStrip) (u : HamiltonPlane) :
    fderiv ℝ (fun q : HamiltonPlane => bodyDirection q.1 q.2) p u =
      u.1 • su2BodyTheta p.1 p.2+u.2 • su2BodyHeight p.1 p.2 := by
  let f := fun q : HamiltonPlane => bodyDirection q.1 q.2
  have hf : DifferentiableAt ℝ f (p.1,p.2) := (su2CylinderDirectionSmooth p.1 p.2 hp.1 hp.2).differentiableAt (by simp)
  have hθline : HasDerivAt (fun r : ℝ => (r,p.2)) (1,0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hzline : HasDerivAt (fun r : ℝ => (p.1,r)) (0,1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have ha := hf.hasFDerivAt.comp_hasDerivAt p.1 hθline
  have hb := hf.hasFDerivAt.comp_hasDerivAt p.2 hzline
  have hθ : fderiv ℝ f p (1,0)=su2BodyTheta p.1 p.2 := ha.unique (su2BodyThetaDerivative p.1 p.2)
  have hz : fderiv ℝ f p (0,1)=su2BodyHeight p.1 p.2 := hb.unique (su2BodyHeightDerivative p.1 p.2 hp.1 hp.2)
  change fderiv ℝ f p u=_
  rw [hamiltonPlaneLinearBasis (fderiv ℝ f p) u,hθ,hz]

theorem su2HamiltonCylinderLiftDerivative (F : SphereMetric (QIndex 1))
    (q : ℝ → HamiltonPlane) (t : ℝ) (hq : q t∈su2HamiltonCylinderStrip)
    (hd : HasDerivAt q (su2HamiltonCylinderField F (q t)) t) :
    HasDerivAt (fun r => bodyDirection (q r).1 (q r).2)
      (su2BodyField F (bodyDirection (q t).1 (q t).2)) t := by
  have hs := (su2CylinderDirectionSmooth (q t).1 (q t).2 hq.1 hq.2).differentiableAt (by simp)
  have h := hs.hasFDerivAt.comp_hasDerivAt t hd
  rw [su2HamiltonBodyDirectionDerivative _ hq] at h
  change HasDerivAt (fun r => bodyDirection (q r).1 (q r).2)
    ((-2*su2CylinderDHeight F (q t).1 (q t).2) • su2BodyTheta (q t).1 (q t).2+
      (2*su2CylinderDTheta F (q t).1 (q t).2) • su2BodyHeight (q t).1 (q t).2) t at h
  rw [←su2CylinderActualHamiltonVector F (q t).1 (q t).2 hq.1 hq.2] at h
  exact h

theorem su2HamiltonCylinderCrossOrientation (p : HamiltonPlane)
    (hp : p∈su2HamiltonCylinderStrip) :
    su2BodyCross (su2BodyTheta p.1 p.2) (su2BodyHeight p.1 p.2)=bodyDirection p.1 p.2 := by
  let θ := p.1
  let z := p.2
  let r := Real.sqrt (1-z^2)
  have hr : 0<r := Real.sqrt_pos.mpr (by nlinarith [hp.1,hp.2])
  have htr := Real.sin_sq_add_cos_sq θ
  funext i
  fin_cases i
  · simp [su2BodyCross,imagCoordinates,imag3,Q4.cross,bodyDirection,su2BodyTheta,su2BodyHeight]
  · simp [su2BodyCross,imagCoordinates,imag3,Q4.cross,bodyDirection,su2BodyTheta,su2BodyHeight]
  · simp [su2BodyCross,imagCoordinates,imag3,Q4.cross,bodyDirection,su2BodyTheta,su2BodyHeight]
    change -(r*Real.sin θ*(-z/r*Real.sin θ))-
      (r*Real.cos θ)*(-z/r*Real.cos θ)=z
    field_simp [hr.ne']
    nlinarith [congrArg (fun b => z*b) htr]

theorem su2HamiltonCylinderTangentCross (p : HamiltonPlane)
    (hp : p∈su2HamiltonCylinderStrip) (u v : HamiltonPlane) :
    su2BodyCross
      (fderiv ℝ (fun q : HamiltonPlane => bodyDirection q.1 q.2) p u)
      (fderiv ℝ (fun q : HamiltonPlane => bodyDirection q.1 q.2) p v) =
        hamiltonPlaneArea u v • bodyDirection p.1 p.2 := by
  rw [su2HamiltonBodyDirectionDerivative p hp, su2HamiltonBodyDirectionDerivative p hp,
      ←su2HamiltonCylinderCrossOrientation p hp]
  funext i
  fin_cases i <;> simp [su2BodyCross,imagCoordinates,imag3,Q4.cross,
    hamiltonPlaneArea,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

theorem su2HamiltonCylinderAreaPullback (p : HamiltonPlane)
    (hp : p∈su2HamiltonCylinderStrip) (u v : HamiltonPlane) :
    dot (bodyDirection p.1 p.2)
      (su2BodyCross
        (fderiv ℝ (fun q : HamiltonPlane => bodyDirection q.1 q.2) p u)
        (fderiv ℝ (fun q : HamiltonPlane => bodyDirection q.1 q.2) p v)) =
      hamiltonPlaneArea u v := by
  rw [su2HamiltonCylinderTangentCross p hp u v,dotSmulRight,
    su2BodyDirectionUnit p.1 p.2 hp.1 hp.2,mul_one]


theorem hamiltonPlaneDetEq (A : HamiltonPlane →L[ℝ] HamiltonPlane) :
    A.det=hamiltonPlaneDet A := by
  change LinearMap.det A.toLinearMap=_
  rw [←LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,hamiltonPlaneDet,hamiltonPlaneArea,mul_comm]

/-- The compact unit body sphere supplies a genuine uniform
Lipschitz constant for its already constructed field. -/
theorem su2HamiltonBodyFieldLipschitzOnSphere (F : SphereMetric (QIndex 1)) :
    ∃ L : NNReal, LipschitzOnWith L (su2BodyField F) (roundTangentSphere (0:Vec (Fin 3))) := by
  let S := roundTangentSphere (0:Vec (Fin 3))
  have hc : IsCompact S := roundTangentSphereCompact _
  have hloc : LocallyLipschitzOn S (su2BodyField F) := by
    intro z hz
    have h := (su2BodyFieldSmoothAtUnit F z ((su2BodySphereMember z).mp hz)).of_le
      (by simp : (1:WithTop ℕ∞)≤∞)
    obtain ⟨L,U,hU,hL⟩ := h.exists_lipschitzOnWith
    exact ⟨L,U,mem_nhdsWithin_of_mem_nhds hU,hL⟩
  have hnorm : ContinuousOn (fun z => ‖su2BodyField F z‖) S :=
    fun z hz => (su2BodyFieldSmoothAtUnit F z ((su2BodySphereMember z).mp hz)).continuousAt.norm.continuousWithinAt
  obtain ⟨z,hz,hmax⟩ := hc.exists_isMaxOn su2BodySphereNonempty hnorm
  exact compactLocallyLipschitzBounded S (su2BodyField F) hc hloc
    ‖su2BodyField F z‖ (norm_nonneg _) (fun v hv => hmax hv)

/-- A cylinder solution is the actual body orbit, not a separately
chosen Hamilton motion. This is uniqueness on the genuine unit locus. -/
theorem su2HamiltonCylinderMatchesBodyOrbit (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (q : ℝ → HamiltonPlane) (T : ℝ) (hT : 0≤T)
    (hS : ∀ t∈Icc 0 T, q t∈su2HamiltonCylinderStrip)
    (hODE : ∀ t∈Icc 0 T, HasDerivAt q (su2HamiltonCylinderField F (q t)) t) :
    ∀ t∈Icc 0 T, bodyDirection (q t).1 (q t).2 =
      actualSU2BodyOrbit F hF hAtlas
        ⟨bodyDirection (q 0).1 (q 0).2,
          su2BodyDirectionUnit (q 0).1 (q 0).2 (hS 0 ⟨le_rfl,hT⟩).1 (hS 0 ⟨le_rfl,hT⟩).2⟩ t := by
  let n : SU2BodySphere := ⟨bodyDirection (q 0).1 (q 0).2,
    su2BodyDirectionUnit (q 0).1 (q 0).2 (hS 0 ⟨le_rfl,hT⟩).1 (hS 0 ⟨le_rfl,hT⟩).2⟩
  let u := fun t => bodyDirection (q t).1 (q t).2
  let v := actualSU2BodyOrbit F hF hAtlas n
  let S := roundTangentSphere (0:Vec (Fin 3))
  have hdu : ∀ t∈Icc 0 T, HasDerivAt u (su2BodyField F (u t)) t :=
    fun t ht => su2HamiltonCylinderLiftDerivative F q t (hS t ht) (hODE t ht)
  have hv := actualSU2BodyOrbitSpec F hF hAtlas n
  obtain ⟨L,hL⟩ := su2HamiltonBodyFieldLipschitzOnSphere F
  exact ODE_solution_unique_of_mem_Icc_right
    (v:=fun (_:ℝ) => su2BodyField F) (s:=fun _ => S)
    (fun _ _ => hL)
    (fun t ht => (hdu t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hdu t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt)
    (fun t ht => (su2BodySphereMember (u t)).mpr
      (su2BodyDirectionUnit (q t).1 (q t).2 (hS t ⟨ht.1,ht.2.le⟩).1 (hS t ⟨ht.1,ht.2.le⟩).2))
    (fun t _ => (hv.2.2.1 t).continuousAt.continuousWithinAt)
    (fun t _ => (hv.2.2.1 t).hasDerivWithinAt)
    (fun t _ => (su2BodySphereMember (v t)).mpr (hv.2.1 t))
    hv.1.symm

/-- An actual solution family in the compact strip has an injective
time map: use the same equation in reverse time. -/
theorem su2HamiltonCylinderInjectiveTime
    (F : SphereMetric (QIndex 1)) (S U : Set HamiltonPlane)
    (hc : IsCompact S) (hs : Convex ℝ S) (hStrip : S⊆su2HamiltonCylinderStrip)
    (flow : HamiltonPlane → ℝ → HamiltonPlane) (T : ℝ) (hT : 0≤T)
    (h0 : ∀ x∈U, flow x 0=x)
    (hODE : ∀ x∈U, ∀ t∈Icc 0 T, HasDerivAt (flow x) (su2HamiltonCylinderField F (flow x t)) t)
    (hS : ∀ x∈U, ∀ t∈Icc 0 T, flow x t∈S) :
    InjOn (fun x => flow x T) U := by
  let f := su2HamiltonCylinderField F
  have hd : ∀ x∈S, DifferentiableAt ℝ f x :=
    fun x hx => (su2HamiltonCylinderFieldSmooth F x (hStrip hx)).differentiableAt (by simp)
  have hDf : ContinuousOn (fderiv ℝ f) S := fun x hx =>
    ((su2HamiltonCylinderFieldSmooth F x (hStrip hx)).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨K,hK,hKb⟩ := compactConvexODEDerivativeNormBound f S hc hDf
  let L : NNReal := ⟨K,hK.le⟩
  have hLip : LipschitzOnWith L f S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa [L,dist_eq_norm] using hs.norm_image_sub_le_of_norm_fderiv_le hd hKb hy hx
  intro x hx y hy he
  have h := ODE_solution_unique_of_mem_Icc_left
    (v:=fun (_:ℝ) => f) (s:=fun _ => S) (fun _ _ => hLip)
    (fun t ht => (hODE x hx t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hODE x hx t ⟨ht.1.le,ht.2⟩).hasDerivWithinAt)
    (fun t ht => hS x hx t ⟨ht.1.le,ht.2⟩)
    (fun t ht => (hODE y hy t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hODE y hy t ⟨ht.1.le,ht.2⟩).hasDerivWithinAt)
    (fun t ht => hS y hy t ⟨ht.1.le,ht.2⟩) he
  have he0 := h (show 0∈Icc 0 T from ⟨le_rfl,hT⟩)
  simpa [h0 x hx,h0 y hy] using he0

/-- Change of variables on any measurable piece of a true cylinder
time map whose derivative has determinant one. -/
theorem hamiltonPlaneIntegralPreservation
    (g : HamiltonPlane → HamiltonPlane) (J : HamiltonPlane → HamiltonPlane →L[ℝ] HamiltonPlane)
    (s : Set HamiltonPlane) (hs : MeasurableSet s)
    (hJ : ∀ x∈s, HasFDerivAt g (J x) x)
    (hdet : ∀ x∈s, hamiltonPlaneDet (J x)=1)
    (hinj : InjOn g s) (a : HamiltonPlane → ℝ) :
    (∫ x in g '' s, a x) = ∫ x in s, a (g x) := by
  letI : (volume : Measure HamiltonPlane).IsAddHaarMeasure := inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure)
  have h := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (volume : Measure HamiltonPlane) hs (fun x hx => (hJ x hx).hasFDerivWithinAt) hinj a
  rw [h]
  apply setIntegral_congr_fun hs
  intro x hx
  dsimp only
  rw [hamiltonPlaneDetEq,hdet x hx,abs_one,one_smul]

theorem hamiltonPlaneMeasurePreservation
    (g : HamiltonPlane → HamiltonPlane) (J : HamiltonPlane → HamiltonPlane →L[ℝ] HamiltonPlane)
    (s : Set HamiltonPlane) (hs : MeasurableSet s)
    (hJ : ∀ x∈s, HasFDerivAt g (J x) x)
    (hdet : ∀ x∈s, hamiltonPlaneDet (J x)=1)
    (hinj : InjOn g s) :
    volume (g '' s)=volume s := by
  letI : (volume : Measure HamiltonPlane).IsAddHaarMeasure := inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure)
  rw [←MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image
    (volume : Measure HamiltonPlane) hs (fun x hx => (hJ x hx).hasFDerivWithinAt) hinj]
  calc
    (∫⁻ x in s, ENNReal.ofReal |(J x).det|) = ∫⁻ _x in s, (1:ENNReal) := by
      apply setLIntegral_congr_fun hs
      intro x hx
      simp [hamiltonPlaneDetEq,hdet x hx]
    _ = _ := by simp

/-- The finite-time cylinder derivative and oriented area law hold on a
genuine family remaining in any compact convex subset of the strip. -/
theorem su2HamiltonCylinderAreaTime
    (F : SphereMetric (QIndex 1)) (S U : Set HamiltonPlane)
    (hc : IsCompact S) (hs : Convex ℝ S) (hStrip : S⊆su2HamiltonCylinderStrip)
    (hU : IsOpen U) (flow : HamiltonPlane → ℝ → HamiltonPlane)
    (T : ℝ) (hT : 0≤T)
    (h0 : ∀ x∈U, flow x 0=x)
    (hODE : ∀ x∈U, ∀ t∈Icc 0 T, HasDerivAt (flow x) (su2HamiltonCylinderField F (flow x t)) t)
    (hS : ∀ x∈U, ∀ t∈Icc 0 T, flow x t∈S) :
    ∃ J : HamiltonPlane → ℝ → HamiltonPlane →L[ℝ] HamiltonPlane,
      (∀ x∈U, ∀ t∈Icc 0 T, hamiltonPlaneDet (J x t)=1) ∧
      (∀ x∈U, HasFDerivAt (fun y => flow y T) (J x T) x) ∧
      ContDiffOn ℝ 1 (fun x => flow x T) U ∧
      (∀ s⊆U, MeasurableSet s → volume ((fun x => flow x T) '' s)=volume s) ∧
      (∀ s⊆U, MeasurableSet s → ∀ a : HamiltonPlane → ℝ,
        (∫ x in (fun x => flow x T) '' s, a x)=∫ x in s, a (flow x T)) := by
  let f := su2HamiltonCylinderField F
  have hd : ∀ x∈S, DifferentiableAt ℝ f x :=
    fun x hx => (su2HamiltonCylinderFieldSmooth F x (hStrip hx)).differentiableAt (by simp)
  have hDf : ContinuousOn (fderiv ℝ f) S := fun x hx =>
    ((su2HamiltonCylinderFieldSmooth F x (hStrip hx)).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨J,hJ0,hJ,hJD,hC⟩ := actualODEFlowC1 f S hc hs hd hDf flow U hU T hT h0 hODE hS
  have hdet : ∀ x∈U, ∀ t∈Icc 0 T, hamiltonPlaneDet (J x t)=1 := by
    intro x hx
    exact hamiltonPlaneDetPreserved (fun t => fderiv ℝ f (flow x t)) (J x) T hT
      (fun t ht => su2HamiltonCylinderFieldTrace F _ (hStrip (hS x hx t ht))) (hJ0 x hx) (hJ x hx)
  have hinj := su2HamiltonCylinderInjectiveTime F S U hc hs hStrip flow T hT h0 hODE hS
  refine ⟨J,hdet,hJD,hC,?_,?_⟩
  · intro s hsub hm
    exact hamiltonPlaneMeasurePreservation (fun x => flow x T) (fun x => J x T)
      s hm (fun x hx => hJD x (hsub hx)) (fun x hx => hdet x (hsub hx) T ⟨hT,le_rfl⟩)
      (hinj.mono hsub)
  · intro s hsub hm a
    exact hamiltonPlaneIntegralPreservation (fun x => flow x T) (fun x => J x T)
      s hm (fun x hx => hJD x (hsub hx)) (fun x hx => hdet x (hsub hx) T ⟨hT,le_rfl⟩)
      (hinj.mono hsub) a


def su2HamiltonCylinderPoint (q : HamiltonPlane) (hq : q∈su2HamiltonCylinderStrip) : SU2BodySphere :=
  ⟨bodyDirection q.1 q.2,su2BodyDirectionUnit q.1 q.2 hq.1 hq.2⟩

/-- Genuine local cylinder flow with the actual Hamiltonian vector
field, the actual body orbit, orientation, and measure preservation.
The compact subset of the strip is constructed, not hypothesized. -/
theorem su2HamiltonCylinderActualLocalArea
    (F : SphereMetric (QIndex 1)) (hF : SpInvariant F)
    (hAtlas : HasAtlas (ι:=QIndex 1) 3) (p : HamiltonPlane)
    (hp : p∈su2HamiltonCylinderStrip) :
    ∃ r ε : ℝ, ∃ flow : HamiltonPlane → ℝ → HamiltonPlane,
      ∃ hU : Metric.ball p r⊆su2HamiltonCylinderStrip,
      0<r ∧ 0<ε ∧
      (∀ x∈Metric.ball p r, flow x 0=x) ∧
      (∀ x, ∀ hx : x∈Metric.ball p r, ∀ t∈Icc 0 ε,
        HasDerivAt (flow x) (su2HamiltonCylinderField F (flow x t)) t ∧
        bodyDirection (flow x t).1 (flow x t).2 =
          (actualSU2BodyFlow F hF hAtlas t (su2HamiltonCylinderPoint x (hU hx))).val) ∧
      (∀ T∈Icc 0 ε, ∃ J : HamiltonPlane → HamiltonPlane →L[ℝ] HamiltonPlane,
        (∀ x∈Metric.ball p r, HasFDerivAt (fun y => flow y T) (J x) x ∧ hamiltonPlaneDet (J x)=1) ∧
        ContDiffOn ℝ 1 (fun y => flow y T) (Metric.ball p r) ∧
        (∀ s⊆Metric.ball p r, MeasurableSet s → volume ((fun x => flow x T) '' s)=volume s) ∧
        (∀ s⊆Metric.ball p r, MeasurableSet s → ∀ a : HamiltonPlane → ℝ,
          (∫ x in (fun x => flow x T) '' s, a x)=∫ x in s, a (flow x T))) := by
  let f := su2HamiltonCylinderField F
  have hf : ContDiffAt ℝ 1 f p := (su2HamiltonCylinderFieldSmooth F p hp).of_le (by simp)
  obtain ⟨R,hR,hRS⟩ := Metric.mem_nhds_iff.mp (su2HamiltonCylinderStripOpen.mem_nhds hp)
  let S := Metric.closedBall p (R/2)
  have hSstrip : S⊆su2HamiltonCylinderStrip := by
    intro z hz
    apply hRS
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (by linarith))
  obtain ⟨a,ha,b,r,L,K,hr,hpl⟩ := IsPicardLindelof.of_contDiffAt_one hf 0
  obtain ⟨Φ,hΦ,hΦc⟩ := hpl.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hr' : 0<(r:ℝ) := by exact_mod_cast hr
  have hΦ0 : Φ (p,0)=p := (hΦ p (Metric.mem_closedBall_self r.2)).1
  have hD : Metric.closedBall p (r:ℝ) ×ˢ Icc (0-a) (0+a) ∈ nhds (p,(0:ℝ)) :=
    prod_mem_nhds (Metric.closedBall_mem_nhds _ hr') (Icc_mem_nhds (by linarith) (by linarith))
  have hΦat : ContinuousAt Φ (p,0) :=
    (hΦc (p,0) ⟨Metric.mem_closedBall_self r.2,by constructor <;> linarith⟩).continuousAt hD
  obtain ⟨d,hd,hd'⟩ := Metric.continuousAt_iff.mp hΦat (R/2) (by positivity)
  let ρ := min ((r:ℝ)/2) (d/2)
  let ε := min (a/2) (d/2)
  have hρ : 0<ρ := lt_min (by positivity) (by positivity)
  have hε : 0<ε := lt_min (by positivity) (by positivity)
  have hρr : ρ<(r:ℝ) := (min_le_left _ _).trans_lt (by linarith)
  have hεa : ε<a := (min_le_left _ _).trans_lt (by linarith)
  have hρd : ρ<d := (min_le_right _ _).trans_lt (by linarith)
  have hεd : ε<d := (min_le_right _ _).trans_lt (by linarith)
  let flow := fun (x : HamiltonPlane) (t : ℝ) => Φ (x,t)
  have hxR : ∀ x∈Metric.ball p ρ, x∈Metric.closedBall p (r:ℝ) :=
    fun x hx => Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hx).trans hρr).le
  have h0 : ∀ x∈Metric.ball p ρ, flow x 0=x := fun x hx => (hΦ x (hxR x hx)).1
  have hODE : ∀ x∈Metric.ball p ρ, ∀ t∈Icc 0 ε, HasDerivAt (flow x) (f (flow x t)) t := by
    intro x hx t ht
    have h1 : 0-a<t := by linarith [ht.1]
    have h2 : t<0+a := by linarith [ht.2]
    exact ((hΦ x (hxR x hx)).2 t ⟨h1.le,h2.le⟩).hasDerivAt (Icc_mem_nhds h1 h2)
  have hStay : ∀ x∈Metric.ball p ρ, ∀ t∈Icc 0 ε, flow x t∈S := by
    intro x hx t ht
    have hdist : dist (x,t) (p,(0:ℝ))<d := by
      rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
      exact ⟨(Metric.mem_ball.mp hx).trans hρd,ht.2.trans_lt hεd⟩
    have h := hd' hdist
    rw [hΦ0] at h
    exact Metric.mem_closedBall.mpr h.le
  have hU : Metric.ball p ρ⊆su2HamiltonCylinderStrip := by
    intro x hx
    have h := hStay x hx 0 ⟨le_rfl,hε.le⟩
    rw [h0 x hx] at h
    exact hSstrip h
  refine ⟨ρ,ε,flow,hU,hρ,hε,h0,?_,?_⟩
  · intro x hx t ht
    refine ⟨hODE x hx t ht,?_⟩
    have h := su2HamiltonCylinderMatchesBodyOrbit F hF hAtlas (flow x) ε hε.le
      (fun t ht => hSstrip (hStay x hx t ht)) (hODE x hx) t ht
    simpa [h0 x hx,su2HamiltonCylinderPoint,actualSU2BodyFlow] using h
  · intro T hT
    have hsub : Icc 0 T⊆Icc 0 ε := fun t ht => ⟨ht.1,ht.2.trans hT.2⟩
    obtain ⟨J,hdet,hJD,hC,hm,hi⟩ := su2HamiltonCylinderAreaTime F S (Metric.ball p ρ)
      (isCompact_closedBall _ _) (convex_closedBall _ _) hSstrip Metric.isOpen_ball
      flow T hT.1 h0
      (fun x hx t ht => hODE x hx t (hsub ht))
      (fun x hx t ht => hStay x hx t (hsub ht))
    exact ⟨fun x => J x T,fun x hx => ⟨hJD x hx,hdet x hx T ⟨hT.1,le_rfl⟩⟩,hC,hm,hi⟩

def hamiltonPlaneAreaMapAt (g : HamiltonPlane → HamiltonPlane) (x : HamiltonPlane) : Prop :=
  ∃ A : HamiltonPlane →L[ℝ] HamiltonPlane, HasFDerivAt g A x ∧ hamiltonPlaneDet A=1

theorem hamiltonPlaneAreaMapAtComp (g f : HamiltonPlane → HamiltonPlane) (x : HamiltonPlane)
    (hf : hamiltonPlaneAreaMapAt f x) (hg : hamiltonPlaneAreaMapAt g (f x)) :
    hamiltonPlaneAreaMapAt (g ∘ f) x := by
  obtain ⟨A,hA,hAd⟩ := hf
  obtain ⟨B,hB,hBd⟩ := hg
  exact ⟨B.comp A,hB.comp x hA,by rw [hamiltonPlaneDetComp,hBd,hAd,mul_one]⟩

def hamiltonPlaneFiniteComposition (maps : ℕ → HamiltonPlane → HamiltonPlane) :
    ℕ → HamiltonPlane → HamiltonPlane
  | 0 => id
  | n+1 => maps n ∘ hamiltonPlaneFiniteComposition maps n

theorem hamiltonPlaneFiniteCompositionArea (maps : ℕ → HamiltonPlane → HamiltonPlane)
    (n : ℕ) (x : HamiltonPlane)
    (h : ∀ k<n, hamiltonPlaneAreaMapAt (maps k) (hamiltonPlaneFiniteComposition maps k x)) :
    hamiltonPlaneAreaMapAt (hamiltonPlaneFiniteComposition maps n) x := by
  induction n with
  | zero =>
      exact ⟨ContinuousLinearMap.id ℝ HamiltonPlane,hasFDerivAt_id x,hamiltonPlaneDetId⟩
  | succ n ih =>
      exact hamiltonPlaneAreaMapAtComp _ _ x (ih (fun k hk => h k (hk.trans (Nat.lt_succ_self n))))
        (h n (Nat.lt_succ_self n))

/-- The local cylinder/body-flow identities combine over a finite
sequence of true flow segments using the original complete orbit law. -/
theorem su2HamiltonFiniteCompositionActual
    (F : SphereMetric (QIndex 1)) (hF : SpInvariant F)
    (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (maps : ℕ → HamiltonPlane → HamiltonPlane) (times : ℕ → ℝ)
    (n : ℕ) (x : HamiltonPlane)
    (hS : ∀ k≤n, hamiltonPlaneFiniteComposition maps k x∈su2HamiltonCylinderStrip)
    (hStep : ∀ k, ∀ hk : k<n,
      su2HamiltonCylinderPoint (hamiltonPlaneFiniteComposition maps (k+1) x)
        (hS (k+1) (Nat.succ_le_of_lt hk)) =
        actualSU2BodyFlow F hF hAtlas (times k)
          (su2HamiltonCylinderPoint (hamiltonPlaneFiniteComposition maps k x) (hS k hk.le))) :
    su2HamiltonCylinderPoint (hamiltonPlaneFiniteComposition maps n x) (hS n le_rfl) =
      actualSU2BodyFlow F hF hAtlas (∑ k∈Finset.range n,times k)
        (su2HamiltonCylinderPoint x (hS 0 (Nat.zero_le n))) := by
  induction n with
  | zero => simp [hamiltonPlaneFiniteComposition,actualSU2BodyFlowZero]
  | succ n ih =>
      have hprev := ih (fun k hk => hS k (hk.trans (Nat.le_succ n)))
        (fun k hk => hStep k (hk.trans (Nat.lt_succ_self n)))
      rw [Finset.sum_range_succ,actualSU2BodyFlowAdd,←hprev]
      exact hStep n (Nat.lt_succ_self n)

theorem hamiltonPlaneTranslateArea (c : HamiltonPlane) (x : HamiltonPlane) :
    hamiltonPlaneAreaMapAt (fun y => c+y) x :=
  ⟨ContinuousLinearMap.id ℝ HamiltonPlane,(hasFDerivAt_id x).const_add c,hamiltonPlaneDetId⟩


/-- Rechoosing a periodic longitude branch changes neither the actual
body point nor the signed area Jacobian. -/
theorem su2HamiltonLongitudeBranch (k : ℤ) (x : HamiltonPlane) :
    bodyDirection (x.1+(k:ℝ)*(2*Real.pi)) x.2=bodyDirection x.1 x.2 ∧
    hamiltonPlaneAreaMapAt (fun y => (y.1+(k:ℝ)*(2*Real.pi),y.2)) x := by
  constructor
  · funext i
    fin_cases i <;> simp [bodyDirection]
  · have h := hamiltonPlaneTranslateArea (((k:ℝ)*(2*Real.pi)),0) x
    rw [show (fun y : HamiltonPlane => (y.1+(k:ℝ)*(2*Real.pi),y.2)) = (fun y => (((k:ℝ)*(2*Real.pi),0) : HamiltonPlane)+y) by funext y; ext <;> simp [add_comm]]
    exact h

/-- Measurable pieces do not require differentiability of a globally
cut coordinate representative at the artificial cuts themselves.
Each piece is compared with its actual smooth local representative.
Disjoint image pieces follow from a genuine global injection. -/
theorem hamiltonPlaneAreaGlueCountable
    (g : HamiltonPlane → HamiltonPlane)
    (S : ℕ → Set HamiltonPlane) (G : ℕ → HamiltonPlane → HamiltonPlane)
    (hm : ∀ k, MeasurableSet (S k))
    (hdis : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hg : ∀ k, EqOn (G k) g (S k))
    (hA : ∀ k, ∀ x∈S k, hamiltonPlaneAreaMapAt (G k) x)
    (hinj : InjOn g (⋃ k,S k)) :
    volume (g '' (⋃ k,S k))=volume (⋃ k,S k) := by
  have hsub : ∀ k, S k⊆⋃ i,S i := fun k => subset_iUnion S k
  have hpiece : ∀ k, MeasurableSet (g '' S k) ∧ volume (g '' S k)=volume (S k) := by
    intro k
    classical
    let J := fun x : HamiltonPlane => if hx : x∈S k then Classical.choose (hA k x hx) else 0
    have hJ : ∀ x∈S k, HasFDerivAt (G k) (J x) x := by
      intro x hx
      simpa [J,hx] using (Classical.choose_spec (hA k x hx)).1
    have hdet : ∀ x∈S k, hamiltonPlaneDet (J x)=1 := by
      intro x hx
      simpa [J,hx] using (Classical.choose_spec (hA k x hx)).2
    have hi : InjOn (G k) (S k) := (hinj.mono (hsub k)).congr (hg k).symm
    rw [←(hg k).image_eq]
    exact ⟨measurable_image_of_fderivWithin (hm k) (fun x hx => (hJ x hx).hasFDerivWithinAt) hi,
      hamiltonPlaneMeasurePreservation (G k) J (S k) (hm k) hJ hdet hi⟩
  have hdis' : Pairwise (fun i j => Disjoint (g '' S i) (g '' S j)) :=
    fun i j hij => (hdis hij).image hinj (hsub i) (hsub j)
  rw [image_iUnion,measure_iUnion hdis' (fun k => (hpiece k).1),measure_iUnion hdis hm]
  simp_rw [(fun k => (hpiece k).2)]

end
end HomogeneousRanders
