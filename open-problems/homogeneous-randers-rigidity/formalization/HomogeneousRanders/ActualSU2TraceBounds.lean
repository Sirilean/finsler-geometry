import HomogeneousRanders.ActualSU2ScalarHessianEndgame

/-! Uniform bounds on the actual trace and the angular Laplacian.
The normalized coordinate vectors lie on the compact body sphere.
The only coordinate singularity in the angular term is bounded by
the already proved integrable arcsine envelope. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff BigOperators
open Filter Topology Set MeasureTheory

def su2UnitBodySphere : Set (Vec (Fin 3)) := {n | dot n n=1}

theorem su2UnitBodySphereCompact : IsCompact su2UnitBodySphere := by
  have he : su2UnitBodySphere=roundTangentSphere (0:Vec (Fin 3)) := by
    ext n
    exact (su2BodySphereMember n).symm
  rw [he]
  exact roundTangentSphereCompact _

theorem su2BodyGradBound (F : SphereMetric (QIndex 1)) :
    ∃ M : ℝ, 0≤M ∧ ∀ n, dot n n=1 → ‖su2BodyGrad F n‖≤M := by
  have hc : ContinuousOn (fun n => ‖su2BodyGrad F n‖) su2UnitBodySphere := by
    intro n hn
    have hs := actualSU2BodySupportSmooth F n hn
    have hg : ContDiffAt ℝ ∞ (su2BodyGrad F) n :=
      (roundGradientLinear (ι:=Fin 3)).toContinuousLinearMap.contDiff.contDiffAt.comp n
        (hs.fderiv_right (by simp))
    exact hg.continuousAt.norm.continuousWithinAt
  obtain ⟨n,hn,hm⟩ := su2UnitBodySphereCompact.exists_isMaxOn
    (⟨su2North,su2NorthUnit⟩ : su2UnitBodySphere.Nonempty) hc
  exact ⟨‖su2BodyGrad F n‖,norm_nonneg _,fun y hy => hm hy⟩

theorem su2BodyHessianBound (F : SphereMetric (QIndex 1)) :
    ∃ M : ℝ, 0≤M ∧ ∀ n u v, dot n n=1 → dot u u=1 → dot v v=1 →
      |su2BodyHessian F n u v|≤M := by
  let S := su2UnitBodySphere
  let T := S ×ˢ (S ×ˢ S)
  let h := fun q : Vec (Fin 3) × (Vec (Fin 3) × Vec (Fin 3)) =>
    |su2BodyHessian F q.1 q.2.1 q.2.2|
  have hc : IsCompact T := su2UnitBodySphereCompact.prod
    (su2UnitBodySphereCompact.prod su2UnitBodySphereCompact)
  have hC : ContinuousOn h T := by
    intro q hq
    have hs := actualSU2BodySupportSmooth F q.1 hq.1
    have hB := (hs.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
    have hh := (hB.continuousAt.comp continuous_fst.continuousAt).clm_apply
      (continuous_fst.comp continuous_snd).continuousAt
    have hh' := hh.clm_apply (continuous_snd.comp continuous_snd).continuousAt
    exact hh'.abs.continuousWithinAt
  obtain ⟨p,hp,hmax⟩ := hc.exists_isMaxOn
    (⟨(su2North,su2North,su2North),su2NorthUnit,su2NorthUnit,su2NorthUnit⟩ : T.Nonempty) hC
  exact ⟨h p,abs_nonneg _,fun n u v hn hu hv => hmax (a := (n,u,v)) ⟨hn,hu,hv⟩⟩

theorem su2BodyHessianDoubleScale (F : SphereMetric (QIndex 1))
    (n u v : Vec (Fin 3)) (a b : ℝ) :
    su2BodyHessian F n (a • u) (b • v)=a*b*su2BodyHessian F n u v := by
  unfold su2BodyHessian
  rw [map_smul,map_smul]
  simp [smul_eq_mul,mul_assoc,mul_left_comm]

def su2CoordinateTrace (F : SphereMetric (QIndex 1)) (θ z : ℝ) : ℝ :=
  let r := Real.sqrt (1-z^2)
  (r^2)⁻¹*su2BodyHessian F (bodyDirection θ z) (su2BodyTheta θ z) (su2BodyTheta θ z)+
    r^2*su2BodyHessian F (bodyDirection θ z) (su2BodyHeight θ z) (su2BodyHeight θ z)

def su2AngularLaplaceTerm (F : SphereMetric (QIndex 1)) (θ z : ℝ) : ℝ :=
  (1-z^2)⁻¹*deriv (fun t => su2CylinderDTheta F t z) θ

def su2MeridianFlux (F : SphereMetric (QIndex 1)) (θ z : ℝ) : ℝ :=
  (1-z^2)*su2CylinderDHeight F θ z

theorem su2NormalizedCoordinateUnits (θ z : ℝ) (hz : -1<z) (hz' : z<1) :
    let r := Real.sqrt (1-z^2)
    dot (r⁻¹ • su2BodyTheta θ z) (r⁻¹ • su2BodyTheta θ z)=1 ∧
    dot (r • su2BodyHeight θ z) (r • su2BodyHeight θ z)=1 := by
  let r := Real.sqrt (1-z^2)
  have hr : 0<r := Real.sqrt_pos.mpr (by nlinarith)
  obtain ⟨_,_,_,hu,hv,_,_⟩ := su2BodyCylinderBasis θ z hz hz'
  constructor
  · rw [dotSmulLeft,dotSmulRight,hu]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (show 0<1-z^2 by nlinarith))]
  · rw [dotSmulLeft,dotSmulRight,hv]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (show 0<1-z^2 by nlinarith))]

theorem su2CoordinateTraceBound (F : SphereMetric (QIndex 1)) :
    ∃ M : ℝ, 0≤M ∧ ∀ θ z, -1<z → z<1 → |su2CoordinateTrace F θ z|≤2*M := by
  obtain ⟨M,hM,hbound⟩ := su2BodyHessianBound F
  refine ⟨M,hM,?_⟩
  intro θ z hz hz'
  let r := Real.sqrt (1-z^2)
  let n := bodyDirection θ z
  let u := r⁻¹ • su2BodyTheta θ z
  let w := r • su2BodyHeight θ z
  have hn := su2BodyDirectionUnit θ z hz hz'
  obtain ⟨hu,hw⟩ := su2NormalizedCoordinateUnits θ z hz hz'
  have hU := hbound n u u hn hu hu
  have hW := hbound n w w hn hw hw
  have he : su2CoordinateTrace F θ z=su2BodyHessian F n u u+su2BodyHessian F n w w := by
    unfold su2CoordinateTrace u w
    rw [su2BodyHessianDoubleScale,su2BodyHessianDoubleScale]
    simp [n,r,pow_two,mul_assoc]
  rw [he]
  exact (abs_add_le _ _).trans (by linarith)

theorem su2ThetaSecondCoordBound (θ z : ℝ) (hz : -1<z) (hz' : z<1) :
    coordSize (su2BodyThetaSecond θ z)≤2*Real.sqrt (1-z^2) := by
  let r := Real.sqrt (1-z^2)
  have hr : 0≤r := (Real.sqrt_pos.mpr (by nlinarith)).le
  have h1 : |Real.cos θ|≤1 := abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  have h2 : |Real.sin θ|≤1 := abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩
  simp [coordSize,su2BodyThetaSecond,Fin.sum_univ_succ,abs_mul,abs_of_nonneg hr,r] 
  nlinarith [mul_le_mul_of_nonneg_left h1 hr,mul_le_mul_of_nonneg_left h2 hr]

theorem su2AngularTermBound (F : SphereMetric (QIndex 1)) :
    ∃ K M : ℝ, 0≤K ∧ 0≤M ∧ ∀ θ z, -1<z → z<1 →
      |su2AngularLaplaceTerm F θ z|≤K+2*M*(Real.sqrt (1-z^2))⁻¹ := by
  obtain ⟨K,hK,hB⟩ := su2BodyHessianBound F
  obtain ⟨M,hM,hG⟩ := su2BodyGradBound F
  refine ⟨K,M,hK,hM,?_⟩
  intro θ z hz hz'
  let r := Real.sqrt (1-z^2)
  let n := bodyDirection θ z
  let U := su2BodyTheta θ z
  let V := r⁻¹ • U
  have hn := su2BodyDirectionUnit θ z hz hz'
  have hp : 0<1-z^2 := by nlinarith
  have hr : 0<r := Real.sqrt_pos.mpr hp
  have hr2 : r^2=1-z^2 := Real.sq_sqrt hp.le
  have hV := (su2NormalizedCoordinateUnits θ z hz hz').1
  have hb := hB n V V hn hV hV
  have he : (1-z^2)⁻¹*su2BodyHessian F n U U=su2BodyHessian F n V V := by
    unfold V
    rw [su2BodyHessianDoubleScale,←hr2]
    simp [pow_two]
  have hg := dotIncrementBound (su2BodyGrad F n) (su2BodyThetaSecond θ z)
  have hg' : |dot (su2BodyGrad F n) (su2BodyThetaSecond θ z)|≤M*(2*r) :=
    hg.trans (mul_le_mul (hG n hn) (su2ThetaSecondCoordBound θ z hz hz')
      (coordSizeNonnegative _) hM)
  have hterm : (1-z^2)⁻¹*|dot (su2BodyGrad F n) (su2BodyThetaSecond θ z)|≤2*M*r⁻¹ := by
    rw [←hr2]
    calc
      _ ≤ (r^2)⁻¹*(M*(2*r)) := mul_le_mul_of_nonneg_left hg' (by positivity)
      _ = _ := by field_simp [ne_of_gt hr]
  unfold su2AngularLaplaceTerm
  rw [su2CylinderSecondTheta F θ z hz hz']
  change |(1-z^2)⁻¹*(su2BodyHessian F n U U+
    dot (su2BodyGrad F n) (su2BodyThetaSecond θ z))|≤_
  rw [mul_add,he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hp.le)]
  linarith

end
end HomogeneousRanders
