import HomogeneousRanders.ActualRadialEndpointNearZero
import HomogeneousRanders.FibreChainRule

/-! Genuine normed-tangent comparison for the given Finsler
gauge, and the round hemisphere projection chart used only
to read off its actual exponential endpoints. The Finsler
metric itself is not replaced by a round one. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology

theorem actualTangentGaugeHomogeneous {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (x : Vec (Fin (n+1))) (hx : OnSphere x)
    (u : collapseTangentSubmodule x) (r : ℝ) (hr : 0<r) :
    F.F x (r • u).val=r*F.F x u.val :=
  F.posHomogeneous x u.val r hx u.property hr

theorem actualTangentGaugeTriangle {n : ℕ} (hn : 1<n)
    (F : SphereMetric (Fin (n+1))) (x : Vec (Fin (n+1))) (hx : OnSphere x)
    (u v : collapseTangentSubmodule x) :
    F.F x (u+v).val≤F.F x u.val+F.F x v.val := by
  by_cases hu : u=0
  · simp [hu,F.zero x hx]
  by_cases hv : v=0
  · simp [hv,F.zero x hx]
  have hu' : u.val≠0 := fun h => hu (Subtype.ext h)
  have hv' : v.val≠0 := fun h => hv (Subtype.ext h)
  let r := F.F x u.val
  let s := F.F x v.val
  have hr : 0<r := F.positive x u.val hx u.property hu'
  have hs : 0<s := F.positive x v.val hx v.property hv'
  have hrs : 0<r+s := add_pos hr hs
  let U := boundaryNormalize F x u.val hx u.property hr
  let V := boundaryNormalize F x v.val hx v.property hs
  let a := r/(r+s)
  let b := s/(r+s)
  have ha : 0<a := div_pos hr hrs
  have hb : 0<b := div_pos hs hrs
  have hab : a+b=1 := by dsimp [a,b];field_simp
  let q := a • U.val+b • V.val
  have hq : Tangent x q := by
    change dot x (a • U.val+b • V.val)=0
    rw [dotAddRight,dotSmulRight,dotSmulRight,show dot x U.val=0 from U.property.1,
      show dot x V.val=0 from V.property.1]
    ring
  have he : (r+s) • q=(u+v).val := by
    change (r+s) • (a • U.val+b • V.val)=u.val+v.val
    rw [smul_add,smul_smul,smul_smul]
    have h1 : (r+s)*a=r := by dsimp [a]; field_simp
    have h2 : (r+s)*b=s := by dsimp [b]; field_simp
    rw [h1,h2,boundaryNormalizeReconstruct F x u.val hx u.property hr,
      boundaryNormalizeReconstruct F x v.val hx v.property hs]
  have hqF : F.F x q≤1 := by
    by_cases hUV : U.val=V.val
    · have heq : q=V.val := by
        change a • U.val+b • V.val=V.val
        rw [hUV,←add_smul,hab,one_smul]
      rw [heq,V.property.2]
    · have hsc := (actualStrictConvexEnergy n hn F x hx).2
        U.property.1 V.property.1 hUV ha hb hab
      change energy F.F x q<a*energy F.F x U.val+b*energy F.F x V.val at hsc
      unfold energy at hsc
      rw [U.property.2,V.property.2] at hsc
      have hnq := boundaryNormNonnegative F x q hx hq
      nlinarith
  have hscale := F.posHomogeneous x q (r+s) hx hq hrs
  rw [he] at hscale
  rw [hscale]
  exact mul_le_of_le_one_right hrs.le hqF

/-- The positive lower and finite upper bounds are from the true
compact unit sphere of the tangent submodule and positive
homogeneity. The (possibly asymmetric) gauge satisfies the
ordinary two-sided Lipschitz bound by its actual triangle inequality. -/
theorem actualTangentGaugeNormBounds {n : ℕ} (hn : 1<n)
    (F : SphereMetric (Fin (n+1))) (hA : HasAtlas (ι:=Fin (n+1)) n)
    (x : Vec (Fin (n+1))) (hx : OnSphere x) :
    ∃ a M : ℝ, 0<a ∧ 0<M ∧
      (∀ v : collapseTangentSubmodule x,a*‖v‖≤F.F x v.val) ∧
      (∀ v : collapseTangentSubmodule x,F.F x v.val≤M*‖v‖) ∧
      (∀ v w : collapseTangentSubmodule x,|F.F x v.val-F.F x w.val|≤M*‖v-w‖) := by
  let E := collapseTangentSubmodule x
  let N := fun v : E => F.F x v.val
  have hN : Continuous N := actualBoundaryTangentNormContinuous (by omega) F hA x hx
  let S : Set E := Metric.sphere 0 1
  have hS : IsCompact S := isCompact_sphere _ _
  have hNE : S.Nonempty := by
    let u := Classical.choice (boundaryIndicatrixNonempty (by omega) F hA x hx)
    let v : E := ⟨u.val,u.property.1⟩
    have hv : v≠0 := by
      intro h
      have h' : u.val=0 := congrArg Subtype.val h
      have he := u.property.2
      rw [h',F.zero x hx] at he
      norm_num at he
    refine ⟨‖v‖⁻¹ • v,?_⟩
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  obtain ⟨u,hu,hmin⟩ := hS.exists_isMinOn hNE hN.continuousOn
  obtain ⟨v,hv,hmax⟩ := hS.exists_isMaxOn hNE hN.continuousOn
  have hune : u.val≠0 := by
    intro h
    have hz : u=0 := Subtype.ext h
    simp [S,hz] at hu
  have hvne : v.val≠0 := by
    intro h
    have hz : v=0 := Subtype.ext h
    simp [S,hz] at hv
  have ha : 0<N u := F.positive x u.val hx u.property hune
  have hM : 0<N v := F.positive x v.val hx v.property hvne
  have hbounds (w : E) : N u*‖w‖≤N w ∧ N w≤N v*‖w‖ := by
    by_cases h : w=0
    · simp [h,N,F.zero x hx]
    · have hr : 0<‖w‖ := norm_pos_iff.mpr h
      let d := ‖w‖⁻¹ • w
      have hd : d∈S := by
        change dist d 0=1
        rw [dist_zero_right]
        unfold d
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_cancel₀ hr.ne']
      have h1 : N u≤N d := hmin hd
      have h2 : N d≤N v := hmax hd
      have he : ‖w‖ • d=w := by unfold d;rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
      have hnorm : N w=‖w‖*N d := by
        calc
          N w=N (‖w‖ • d):=congrArg N he.symm
          _=‖w‖*N d:=actualTangentGaugeHomogeneous F x hx d ‖w‖ hr
      rw [hnorm]
      exact ⟨by simpa [mul_comm] using mul_le_mul_of_nonneg_left h1 hr.le,
        by simpa [mul_comm] using mul_le_mul_of_nonneg_left h2 hr.le⟩
  refine ⟨N u,N v,ha,hM,fun w => (hbounds w).1,fun w => (hbounds w).2,?_⟩
  intro w z
  have h1 := actualTangentGaugeTriangle hn F x hx z (w-z)
  have h2 := actualTangentGaugeTriangle hn F x hx w (z-w)
  have he1 : z+(w-z)=w := by abel
  have he2 : w+(z-w)=z := by abel
  rw [he1] at h1; rw [he2] at h2
  have hb1 := (hbounds (w-z)).2
  have hb2 := (hbounds (z-w)).2
  rw [norm_sub_rev] at hb2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The linear round tangent projection reads endpoint coordinates
in a fixed tangent hyperplane. It is an inverse to tangent inclusion. -/
def actualBoundaryProjection {n : ℕ} (x : Vec (Fin (n+1))) (hx : OnSphere x) :
    Vec (Fin (n+1)) →L[ℝ] collapseTangentSubmodule x :=
  ({ toFun := fun y => ⟨tangentProjection x y,normalProjectionNormal _ _ hx⟩
     map_add' := by
       intro u v
       apply Subtype.ext
       change tangentProjection x (u+v)=tangentProjection x u+tangentProjection x v
       rw [normalProjectionFormula _ _ hx,normalProjectionFormula _ _ hx,
         normalProjectionFormula _ _ hx,dotAddRight,add_smul];abel
     map_smul' := by
       intro a u
       apply Subtype.ext
       change tangentProjection x (a • u)=a • tangentProjection x u
       rw [normalProjectionFormula _ _ hx,normalProjectionFormula _ _ hx,dotSmulRight,smul_sub,smul_smul] } : Vec (Fin (n+1)) →ₗ[ℝ] collapseTangentSubmodule x).toContinuousLinearMap

def actualBoundaryInclusion {n : ℕ} (x : Vec (Fin (n+1))) :
    collapseTangentSubmodule x →L[ℝ] Vec (Fin (n+1)) :=
  (collapseTangentSubmodule x).subtype.toContinuousLinearMap

theorem actualBoundaryProjectionInclusion {n : ℕ} (x : Vec (Fin (n+1))) (hx : OnSphere x)
    (v : collapseTangentSubmodule x) :
    actualBoundaryProjection x hx (actualBoundaryInclusion x v)=v := by
  apply Subtype.ext
  exact projectionTangentIdentity x v.val hx v.property

theorem actualBoundaryProjectionBaseZero {n : ℕ} (x : Vec (Fin (n+1))) (hx : OnSphere x) :
    actualBoundaryProjection x hx x=0 := by
  apply Subtype.ext
  change tangentProjection x x=0
  rw [normalProjectionFormula _ _ hx,show dot x x=1 from hx,one_smul,sub_self]

/-- The projection restricted to the hemisphere is a homeomorphism
onto the open dot-unit ball: inverse = w+sqrt(1-dot w w)*x. -/
def actualBoundaryHemisphere {n : ℕ} (x : Vec (Fin (n+1))) :
    Set (RoundSphereType n) := {y | 0<dot x y.val}

def actualBoundaryProjectedBall {n : ℕ} (x : Vec (Fin (n+1))) :
    Set (collapseTangentSubmodule x) := {w | dot w.val w.val<1}

theorem actualBoundaryHemisphereOpen {n : ℕ} (x : Vec (Fin (n+1))) :
    IsOpen (actualBoundaryHemisphere x) :=
  isOpen_lt continuous_const ((fixedDotContinuous x).comp continuous_subtype_val)

theorem actualBoundaryProjectedBallOpen {n : ℕ} (x : Vec (Fin (n+1))) :
    IsOpen (actualBoundaryProjectedBall x) :=
  isOpen_lt (selfDotContinuous.comp continuous_subtype_val) continuous_const

theorem actualBoundaryProjectionHemisphereBall {n : ℕ}
    (x : Vec (Fin (n+1))) (hx : OnSphere x) (y : RoundSphereType n)
    (hy : y∈actualBoundaryHemisphere x) :
    actualBoundaryProjection x hx y.val∈actualBoundaryProjectedBall x := by
  change dot (tangentProjection x y.val) (tangentProjection x y.val)<1
  rw [normalProjectionFormula _ _ hx,dotSubLeft,dotSubRight,dotSubRight,
    dotSmulLeft,dotSmulRight,dotSmulLeft,dotSmulRight,show dot x x=1 from hx,
    show dot y.val y.val=1 from y.property,dotComm y.val x]
  change 0<dot x y.val at hy
  nlinarith

def actualBoundaryHemisphereInverse {n : ℕ}
    (x : Vec (Fin (n+1))) (hx : OnSphere x)
    (w : actualBoundaryProjectedBall x) : actualBoundaryHemisphere x := by
  let s := Real.sqrt (1-dot w.val.val w.val.val)
  have hw : dot x w.val.val=0 := w.val.property
  have hs : 0<s := Real.sqrt_pos.2 (sub_pos.mpr w.property)
  have hs2 : s^2=1-dot w.val.val w.val.val := Real.sq_sqrt (sub_nonneg.mpr w.property.le)
  let y := w.val.val+s • x
  have hy : OnSphere y := by
    change dot (w.val.val+s • x) (w.val.val+s • x)=1
    rw [dotAddLeft,dotAddRight,dotAddRight,
      dotSmulLeft,dotSmulRight,dotSmulLeft,dotSmulRight,
      show dot x x=1 from hx,dotComm w.val.val x,hw]
    nlinarith
  refine ⟨⟨y,hy⟩,?_⟩
  change 0<dot x (w.val.val+s • x)
  rw [dotAddRight,dotSmulRight,hw,show dot x x=1 from hx,zero_add,mul_one]
  exact hs

def actualBoundaryHemisphereHomeo {n : ℕ}
    (x : Vec (Fin (n+1))) (hx : OnSphere x) :
    actualBoundaryHemisphere x ≃ₜ actualBoundaryProjectedBall x where
  toFun y := ⟨actualBoundaryProjection x hx y.val.val,actualBoundaryProjectionHemisphereBall x hx y.val y.property⟩
  invFun := actualBoundaryHemisphereInverse x hx
  left_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    let w := tangentProjection x y.val.val
    change w+Real.sqrt (1-dot w w) • x=y.val.val
    have h : dot w w=1-(dot x y.val.val)^2 := by
      dsimp [w]
      rw [normalProjectionFormula _ _ hx,dotSubLeft,dotSubRight,dotSubRight,
        dotSmulLeft,dotSmulRight,dotSmulLeft,dotSmulRight,show dot x x=1 from hx,
        show dot y.val.val y.val.val=1 from y.val.property,dotComm y.val.val x]
      ring
    rw [h]
    have h1 : 1-(1-(dot x y.val.val)^2)=(dot x y.val.val)^2:=by ring
    rw [h1,Real.sqrt_sq_eq_abs,abs_of_pos y.property]
    dsimp [w]
    rw [normalProjectionFormula _ _ hx]
    abel
  right_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    change tangentProjection x (w.val.val+Real.sqrt (1-dot w.val.val w.val.val) • x)=w.val.val
    rw [normalProjectionFormula _ _ hx,dotAddRight,dotSmulRight,
      show dot x w.val.val=0 from w.val.property,show dot x x=1 from hx,zero_add,mul_one]
    abel
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (actualBoundaryProjection x hx).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have h : Continuous (fun w : actualBoundaryProjectedBall x => w.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact h.add ((Real.continuous_sqrt.comp (continuous_const.sub (selfDotContinuous.comp h))).smul continuous_const)

end
end HomogeneousRanders
