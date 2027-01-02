import HomogeneousRanders.ActualSphereActionLowerSphereNullHomotopy

/-! Continuous square-to-sphere collapse with the entire
boundary sent to one pole. On the interior it is the exact
stereographic inverse of u/(1-||u||∞). Writing the rational
formula before cancelling the denominator proves boundary
continuity without a limiting argument. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology

def actualSquareVec (p:unitInterval×unitInterval):Vec (Fin 2):=
  ![2*p.1.val-1,2*p.2.val-1]

theorem actualSquareVec_continuous:Continuous actualSquareVec:=by
  unfold actualSquareVec
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun p : unitInterval × unitInterval => 2*p.1.val-1)
    fun_prop
  · change Continuous (fun p : unitInterval × unitInterval => 2*p.2.val-1)
    fun_prop

theorem actualSquareVec_injective:Function.Injective actualSquareVec:=by
  intro p q h
  have h0:=congrFun h 0
  have h1:=congrFun h 1
  apply Prod.ext
  · apply Subtype.ext
    change 2*p.1.val-1=2*q.1.val-1 at h0
    linarith
  · apply Subtype.ext
    change 2*p.2.val-1=2*q.2.val-1 at h1
    linarith

theorem actualSquareVec_norm_le_one (p:unitInterval×unitInterval):
    ‖actualSquareVec p‖≤1:=by
  rw [pi_norm_le_iff_of_nonempty]
  intro i
  fin_cases i <;> simp [actualSquareVec,Real.norm_eq_abs,abs_le] <;>
    constructor <;> linarith [p.1.property.1,p.1.property.2,p.2.property.1,p.2.property.2]

def actualSquareCollapseAmbient (u:Vec (Fin 2)):Vec (Fin 3):=
  let d:=1-‖u‖
  let a:=dot u u
  Fin.cons ((a-d^2)/(a+d^2)) ((2*d/(a+d^2)) • u)

theorem actualSquareCollapse_denom_pos (u:Vec (Fin 2)):
    0<dot u u+(1-‖u‖)^2:=by
  by_cases h:u=0
  · simp [h,dot]
  · linarith [roundDotSelfPositive u h,sq_nonneg (1-‖u‖)]

theorem actualSquareCollapseAmbient_continuous:Continuous actualSquareCollapseAmbient:=by
  unfold actualSquareCollapseAmbient
  apply continuous_pi
  intro i
  fin_cases i
  · simp only
    exact (by unfold dot;fun_prop : Continuous (fun u:Vec (Fin 2)=>dot u u-(1-‖u‖)^2)).div
      (by unfold dot;fun_prop) (fun u=>(actualSquareCollapse_denom_pos u).ne')
  · simp only
    exact ((by fun_prop : Continuous (fun u:Vec (Fin 2)=>2*(1-‖u‖))).div
      (by unfold dot;fun_prop) (fun u=>(actualSquareCollapse_denom_pos u).ne')).mul (continuous_apply _)
  · simp only
    exact ((by fun_prop : Continuous (fun u:Vec (Fin 2)=>2*(1-‖u‖))).div
      (by unfold dot;fun_prop) (fun u=>(actualSquareCollapse_denom_pos u).ne')).mul (continuous_apply _)

theorem actualSquareCollapseAmbient_unit (u:Vec (Fin 2)):OnSphere (actualSquareCollapseAmbient u):=by
  let d:=1-‖u‖
  let a:=dot u u
  have hden:a+d^2≠0:=(actualSquareCollapse_denom_pos u).ne'
  unfold OnSphere
  rw [stereoSplit]
  change ((a-d^2)/(a+d^2))*((a-d^2)/(a+d^2))+
    dot ((2*d/(a+d^2)) • u) ((2*d/(a+d^2)) • u)=1
  rw [stereoDotScale]
  field_simp [hden]
  ring

def actualSquareCollapse (p:unitInterval×unitInterval):RoundSphereType 2:=
  ⟨actualSquareCollapseAmbient (actualSquareVec p),actualSquareCollapseAmbient_unit _⟩

theorem actualSquareCollapse_continuous:Continuous actualSquareCollapse:=
  (actualSquareCollapseAmbient_continuous.comp actualSquareVec_continuous).subtype_mk _

def actualSquareCollapsePole:RoundSphereType 2:=
  ⟨Fin.cons 1 0,by simp [OnSphere,dot,Fin.sum_univ_succ]⟩

theorem actualSquareCollapseAmbient_boundary (u:Vec (Fin 2)) (h:‖u‖=1):
    actualSquareCollapseAmbient u=actualSquareCollapsePole.val:=by
  have h0:dot u u≠0:=by
    apply (roundDotSelfPositive u ?_).ne'
    intro hu
    rw [hu,norm_zero] at h
    norm_num at h
  simp [actualSquareCollapseAmbient,actualSquareCollapsePole,h,div_self h0]

theorem actualSquareCollapseAmbient_interior (u:Vec (Fin 2)) (h:‖u‖<1):
    actualSquareCollapseAmbient u=stereoNorthInv ((1-‖u‖)⁻¹ • u):=by
  let d:=1-‖u‖
  have hd:d≠0:=sub_ne_zero.mpr (ne_of_gt h)
  have hden:dot u u+d^2≠0:=(actualSquareCollapse_denom_pos u).ne'
  unfold actualSquareCollapseAmbient stereoNorthInv
  change (Fin.cons ((dot u u-d^2)/(dot u u+d^2)) ((2*d/(dot u u+d^2)) • u) : Vec (Fin 3))=
    Fin.cons ((dot (d⁻¹ • u) (d⁻¹ • u)-1)/(dot (d⁻¹ • u) (d⁻¹ • u)+1))
      ((2/(dot (d⁻¹ • u) (d⁻¹ • u)+1)) • (d⁻¹ • u))
  rw [stereoDotScale,smul_smul]
  congr 1
  · field_simp [hd,hden]
  · congr 1
    field_simp [hd,hden]

end
end HomogeneousRanders
