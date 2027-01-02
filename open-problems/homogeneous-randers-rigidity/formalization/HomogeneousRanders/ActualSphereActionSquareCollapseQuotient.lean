import HomogeneousRanders.ActualSphereActionSquareCollapse

/-! Exact fibres of the collapse and descent of continuous boundary-constant maps. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology

def actualSquareBoundary (p:unitInterval×unitInterval):Prop:=
  p.1=0 ∨ p.1=1 ∨ p.2=0 ∨ p.2=1

theorem actualSquareBoundary_iff (p:unitInterval×unitInterval):
    actualSquareBoundary p ↔ ‖actualSquareVec p‖=1:=by
  constructor
  · intro h
    apply le_antisymm (actualSquareVec_norm_le_one p)
    rcases h with h|h|h|h
    · have hb:=norm_le_pi_norm (actualSquareVec p) 0
      simpa [actualSquareVec,h] using hb
    · have hb:=norm_le_pi_norm (actualSquareVec p) 0
      norm_num [actualSquareVec,h] at hb ⊢; exact hb
    · have hb:=norm_le_pi_norm (actualSquareVec p) 1
      simpa [actualSquareVec,h] using hb
    · have hb:=norm_le_pi_norm (actualSquareVec p) 1
      norm_num [actualSquareVec,h] at hb ⊢; exact hb
  · intro h
    by_contra hn
    have h0:0<p.1.val:=lt_of_le_of_ne p.1.property.1 (fun e=>hn (Or.inl (Subtype.ext e.symm)))
    have h1:p.1.val<1:=lt_of_le_of_ne p.1.property.2 (fun e=>hn (Or.inr (Or.inl (Subtype.ext e))))
    have h2:0<p.2.val:=lt_of_le_of_ne p.2.property.1 (fun e=>hn (Or.inr (Or.inr (Or.inl (Subtype.ext e.symm)))))
    have h3:p.2.val<1:=lt_of_le_of_ne p.2.property.2 (fun e=>hn (Or.inr (Or.inr (Or.inr (Subtype.ext e)))))
    let r:=max |2*p.1.val-1| |2*p.2.val-1|
    have hr:r<1:=max_lt (abs_lt.mpr (by constructor <;> linarith)) (abs_lt.mpr (by constructor <;> linarith))
    have hle:‖actualSquareVec p‖≤r:=by
      rw [pi_norm_le_iff_of_nonempty]
      intro i
      fin_cases i
      · simp [actualSquareVec,Real.norm_eq_abs,r]
      · simp [actualSquareVec,Real.norm_eq_abs,r]
    linarith

theorem actualSquareVec_surj_closedBall (u:Vec (Fin 2)) (hu:‖u‖≤1):
    ∃ p:unitInterval×unitInterval,actualSquareVec p=u:=by
  have hb:∀ i:Fin 2,|u i|≤1:=fun i=>by
    rw [←Real.norm_eq_abs]
    exact (norm_le_pi_norm u i).trans hu
  let p:unitInterval×unitInterval:=
    (⟨(u 0+1)/2,by have h:=abs_le.mp (hb 0);constructor <;> linarith⟩,
     ⟨(u 1+1)/2,by have h:=abs_le.mp (hb 1);constructor <;> linarith⟩)
  refine ⟨p,?_⟩
  funext i
  fin_cases i <;> simp [actualSquareVec,p] <;> ring

def actualSquareStretch (u:Vec (Fin 2)):Vec (Fin 2):=(1-‖u‖)⁻¹ • u
def actualSquareShrink (w:Vec (Fin 2)):Vec (Fin 2):=(1+‖w‖)⁻¹ • w

theorem actualSquareShrink_norm_lt (w:Vec (Fin 2)):‖actualSquareShrink w‖<1:=by
  have h:0<1+‖w‖:=by positivity
  rw [actualSquareShrink,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),←div_eq_inv_mul]
  exact (div_lt_one h).mpr (by linarith)

theorem actualSquareStretch_shrink (w:Vec (Fin 2)):
    actualSquareStretch (actualSquareShrink w)=w:=by
  have h:0<1+‖w‖:=by positivity
  have hs:1-‖actualSquareShrink w‖=(1+‖w‖)⁻¹:=by
    rw [actualSquareShrink,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h)]
    field_simp [h.ne']
    ring
  rw [actualSquareStretch,hs,inv_inv,actualSquareShrink,smul_smul,mul_inv_cancel₀ h.ne',one_smul]

theorem actualSquareShrink_stretch (u:Vec (Fin 2)) (hu:‖u‖<1):
    actualSquareShrink (actualSquareStretch u)=u:=by
  have h:0<1-‖u‖:=sub_pos.mpr hu
  have hs:1+‖actualSquareStretch u‖=(1-‖u‖)⁻¹:=by
    rw [actualSquareStretch,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h)]
    field_simp [h.ne']
    ring
  rw [actualSquareShrink,hs,inv_inv,actualSquareStretch,smul_smul,mul_inv_cancel₀ h.ne',one_smul]

theorem actualSquareCollapse_boundary_iff (p:unitInterval×unitInterval):
    actualSquareCollapse p=actualSquareCollapsePole ↔ actualSquareBoundary p:=by
  constructor
  · intro h
    by_contra hb
    have hi:‖actualSquareVec p‖<1:=
      lt_of_le_of_ne (actualSquareVec_norm_le_one p) (fun e=>hb ((actualSquareBoundary_iff p).mpr e))
    have he:=congrArg Subtype.val h
    change actualSquareCollapseAmbient (actualSquareVec p)=actualSquareCollapsePole.val at he
    rw [actualSquareCollapseAmbient_interior _ hi] at he
    apply stereoNorthInvNotNorth (actualSquareStretch (actualSquareVec p))
    simpa [actualSquareCollapsePole] using congrFun he 0
  · intro h
    exact Subtype.ext (actualSquareCollapseAmbient_boundary _ ((actualSquareBoundary_iff p).mp h))

theorem actualSquareCollapse_surjective:Function.Surjective actualSquareCollapse:=by
  intro x
  by_cases hx:x.val 0=1
  · have ht:stereoTail x.val=0:=by
      apply stereoDotZero
      have hs:=stereoSplit x.val
      rw [show dot x.val x.val=1 from x.property,hx] at hs
      linarith
    have he:x=actualSquareCollapsePole:=by
      apply Subtype.ext
      funext j
      refine Fin.cases ?_ (fun i=>?_) j
      · simpa [actualSquareCollapsePole] using hx
      · simpa [stereoTail,actualSquareCollapsePole] using congrFun ht i
    refine ⟨(0,0),?_⟩
    rw [he]
    exact (actualSquareCollapse_boundary_iff (0,0)).mpr (Or.inl rfl)
  · let w:=stereoNorthCoord x.val
    let u:=actualSquareShrink w
    have hu:‖u‖<1:=actualSquareShrink_norm_lt w
    obtain ⟨p,hp⟩:=actualSquareVec_surj_closedBall u hu.le
    refine ⟨p,Subtype.ext ?_⟩
    change actualSquareCollapseAmbient (actualSquareVec p)=x.val
    rw [hp,actualSquareCollapseAmbient_interior _ hu]
    change stereoNorthInv (actualSquareStretch u)=x.val
    rw [show actualSquareStretch u=w from actualSquareStretch_shrink w]
    exact stereoNorthInvCoord _ x.property hx

theorem actualSquareCollapse_fibres (p q:unitInterval×unitInterval):
    actualSquareCollapse p=actualSquareCollapse q↔
      p=q ∨ (actualSquareBoundary p∧actualSquareBoundary q):=by
  constructor
  · intro h
    by_cases hp:actualSquareBoundary p
    · exact Or.inr ⟨hp,(actualSquareCollapse_boundary_iff q).mp
        (h.symm.trans ((actualSquareCollapse_boundary_iff p).mpr hp))⟩
    · have hq:¬actualSquareBoundary q:=fun hh=>hp ((actualSquareCollapse_boundary_iff p).mp
        (h.trans ((actualSquareCollapse_boundary_iff q).mpr hh)))
      have hpi:‖actualSquareVec p‖<1:=
        lt_of_le_of_ne (actualSquareVec_norm_le_one p) (fun e=>hp ((actualSquareBoundary_iff p).mpr e))
      have hqi:‖actualSquareVec q‖<1:=
        lt_of_le_of_ne (actualSquareVec_norm_le_one q) (fun e=>hq ((actualSquareBoundary_iff q).mpr e))
      have he:=congrArg Subtype.val h
      change actualSquareCollapseAmbient (actualSquareVec p)=actualSquareCollapseAmbient (actualSquareVec q) at he
      rw [actualSquareCollapseAmbient_interior _ hpi,actualSquareCollapseAmbient_interior _ hqi] at he
      have hw:=congrArg stereoNorthCoord he
      rw [stereoNorthCoordInv,stereoNorthCoordInv] at hw
      have hv:=congrArg actualSquareShrink hw
      change actualSquareShrink (actualSquareStretch (actualSquareVec p))=
        actualSquareShrink (actualSquareStretch (actualSquareVec q)) at hv
      rw [actualSquareShrink_stretch _ hpi,actualSquareShrink_stretch _ hqi] at hv
      exact Or.inl (actualSquareVec_injective hv)
  · rintro (rfl|⟨hp,hq⟩)
    · rfl
    · exact ((actualSquareCollapse_boundary_iff p).mpr hp).trans
        ((actualSquareCollapse_boundary_iff q).mpr hq).symm

theorem actualSquareCollapse_descend {Y:Type*} [TopologicalSpace Y]
    (F:unitInterval×unitInterval→Y) (hF:Continuous F) (y:Y)
    (hB:∀ p,actualSquareBoundary p→F p=y):
    ∃ f:RoundSphereType 2→Y,Continuous f∧
      (∀ p,f (actualSquareCollapse p)=F p)∧f actualSquareCollapsePole=y:=by
  classical
  let s:=fun x=>Classical.choose (actualSquareCollapse_surjective x)
  have hs:∀ x,actualSquareCollapse (s x)=x:=fun x=>Classical.choose_spec (actualSquareCollapse_surjective x)
  let f:=F∘s
  have he:∀ p,f (actualSquareCollapse p)=F p:=by
    intro p
    rcases (actualSquareCollapse_fibres (s (actualSquareCollapse p)) p).mp
      (hs (actualSquareCollapse p)) with h|⟨h1,h2⟩
    · simp [f,h]
    · exact (hB _ h1).trans (hB _ h2).symm
  refine ⟨f,?_,he,?_⟩
  · rw [continuous_iff_isClosed]
    intro C hC
    have hEq:f⁻¹' C=actualSquareCollapse '' (F⁻¹' C):=by
      ext x
      constructor
      · intro hx
        refine ⟨s x,?_ ,hs x⟩
        exact hx
      · rintro ⟨p,hp,rfl⟩
        change f (actualSquareCollapse p)∈C
        rw [he]
        exact hp
    rw [hEq]
    exact ((hC.preimage hF).isCompact.image actualSquareCollapse_continuous).isClosed
  · have hb:actualSquareBoundary (0,0):=Or.inl rfl
    rw [←(actualSquareCollapse_boundary_iff (0,0)).mpr hb,he]
    exact hB _ hb

end
end HomogeneousRanders
