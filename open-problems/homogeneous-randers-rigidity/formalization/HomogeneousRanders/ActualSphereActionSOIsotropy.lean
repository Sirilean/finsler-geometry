import HomogeneousRanders.ActualSphereActionRoundRigidity

namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set

def actualSOGroup {m:ℕ} (A:Matrix (Fin m) (Fin m) ℝ):Prop:=
  RealPairingMatrix A ∧ A.det=1

theorem actualSO_exists_unit_tangent {m:ℕ} (hm:3≤m) (x:Vec (Fin m)):
    ∃ n:Vec (Fin m),OnSphere n ∧ Tangent x n:=by
  obtain ⟨a,han,ha,_⟩:=realPairing_frame_perpendicular hm x x
  let r:=roundLength a
  have hr:0<r:=roundLengthPositive a han
  let n:=r⁻¹ • a
  refine ⟨n,?_,tangentScaled x a r⁻¹ ha⟩
  unfold OnSphere n
  rw [dotSmulLeft,dotSmulRight,←actualRoundLengthSquare]
  change r⁻¹*(r⁻¹*r^2)=1
  field_simp [hr.ne']

theorem actualSO_round_isotropy {m:ℕ} (hm:3≤m):
    ActualRoundIsotropyAction (actualSOGroup (m:=m)):=by
  refine ⟨fun A hA=>hA.1,?_,?_⟩
  · intro x z hx hz
    obtain ⟨n,hn,hxn⟩:=actualSO_exists_unit_tangent hm x
    obtain ⟨w,hw,hzw⟩:=actualSO_exists_unit_tangent hm z
    obtain ⟨A,hA,hAd,hAx,_⟩:=actualSO_frame_transitive hm x n z w hx hn hz hw hxn hzw
    exact ⟨A,⟨hA,hAd⟩,hAx⟩
  · intro x y z hx hy hz hxy hxz
    obtain ⟨A,hA,hAd,hAx,hAy⟩:=actualSO_frame_transitive hm x y x z hx hy hx hz hxy hxz
    exact ⟨A,⟨hA,hAd⟩,hAx,hAy⟩

theorem actualSO_scalar_round {m d:ℕ} (hm:3≤m) (F:SphereMetric (Fin m))
    (hF:SOStandardInvariant F) (hAtlas:HasAtlas (ι:=Fin m) d)
    (x:Vec (Fin m)) (hx:OnSphere x):
    ∃ s>0,(∀ x p,OnSphere x→Tangent x p→support F.F x p=s*roundLength p) ∧ ConstantFlag d F (s^2):=by
  obtain ⟨n,hn,ht⟩:=actualSO_exists_unit_tangent hm x
  exact actualRoundIsotropy_scalarFlag actualSOGroup (actualSO_round_isotropy hm) F
    (fun A hA=>hF A hA.1 hA.2) hAtlas x n hx hn ht

end
end HomogeneousRanders
