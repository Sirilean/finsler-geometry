import HomogeneousRanders.ActualSphereActionFiniteNormalFactors
import HomogeneousRanders.ActualSphereActionSameStabilizerConjugacy

/-! Each normal factor of a transitive action has one weak
orbit type; if its commuting complement generates the full
group, it has one ordinary orbit type. Also the centralizer
of a transitive action acts freely. These are the actual
elementary prerequisites to the homological sphere-action
theorems of Montgomery--Samelson and Borel. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Topology

variable {G X:Type*} [Group G] [MulAction G X]

theorem actualNormalFactor_stabilizer_conjugate (H:Subgroup G) [H.Normal]
    (g:G) (x:X) (a:G):
    a∈H ∧ a • (g • x)=g • x↔g⁻¹*a*g∈H ∧ (g⁻¹*a*g) • x=x:=by
  constructor
  · rintro ⟨ha,hfix⟩
    refine ⟨?_,?_⟩
    · have h: g⁻¹*a*(g⁻¹)⁻¹∈H:=Subgroup.Normal.conj_mem inferInstance a ha g⁻¹
      simpa using h
    · calc
        (g⁻¹*a*g) • x=g⁻¹ • (a • (g • x)):=by rw [mul_smul,mul_smul]
        _=x:=by rw [hfix,←mul_smul,inv_mul_cancel,one_smul]
  · rintro ⟨ha,hfix⟩
    refine ⟨?_,?_⟩
    · have h:g*(g⁻¹*a*g)*g⁻¹∈H:=Subgroup.Normal.conj_mem inferInstance _ ha g
      have he:g*(g⁻¹*a*g)*g⁻¹=a:=by group
      rwa [he] at h
    · calc
        a • (g • x)=g • ((g⁻¹*a*g) • x):=by rw [←mul_smul,←mul_smul];congr 1;group
        _=g • x:=by rw [hfix]

theorem actualNormalFactor_weakOrbitType (H:Subgroup G) [H.Normal]
    (hTrans:∀ x y:X,∃ g:G,g • x=y) (x y:X):
    ∃ g:G,∀ a:G,a∈H ∧ a • y=y↔g⁻¹*a*g∈H ∧ (g⁻¹*a*g) • x=x:=by
  obtain ⟨g,rfl⟩:=hTrans x y
  exact ⟨g,actualNormalFactor_stabilizer_conjugate H g x⟩

theorem actualCommutingComplement_sameStabilizer {H K:Subgroup G}
    (hComm:∀ h∈H,∀ k∈K,Commute h k) (x:X) {k:G} (hk:k∈K):
    ∀ a∈H,a • (k • x)=k • x↔a • x=x:=by
  intro a ha
  have he:a • (k • x)=k • (a • x):=by
    rw [←mul_smul,←mul_smul,(hComm a ha k hk).eq]
  rw [he]
  constructor
  · intro h
    have h' := congrArg (fun y:X=>k⁻¹ • y) h
    simpa only [inv_smul_smul] using h'
  · intro h
    rw [h]

theorem actualCommutingFactors_oneOrbitType {H K:Subgroup G}
    (hComm:∀ h∈H,∀ k∈K,Commute h k)
    (hProduct:∀ g:G,∃ h∈H,∃ k∈K,g=h*k)
    (hTrans:∀ x y:X,∃ g:G,g • x=y) (x y:X):
    ∃ h∈H,∀ a∈H,a • y=y↔(h⁻¹*a*h) • x=x:=by
  obtain ⟨g,rfl⟩:=hTrans x y
  obtain ⟨h,hh,k,hk,rfl⟩:=hProduct g
  refine ⟨h,hh,?_⟩
  intro a ha
  have he : a • (h • (k • x)) = h • (k • x) ↔ (h⁻¹*a*h) • (k • x) = k • x := by
    rw [mul_smul,mul_smul,inv_smul_eq_iff]
  rw [mul_smul h k x,he]
  have hmem:h⁻¹*a*h∈H:=H.mul_mem (H.mul_mem (H.inv_mem hh) ha) hh
  exact actualCommutingComplement_sameStabilizer hComm x hk _ hmem

theorem actualTransitiveCentralizer_free [FaithfulSMul G X]
    (H K:Subgroup G) (hH:∀ x y:X,∃ h∈H,h • x=y)
    (hComm:∀ h∈H,∀ k∈K,Commute h k)
    (x:X) {k:G} (hk:k∈K) (hFix:k • x=x):k=1:=by
  refine eq_of_smul_eq_smul (α := X) ?_
  intro y
  obtain ⟨h,hh,rfl⟩:=hH x y
  rw [one_smul,←mul_smul,←(hComm h hh k hk).eq,mul_smul,hFix]

theorem actualCenterOfTransitiveAction_free [FaithfulSMul G X]
    (hTrans:∀ x y:X,∃ g:G,g • x=y)
    (x:X) {g:G} (hCenter:∀ h:G,Commute g h) (hFix:g • x=x):g=1:=by
  refine eq_of_smul_eq_smul (α := X) ?_
  intro y
  obtain ⟨h,rfl⟩:=hTrans x y
  rw [one_smul,←mul_smul,(hCenter h).eq,mul_smul,hFix]

end
end HomogeneousRanders
