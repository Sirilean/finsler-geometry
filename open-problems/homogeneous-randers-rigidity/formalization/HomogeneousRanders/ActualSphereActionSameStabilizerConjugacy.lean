import HomogeneousRanders.ActualSphereActionBillerSimplyConnected
import HomogeneousRanders.ActualSphereActionSmoothConjugacyUpgrade

/-! Once the classical classification supplies the actual
conjugacy class of isotropy in a standard linear action,
the topological equivariance is automatic from the orbit
homeomorphisms. This proves that step independently of
Poncet's exceptional isotropy-conjugacy assertions. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Topology

section
variable {G X Y:Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
  [MulAction G X] [ContinuousSMul G X] [MulAction G Y] [ContinuousSMul G Y]

theorem actualSameStabilizer_equivariantHomeomorph
    (x:X) (y:Y)
    (hx:∀ a b:X,∃ g:G,g • a=b) (hy:∀ a b:Y,∃ g:G,g • a=b)
    (hStab:MulAction.stabilizer G x=MulAction.stabilizer G y):
    ∃ E:X≃ₜY,E x=y ∧ ∀ g:G,∀ a:X,E (g • a)=g • E a:=by
  let Hx:=MulAction.stabilizer G x
  let Hy:=MulAction.stabilizer G y
  let eX:=actualCompactHomogeneousSpaceHomeomorph x hx
  have heq:Hx=Hy:=hStab
  obtain ⟨eY,hY⟩ : ∃ e : (G⧸Hx) ≃ₜ Y, ∀ g:G,e (g:G⧸Hx)=g • y := by
    rw [heq]
    exact ⟨actualCompactHomogeneousSpaceHomeomorph y hy, actualCompactHomogeneousSpaceHomeomorph_mk y hy⟩
  let E:=eX.symm.trans eY
  have hE:∀ g:G,E (g • x)=g • y:=by
    intro g
    change eY (eX.symm (g • x))=g • y
    rw [←actualCompactHomogeneousSpaceHomeomorph_mk x hx g]
    change eY (eX.symm (eX (g:G⧸Hx)))=g • y
    rw [eX.symm_apply_apply,hY]
  refine ⟨E,?_,?_⟩
  · simpa using hE (1:G)
  · intro g a
    obtain ⟨h,rfl⟩:=hx x a
    rw [←mul_smul,hE (g*h),mul_smul,hE h]

end

theorem actualStabilizer_conjugatePoint {G Y:Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [TopologicalSpace Y] [T2Space Y]
  [MulAction G Y] [ContinuousSMul G Y] (g:G) (y:Y) (h:G):
    h∈MulAction.stabilizer G (g • y)↔g⁻¹*h*g∈MulAction.stabilizer G y:=by
  constructor
  · intro hfix
    have he:h • (g • y)=g • y:=hfix
    change (g⁻¹*h*g) • y=y
    rw [mul_smul,mul_smul,he,←mul_smul,inv_mul_cancel,one_smul]
  · intro hfix
    have he:(g⁻¹*h*g) • y=y:=hfix
    change h • (g • y)=g • y
    calc
      h • (g • y)=g • ((g⁻¹*h*g) • y):=by
        simp only [←mul_smul]
        congr 1
        group
      _=g • y:=by rw [he]

variable {G X Y:Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
  [MulAction G X] [ContinuousSMul G X] [MulAction G Y] [ContinuousSMul G Y]

theorem actualConjugateStabilizer_equivariantHomeomorph
    (x:X) (y:Y) (hx:∀ a b:X,∃ g:G,g • a=b) (hy:∀ a b:Y,∃ g:G,g • a=b)
    (g:G) (hStab:∀ h:G,
      h∈MulAction.stabilizer G x↔g⁻¹*h*g∈MulAction.stabilizer G y):
    ∃ E:X≃ₜY,E x=g • y ∧ ∀ h:G,∀ a:X,E (h • a)=h • E a:=by
  apply actualSameStabilizer_equivariantHomeomorph x (g • y) hx hy
  ext h
  exact (hStab h).trans (actualStabilizer_conjugatePoint g y h).symm

end
end HomogeneousRanders
