import HomogeneousRanders.ActualSphereActionCompactTopologicalGroup

/-! The actual stabilizer has a faithful linear representation:
the tangent derivative, extended by the identity on the radial
line. The matrix representation is independent of an ambient
extension of the original sphere diffeomorphism. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped BigOperators ContDiff

def actualSphereIsotropy {n:ℕ} (F:SphereMetric (Fin (n+1))) (x:RoundSphereType n):
    Subgroup (ActualFinslerIsometryGroup F) where
  carrier:={A|A.val x=x}
  one_mem':=rfl
  mul_mem':=by intro A B hA hB;change A.val (B.val x)=x;rw [hB,hA]
  inv_mem':=by intro A hA;change A.val.symm x=x;rw [←hA,A.val.symm_apply_apply];exact Eq.symm hA

theorem actualSphereIsotropy_fixed {n:ℕ} {F:SphereMetric (Fin (n+1))} {x:RoundSphereType n}
    (A:actualSphereIsotropy F x):(actualIsometryRepresentative A.val).f x.val=x.val:=by
  have h:=congrArg Subtype.val A.property
  rw [←(actualIsometryRepresentative_spec A.val).2] at h
  exact h

def actualSphereIsotropyTangent {n:ℕ} {F:SphereMetric (Fin (n+1))} {x:RoundSphereType n}
    (A:actualSphereIsotropy F x):
    collapseTangentSubmodule x.val→L[ℝ]collapseTangentSubmodule x.val:=
  ({toFun:=fun u=>⟨fderiv ℝ (actualIsometryRepresentative A.val).f x.val u.val,by
      have h:=actualSphereDiffeomorphismDerivativeTangent (actualIsometryRepresentative A.val)
        x.val u.val x.property u.property
      rwa [actualSphereIsotropy_fixed A] at h⟩
    map_add':=by intro u v;apply Subtype.ext;exact map_add _ _ _
    map_smul':=by intro a u;apply Subtype.ext;exact map_smul _ _ _}:
    collapseTangentSubmodule x.val→ₗ[ℝ]collapseTangentSubmodule x.val).toContinuousLinearMap

theorem actualSphereIsotropyTangent_preservesGauge {n:ℕ} {F:SphereMetric (Fin (n+1))} {x:RoundSphereType n}
    (A:actualSphereIsotropy F x) (u:collapseTangentSubmodule x.val):
    F.F x.val (actualSphereIsotropyTangent A u).val=F.F x.val u.val:=by
  have h:=(actualIsometryRepresentative_spec A.val).1 x.val u.val x.property u.property
  rwa [actualSphereIsotropy_fixed A] at h

theorem actualSphereIsotropyTangent_mul {n:ℕ} {F:SphereMetric (Fin (n+1))} {x:RoundSphereType n}
    (A B:actualSphereIsotropy F x):
    actualSphereIsotropyTangent (A*B)=(actualSphereIsotropyTangent A).comp (actualSphereIsotropyTangent B):=by
  let D:=actualIsometryRepresentative A.val
  let E:=actualIsometryRepresentative B.val
  let C:=actualSphereDiffeomorphismComp D E
  have hC:actualSpherePermutation C=(A*B).val.val:=by
    rw [actualSpherePermutation_mul,(actualIsometryRepresentative_spec A.val).2,(actualIsometryRepresentative_spec B.val).2]
    rfl
  ext u : 1
  apply Subtype.ext
  have hrep:∀ z,OnSphere z→(actualIsometryRepresentative (A*B).val).f z=C.f z:=by
    intro z hz
    have H:actualSpherePermutation (actualIsometryRepresentative (A*B).val)=actualSpherePermutation C:=
      (actualIsometryRepresentative_spec (A*B).val).2.trans hC.symm
    exact congrArg Subtype.val (DFunLike.congr_fun H ⟨z,hz⟩)
  change fderiv ℝ (actualIsometryRepresentative (A*B).val).f x.val u.val=
    fderiv ℝ D.f x.val (fderiv ℝ E.f x.val u.val)
  rw [actualSphereRestrictionDerivativeEqual _ C hrep x.val u.val x.property u.property]
  rw [show C=actualSphereDiffeomorphismComp D E from rfl,actualSphereDiffeomorphismCompDerivative,show E.f x.val=x.val from actualSphereIsotropy_fixed B]

theorem actualSphereIsotropyTangent_one {n:ℕ} {F:SphereMetric (Fin (n+1))} {x:RoundSphereType n}:
    actualSphereIsotropyTangent (1:actualSphereIsotropy F x)=ContinuousLinearMap.id ℝ (collapseTangentSubmodule x.val):=by
  ext u : 1
  apply Subtype.ext
  have he:∀ z,OnSphere z→(actualIsometryRepresentative (1:ActualFinslerIsometryGroup F)).f z=z:=by
    intro z hz
    have H:actualSpherePermutation (actualIsometryRepresentative (1:ActualFinslerIsometryGroup F))=1:=
      (actualIsometryRepresentative_spec (1:ActualFinslerIsometryGroup F)).2
    exact congrArg Subtype.val (DFunLike.congr_fun H ⟨z,hz⟩)
  change fderiv ℝ (actualIsometryRepresentative (1:ActualFinslerIsometryGroup F)).f x.val u.val=u.val
  rw [actualSphereRestrictionDerivativeEqual _ (sphereIdentityDiffeomorphism) he x.val u.val x.property u.property]
  simp [sphereIdentityDiffeomorphism]

theorem actualSphereIsotropyTangent_injective {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} (hAtlas:HasAtlas (ι:=Fin (n+1)) n) (x:RoundSphereType n):
    Function.Injective (actualSphereIsotropyTangent (F:=F) (x:=x)):=by
  intro A B h
  have hjet:∀ u,Tangent x.val u→
      fderiv ℝ (actualIsometryRepresentative A.val).f x.val u=
      fderiv ℝ (actualIsometryRepresentative B.val).f x.val u:=by
    intro u hu
    exact congrArg Subtype.val (DFunLike.congr_fun h ⟨u,hu⟩)
  have he:=actualSphereIsometryEqualFromJet hn F hAtlas _ _
    (actualIsometryRepresentative_spec A.val).1 (actualIsometryRepresentative_spec B.val).1
    x ((actualSphereIsotropy_fixed A).trans (actualSphereIsotropy_fixed B).symm) hjet
  apply Subtype.ext
  apply actualFinslerIsometryGroup_effective
  intro z
  rw [←(actualIsometryRepresentative_spec A.val).2,←(actualIsometryRepresentative_spec B.val).2]
  exact Subtype.ext (he z)

def actualSphereIsotropyTangentEquiv {n:ℕ} {F:SphereMetric (Fin (n+1))} {x:RoundSphereType n}
    (A:actualSphereIsotropy F x):
    collapseTangentSubmodule x.val≃L[ℝ]collapseTangentSubmodule x.val where
  toLinearEquiv:=
    {toLinearMap:=(actualSphereIsotropyTangent A).toLinearMap
     invFun:=actualSphereIsotropyTangent A⁻¹
     left_inv:=by intro v;have h:=DFunLike.congr_fun (actualSphereIsotropyTangent_mul A⁻¹ A) v
                  rw [inv_mul_cancel,actualSphereIsotropyTangent_one] at h
                  exact h.symm
     right_inv:=by intro v;have h:=DFunLike.congr_fun (actualSphereIsotropyTangent_mul A A⁻¹) v
                   rw [mul_inv_cancel,actualSphereIsotropyTangent_one] at h
                   exact h.symm}
  continuous_toFun:=(actualSphereIsotropyTangent A).continuous
  continuous_invFun:=(actualSphereIsotropyTangent A⁻¹).continuous

theorem actualSphereIsotropyTangentEquiv_injective {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} (hAtlas:HasAtlas (ι:=Fin (n+1)) n) (x:RoundSphereType n):
    Function.Injective (actualSphereIsotropyTangentEquiv (F:=F) (x:=x)):=by
  intro A B h
  apply actualSphereIsotropyTangent_injective hn hAtlas x
  ext u : 1
  exact DFunLike.congr_fun h u

end
end HomogeneousRanders
