import HomogeneousRanders.ActualStandardSphereClassification
import HomogeneousRanders.ActualSphereDistanceTransport

/-! Actual isometry group on the sphere of the manuscript.
Ambient extensions are not group elements: their genuine
restrictions give permutations of the sphere and an effective
subgroup. Multiplication and inverse use actual metric derivative
isometries, and homogeneity is precisely transitivity. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Set Filter Topology

abbrev ActualSpherePoints (ι:Type*) [Fintype ι]:={x:Vec ι // OnSphere x}

def actualSpherePermutation {ι:Type*} [Fintype ι] (D:SphereDiffeomorphism ι):
    Equiv.Perm (ActualSpherePoints ι) where
  toFun:=fun x=>⟨D.f x.val,D.intoSphere x.val x.property⟩
  invFun:=fun x=>⟨D.inv x.val,D.invIntoSphere x.val x.property⟩
  left_inv:=fun x=>Subtype.ext (D.leftInverse x.val x.property)
  right_inv:=fun x=>Subtype.ext (D.rightInverse x.val x.property)

theorem actualSpherePermutation_identity {ι:Type*} [Fintype ι]:
    actualSpherePermutation (sphereIdentityDiffeomorphism (ι:=ι))=1:=by
  ext x
  rfl

theorem actualSpherePermutation_mul {ι:Type*} [Fintype ι] (A B:SphereDiffeomorphism ι):
    actualSpherePermutation (actualSphereDiffeomorphismComp A B)=actualSpherePermutation A*actualSpherePermutation B:=by
  ext x
  rfl

theorem actualSpherePermutation_inv {ι:Type*} [Fintype ι] (A:SphereDiffeomorphism ι):
    actualSpherePermutation (actualSphereDiffeomorphismInverse A)=(actualSpherePermutation A)⁻¹:=by
  ext x
  rfl

def actualFinslerIsometries {ι:Type*} [Fintype ι] (F:SphereMetric ι):
    Subgroup (Equiv.Perm (ActualSpherePoints ι)) where
  carrier:={P | ∃ D:SphereDiffeomorphism ι,MetricIsometry F D ∧ actualSpherePermutation D=P}
  one_mem':=⟨sphereIdentityDiffeomorphism,sphereIdentityIsometry F,actualSpherePermutation_identity⟩
  mul_mem':=by
    rintro a b ⟨A,hA,rfl⟩ ⟨B,hB,rfl⟩
    exact ⟨actualSphereDiffeomorphismComp A B,actualMetricBetweenComp F F F B A hB hA,actualSpherePermutation_mul A B⟩
  inv_mem':=by
    rintro a ⟨A,hA,rfl⟩
    exact ⟨actualSphereDiffeomorphismInverse A,actualArbitraryMetricIsometryInverse F A hA,actualSpherePermutation_inv A⟩

abbrev ActualFinslerIsometryGroup {ι:Type*} [Fintype ι] (F:SphereMetric ι):=
  actualFinslerIsometries F

theorem actualFinslerIsometryGroup_transitive {ι:Type*} [Fintype ι] (F:SphereMetric ι) (hF:Homogeneous F)
    (x y:ActualSpherePoints ι):
    ∃ A:ActualFinslerIsometryGroup F,A.val x=y:=by
  obtain ⟨D,hD,hxy⟩:=hF x.val y.val x.property y.property
  exact ⟨⟨actualSpherePermutation D,D,hD,rfl⟩,Subtype.ext hxy⟩

theorem actualFinslerIsometryGroup_effective {ι:Type*} [Fintype ι] (F:SphereMetric ι)
    (A B:ActualFinslerIsometryGroup F) (h:∀ x:ActualSpherePoints ι,A.val x=B.val x):
    A=B:=by
  apply Subtype.ext
  exact Equiv.ext h

theorem actualFinslerIsometryGroup_homogeneous_iff {ι:Type*} [Fintype ι] (F:SphereMetric ι):
    Homogeneous F↔∀ x y:ActualSpherePoints ι,∃ A:ActualFinslerIsometryGroup F,A.val x=y:=by
  constructor
  · exact actualFinslerIsometryGroup_transitive F
  · intro h x y hx hy
    obtain ⟨A,hA⟩:=h ⟨x,hx⟩ ⟨y,hy⟩
    obtain ⟨D,hD,hDA⟩:=A.property
    refine ⟨D,hD,?_⟩
    have he:=congrArg Subtype.val hA
    change (A.val ⟨x,hx⟩).val=y at he
    rw [←hDA] at he
    exact he

theorem actualFinslerIsometryGroup_preservesDistance {ι:Type*} [Fintype ι] (F:SphereMetric ι)
    (A:ActualFinslerIsometryGroup F) (x y:ActualSpherePoints ι):
    forwardDistance F (A.val x).val (A.val y).val=forwardDistance F x.val y.val:=by
  obtain ⟨D,hD,hDA⟩:=A.property
  rw [←hDA]
  exact actualMetricBetweenForwardDistance F F D hD x.val y.val x.property y.property

theorem actualSpherePermutation_continuous {ι:Type*} [Fintype ι] (D:SphereDiffeomorphism ι):
    Continuous (actualSpherePermutation D:ActualSpherePoints ι→ActualSpherePoints ι):=by
  exact (D.smoothF.continuous.comp continuous_subtype_val).subtype_mk _

theorem actualFinslerIsometryGroup_continuous {ι:Type*} [Fintype ι] (F:SphereMetric ι)
    (A:ActualFinslerIsometryGroup F):
    Continuous (A.val:ActualSpherePoints ι→ActualSpherePoints ι):=by
  obtain ⟨D,hD,hDA⟩:=A.property
  rw [←hDA]
  exact actualSpherePermutation_continuous D

end
end HomogeneousRanders
