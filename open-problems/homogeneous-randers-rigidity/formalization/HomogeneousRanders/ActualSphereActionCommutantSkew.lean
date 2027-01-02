import HomogeneousRanders.ActualSphereActionCommutantSimilarity

/-! The imaginary subspace of the real commutant has a
Clifford anticommutator with its positive evaluation inner
product. Associativity then rules out an imaginary direction
orthogonal to a quaternionic triple. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace

section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def ActualSkewLinear (T:E→ₗ[ℝ]E):Prop:=
  ∀ x y:E,inner ℝ (T x) y=-inner ℝ x (T y)

end

theorem actualLinearCommutant_skewProjection {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A:Set (E→ₗ[ℝ]E))
    (hA:ActualOrthogonalTransitiveFamily A) {T:E→ₗ[ℝ]E}
    (hT:T∈ActualLinearCommutant A) (u:E) (hu:‖u‖=1):
    let S:=T-inner ℝ (T u) u • LinearMap.id
    S∈ActualLinearCommutant A ∧ ActualSkewLinear S:=by
  dsimp
  refine ⟨(ActualLinearCommutant A).sub_mem hT
    ((ActualLinearCommutant A).smul_mem _ (actualLinearCommutant_id A)),?_⟩
  intro x y
  have h:=actualLinearCommutant_symmetricPart A hA hT u hu x y
  change inner ℝ (T x-inner ℝ (T u) u • x) y=
    -inner ℝ x (T y-inner ℝ (T u) u • y)
  rw [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm x (T y)] at h
  linarith

theorem actualSkewLinear_eval_orthogonal {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {T:E→ₗ[ℝ]E} (hT:ActualSkewLinear T) (x:E):
    inner ℝ (T x) x=0:=by
  have h:=hT x x
  rw [real_inner_comm (T x) x] at h
  linarith

theorem actualSkewLinear_add {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {S T:E→ₗ[ℝ]E} (hS:ActualSkewLinear S) (hT:ActualSkewLinear T):
    ActualSkewLinear (S+T):=by
  intro x y
  change inner ℝ (S x+T x) y=-inner ℝ x (S y+T y)
  rw [inner_add_left,inner_add_right,hS,hT]
  ring

theorem actualSkewLinear_smul {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (r:ℝ) {T:E→ₗ[ℝ]E} (hT:ActualSkewLinear T):
    ActualSkewLinear (r • T):=by
  intro x y
  change inner ℝ (r • T x) y=-inner ℝ x (r • T y)
  rw [real_inner_smul_left,real_inner_smul_right,hT]
  ring

theorem actualLinearCommutant_skewSquare {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A:Set (E→ₗ[ℝ]E))
    (hA:ActualOrthogonalTransitiveFamily A) {T:E→ₗ[ℝ]E}
    (hT:T∈ActualLinearCommutant A) (hSkew:ActualSkewLinear T) (u:E) (hu:‖u‖=1):
    T.comp T=-(‖T u‖^2) • LinearMap.id:=by
  ext x
  let c:=‖T u‖^2
  have hv:∀ y:E,inner ℝ (T (T x)) y=-c*inner ℝ x y:=by
    intro y
    rw [hSkew (T x) y,actualLinearCommutant_similarityInner A hA hT u hu]
    ring
  let z:=T (T x)-(-c) • x
  have hz:inner ℝ z z=0:=by
    change inner ℝ (T (T x)-(-c) • x) z=0
    rw [inner_sub_left,real_inner_smul_left,hv z,sub_self]
  have hz0:z=0:=by
    rw [real_inner_self_eq_norm_sq] at hz
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg z])
  exact sub_eq_zero.mp hz0

theorem actualLinearCommutant_skewAnticommutator {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A:Set (E→ₗ[ℝ]E))
    (hA:ActualOrthogonalTransitiveFamily A) {S T:E→ₗ[ℝ]E}
    (hS:S∈ActualLinearCommutant A) (hT:T∈ActualLinearCommutant A)
    (hs:ActualSkewLinear S) (ht:ActualSkewLinear T) (u:E) (hu:‖u‖=1):
    S.comp T+T.comp S=(-2*inner ℝ (S u) (T u)) • LinearMap.id:=by
  have hSum:=actualLinearCommutant_skewSquare A hA ((ActualLinearCommutant A).add_mem hS hT)
    (actualSkewLinear_add hs ht) u hu
  have hS2:=actualLinearCommutant_skewSquare A hA hS hs u hu
  have hT2:=actualLinearCommutant_skewSquare A hA hT ht u hu
  ext x
  have he:=congrArg (fun L:E→ₗ[ℝ]E=>L x) hSum
  have hsx:=congrArg (fun L:E→ₗ[ℝ]E=>L x) hS2
  have htx:=congrArg (fun L:E→ₗ[ℝ]E=>L x) hT2
  change S (S x+T x)+T (S x+T x)=(-‖S u+T u‖^2) • x at he
  change S (S x)=(-‖S u‖^2) • x at hsx
  change T (T x)=(-‖T u‖^2) • x at htx
  rw [map_add,map_add,hsx,htx,norm_add_sq_real] at he
  change S (T x)+T (S x)=(-2*inner ℝ (S u) (T u)) • x
  have hr:(-(‖S u‖^2+2*inner ℝ (S u) (T u)+‖T u‖^2):ℝ) =
    (-‖S u‖^2)+(-2*inner ℝ (S u) (T u))+(-‖T u‖^2):=by ring
  rw [hr,add_smul,add_smul] at he
  rw [←add_assoc] at he
  have he2 := add_right_cancel he
  rw [add_assoc] at he2
  exact add_left_cancel he2

theorem actualLinearCommutant_skewOrthogonal_anticommute {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A:Set (E→ₗ[ℝ]E))
    (hA:ActualOrthogonalTransitiveFamily A) {S T:E→ₗ[ℝ]E}
    (hS:S∈ActualLinearCommutant A) (hT:T∈ActualLinearCommutant A)
    (hs:ActualSkewLinear S) (ht:ActualSkewLinear T) (u:E) (hu:‖u‖=1)
    (ho:inner ℝ (S u) (T u)=0):
    S.comp T=-(T.comp S):=by
  have h:=actualLinearCommutant_skewAnticommutator A hA hS hT hs ht u hu
  rw [ho,mul_zero,zero_smul] at h
  exact eq_neg_of_add_eq_zero_left h

end
end HomogeneousRanders
