import HomogeneousRanders.ActualSphereActionAdjointMatrixExp

/-! Explicit linear Lie algebra identification of the genuine
unit quaternion group with its imaginary three coordinates.
Every imaginary left matrix is a real one-parameter direction,
and all dimensions and commutators are checked directly. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

theorem actualQuaternionImagDirection_mem (u:Vec (Fin 3)):
    actualQuaternionLeft (actualQuaternionVec (imag3 u))∈
      actualMatrixGroupDirections actualUnitQuaternionEmbedding:=by
  intro t
  let ξ:=imag3 u
  have hξ:Q4.Imaginary ξ:=rfl
  let q:ActualUnitQuaternion:=⟨qExpImaginary ξ t,qExpImaginaryNorm ξ hξ t⟩
  refine ⟨⟨actualUnitQuaternionEmbedding.φ q,⟨q,rfl⟩⟩,?_⟩
  exact (actualQuaternionLeft_exp ξ hξ t).symm

def actualQuaternionImagLieMap:Vec (Fin 3)→ₗ[ℝ]
    actualMatrixGroupDirections actualUnitQuaternionEmbedding where
  toFun u:=⟨actualQuaternionLeft (actualQuaternionVec (imag3 u)),actualQuaternionImagDirection_mem u⟩
  map_add' u v:=by
    apply Subtype.ext
    have he:actualQuaternionVec (imag3 (u+v))=actualQuaternionVec (imag3 u)+actualQuaternionVec (imag3 v):=by
      funext i
      fin_cases i <;> simp [actualQuaternionVec,imag3,Pi.add_apply]
    change actualQuaternionLeft (actualQuaternionVec (imag3 (u+v))) = actualQuaternionLeft (actualQuaternionVec (imag3 u)) + actualQuaternionLeft (actualQuaternionVec (imag3 v))
    rw [he]
    exact actualQuaternionLeftCoordinate.map_add _ _
  map_smul' r u:=by
    apply Subtype.ext
    have he:actualQuaternionVec (imag3 (r • u))=r • actualQuaternionVec (imag3 u):=by
      funext i
      fin_cases i <;> simp [actualQuaternionVec,imag3,Pi.smul_apply,smul_eq_mul]
    change actualQuaternionLeft (actualQuaternionVec (imag3 (r • u))) = r • actualQuaternionLeft (actualQuaternionVec (imag3 u))
    rw [he]
    exact actualQuaternionLeftCoordinate.map_smul _ _

theorem actualQuaternionImagLieMap_injective:Function.Injective actualQuaternionImagLieMap:=by
  intro a b h
  have he:=actualQuaternionLeft_injective (congrArg Subtype.val h)
  have hf:=congrArg stereoTail he
  have hi : ∀ w:Vec (Fin 3),stereoTail (actualQuaternionVec (imag3 w))=w := by
    intro w; funext i; fin_cases i <;> rfl
  rw [hi,hi] at hf
  exact hf

theorem actualQuaternionImagLieMap_surjective:Function.Surjective actualQuaternionImagLieMap:=by
  have he : Module.finrank ℝ (Vec (Fin 3)) = Module.finrank ℝ (actualMatrixGroupDirections actualUnitQuaternionEmbedding) := by
    rw [actualUnitQuaternionDirection_finrank]
    simp [Vec,Module.finrank_fintype_fun_eq_card]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp actualQuaternionImagLieMap_injective

def actualQuaternionImagLieEquiv:Vec (Fin 3)≃ₗ[ℝ]actualMatrixGroupDirections actualUnitQuaternionEmbedding:=
  LinearEquiv.ofBijective actualQuaternionImagLieMap
    ⟨actualQuaternionImagLieMap_injective,actualQuaternionImagLieMap_surjective⟩

theorem actualQuaternionImagLieMap_bracket (u v:Vec (Fin 3)):
    actualMatrixGroupBracket actualUnitQuaternionEmbedding
      (actualQuaternionImagLieMap u) (actualQuaternionImagLieMap v)=
      actualQuaternionImagLieMap ((2:ℝ) • su2BodyCross u v):=by
  apply Subtype.ext
  change actualQuaternionLeft (actualQuaternionVec (imag3 u))*
    actualQuaternionLeft (actualQuaternionVec (imag3 v))-
    actualQuaternionLeft (actualQuaternionVec (imag3 v))*
      actualQuaternionLeft (actualQuaternionVec (imag3 u))=
      actualQuaternionLeft (actualQuaternionVec (imag3 ((2:ℝ) • su2BodyCross u v)))
  rw [←actualQuaternionLeft_mul,←actualQuaternionLeft_mul]
  have he:actualQuaternionVec (Q4.mul (imag3 u) (imag3 v))-
      actualQuaternionVec (Q4.mul (imag3 v) (imag3 u))=
      actualQuaternionVec (imag3 ((2:ℝ) • su2BodyCross u v)):=by
    funext i
    fin_cases i <;> simp [actualQuaternionVec,imag3,Q4.mul,Q4.cross,su2BodyCross,
      imagCoordinates,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring
  rw [←he]
  exact (actualQuaternionLeftCoordinate.map_sub _ _).symm


end
end HomogeneousRanders
