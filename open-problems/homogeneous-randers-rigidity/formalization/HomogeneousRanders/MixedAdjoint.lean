import HomogeneousRanders.MixedCPositiveProof

/-!
# Actual mixed vertical map, adjoint and Gram matrix

The adjoint on the normal plane is the actual projection of x*zeta
off the unit covector p. Therefore LL* is exactly I-v vᵀ.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators

def mixedAdjoint {k : ℕ} (x p : Vec (QIndex k)) (a : Vec (Fin 3)) :
    Vec (QIndex k) :=
  tangentProjection p (rightAct x (imag3 a))

theorem momentCoordinatesAdd {k : ℕ} (x u w : Vec (QIndex k)) :
    momentCoordinates x (u+w)=momentCoordinates x u+momentCoordinates x w := by
  unfold momentCoordinates
  rw [qHermAddRealRight]
  funext i
  fin_cases i <;> simp [imagCoordinates,Q4.add]

theorem momentCoordinatesScaleRight {k : ℕ} (x u : Vec (QIndex k)) (a : ℝ) :
    momentCoordinates x (a • u)=a • momentCoordinates x u := by
  unfold momentCoordinates
  rw [qHermScaleRealRight,momentCoordinatesScale]

theorem momentCoordinatesSub {k : ℕ} (x u w : Vec (QIndex k)) :
    momentCoordinates x (u-w)=momentCoordinates x u-momentCoordinates x w := by
  rw [sub_eq_add_neg,←neg_one_smul ℝ w,momentCoordinatesAdd,momentCoordinatesScaleRight]
  simp [sub_eq_add_neg]

theorem imag3Pairing (v : Q4) (a : Vec (Fin 3)) :
    Q4.ip v (imag3 a)=dot (imagCoordinates v) a := by
  simp [Q4.ip,imag3,imagCoordinates,dot,Fin.sum_univ_succ,add_assoc]

theorem mixedMomentPairing {k : ℕ} (x Z : Vec (QIndex k)) (a : Vec (Fin 3)) :
    dot Z (rightAct x (imag3 a))=dot (momentCoordinates x Z) a := by
  rw [←qMomentPairingActual,imag3Pairing]
  rfl

theorem mixedAdjointTangent {k : ℕ} (x p : Vec (QIndex k)) (a : Vec (Fin 3))
    (hp : Tangent x p) (hpp : dot p p=1) :
    Tangent x (mixedAdjoint x p a) := by
  unfold mixedAdjoint
  rw [normalProjectionFormula _ _ hpp]
  change dot x (rightAct x (imag3 a)-dot p (rightAct x (imag3 a)) • p)=0
  rw [dotSubRight,dotSmulRight,show dot x p=0 from hp,mul_zero,sub_zero]
  exact qWindTangent x (imag3 a) (imag3Imaginary a)

theorem mixedAdjointNormal {k : ℕ} (x p : Vec (QIndex k)) (a : Vec (Fin 3))
    (hpp : dot p p=1) : dot p (mixedAdjoint x p a)=0 :=
  normalProjectionNormal _ _ hpp

theorem mixedAdjointPairing {k : ℕ} (x p Z : Vec (QIndex k))
    (a : Vec (Fin 3)) (hpp : dot p p=1) (hZp : dot p Z=0) :
    dot Z (mixedAdjoint x p a)=dot (momentCoordinates x Z) a := by
  rw [dotSwapActual Z (mixedAdjoint x p a)]
  unfold mixedAdjoint
  rw [normalProjectionPairing p _ Z hpp hZp,dotSwapActual (rightAct x (imag3 a)) Z,
    mixedMomentPairing]

theorem momentOfRightAction {k : ℕ} (x : Vec (QIndex k)) (a : Vec (Fin 3))
    (hx : OnSphere x) :
    momentCoordinates x (rightAct x (imag3 a))=a := by
  unfold momentCoordinates
  rw [qHermRightActionActual,qHermUnitFromSphere _ hx,Q4.oneMul]
  funext i
  fin_cases i <;> simp [imagCoordinates,imag3]

theorem mixedMatrixMAct (v a : Vec (Fin 3)) :
    matrixAct (mixedM v) a=a-dot v a • v := by
  funext i
  unfold matrixAct mixedM dot
  simp only [Matrix.of_apply,Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  have hId : ∑ j : Fin 3, (1 : Matrix (Fin 3) (Fin 3) ℝ) i j*a j=a i := by
    classical
    simp [Matrix.one_apply]
  rw [hId,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem actualMixedGramLLt {k : ℕ} (x p : Vec (QIndex k)) (a : Vec (Fin 3))
    (hx : OnSphere x) (hpp : dot p p=1) :
    momentCoordinates x (mixedAdjoint x p a)=
      matrixAct (mixedM (momentCoordinates x p)) a := by
  unfold mixedAdjoint
  rw [normalProjectionFormula _ _ hpp,momentCoordinatesSub,momentCoordinatesScaleRight,
    momentOfRightAction x a hx,mixedMomentPairing,mixedMatrixMAct]

end
end HomogeneousRanders
