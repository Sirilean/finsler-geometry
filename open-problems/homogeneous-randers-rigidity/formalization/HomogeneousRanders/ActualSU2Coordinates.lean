import HomogeneousRanders.ActualQuaternionicHigherRank

/-! Exact rank-one quaternion coordinates and true Sp(1) left
translations. These are concrete representations of S³, not
a stipulated Lie algebra model. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

def getQ1 (x : Vec (QIndex 1)) : Q4 := fromReal x 0
def putQ1 (a : Q4) : Vec (QIndex 1) := toReal (fun _ : Fin 1 => a)

theorem putGetQ1 (x : Vec (QIndex 1)) : putQ1 (getQ1 x)=x := by
  unfold putQ1 getQ1
  have h : (fun _ : Fin 1 => fromReal x 0)=fromReal x := by
    funext i
    fin_cases i
    rfl
  rw [h,realQuaternionRoundTrip]

theorem getPutQ1 (a : Q4) : getQ1 (putQ1 a)=a := by
  unfold getQ1 putQ1
  rw [quaternionRealRoundTrip]

theorem getQ1Pairing (x y : Vec (QIndex 1)) :
    dot x y=Q4.ip (getQ1 x) (getQ1 y) := by
  rw [realQuaternionPairing]
  simp [getQ1]

theorem getQ1Norm (x : Vec (QIndex 1)) : Q4.sqNorm (getQ1 x)=dot x x :=
  (getQ1Pairing x x).symm

theorem getQ1Base : getQ1 (baseX (by decide : 1≤1))=Q4.one := by
  unfold getQ1
  rw [qBasisX]
  rfl

theorem getQ1RightAction (x : Vec (QIndex 1)) (a : Q4) :
    getQ1 (rightAct x a)=Q4.mul (getQ1 x) a := by
  unfold getQ1 rightAct
  rw [quaternionRealRoundTrip]

def su2LeftMatrix (a : Q4) : QMat 1 := fun _ _ => a

theorem su2LeftMatrixSp (a : Q4) (ha : Q4.sqNorm a=1) : IsSp (su2LeftMatrix a) := by
  intro x y
  have h : ∀ i : Fin 1, qAct (su2LeftMatrix a) x i=Q4.mul a (x 0) := by
    intro i
    unfold qAct qSum su2LeftMatrix
    apply Q4.extCoordinates <;> simp
  have h' : ∀ i : Fin 1, qAct (su2LeftMatrix a) y i=Q4.mul a (y 0) := by
    intro i
    unfold qAct qSum su2LeftMatrix
    apply Q4.extCoordinates <;> simp
  unfold qHerm qSum
  simp only [h,h',Fin.sum_univ_one]
  rw [Q4.conjMul, Q4.mulAssoc,←Q4.mulAssoc (Q4.conj a) a,
    Q4.conjMulSelf,ha]
  have he : Q4.scale 1 Q4.one=Q4.one := by apply Q4.extCoordinates <;> simp [Q4.scale,Q4.one]
  rw [he,Q4.oneMul]

theorem getQ1LeftAction (a : Q4) (x : Vec (QIndex 1)) :
    getQ1 (spAct (su2LeftMatrix a) x)=Q4.mul a (getQ1 x) := by
  unfold getQ1 spAct
  rw [quaternionRealRoundTrip]
  unfold qAct qSum su2LeftMatrix
  apply Q4.extCoordinates <;> simp

theorem su2LeftKillingFieldActual (x : Vec (QIndex 1)) (ξ : Q4) :
    getQ1 (qIsotropyField (fromReal (baseX (by decide : 1≤1))) ξ x)=
      Q4.mul ξ (getQ1 x) := by
  unfold getQ1 qIsotropyField
  rw [quaternionRealRoundTrip]
  unfold qRight qHerm qSum
  simp only [qBasisX,Fin.sum_univ_one]
  have h : Q4.conj Q4.one=Q4.one := by
    apply Q4.extCoordinates <;> simp [Q4.conj,Q4.one]
  simp [h,Q4.oneMul]

theorem su2LeftKillingSpatialMomentumPairing (x p : Vec (QIndex 1)) (ξ : Q4) :
    dot p (qIsotropyField (fromReal (baseX (by decide : 1≤1))) ξ x)=
      Q4.ip (Q4.mul (getQ1 p) (Q4.conj (getQ1 x))) ξ := by
  rw [getQ1Pairing,su2LeftKillingFieldActual]
  simp [Q4.ip,Q4.mul,Q4.conj]
  ring

theorem su2BodySupportActual (F : SphereMetric (QIndex 1)) (hF : SpInvariant F)
    (x p : Vec (QIndex 1)) (hx : OnSphere x) (hp : Tangent x p) :
    support F.F x p=bodySupport F
      (imagCoordinates (Q4.mul (Q4.conj (getQ1 x)) (getQ1 p))) := by
  let b := baseX (by decide : 1≤1)
  let a := getQ1 x
  let A := su2LeftMatrix (Q4.conj a)
  have ha : Q4.sqNorm a=1 := by rw [getQ1Norm]; exact hx
  have hA : IsSp A := su2LeftMatrixSp _ (by rwa [Q4.sqNormConj])
  have hbase : spAct A x=b := by
    apply (Function.LeftInverse.injective putGetQ1)
    rw [getQ1LeftAction,getQ1Base,Q4.conjMulSelf,ha]
    apply Q4.extCoordinates <;> simp [Q4.scale,Q4.one]
  let V := Q4.mul (Q4.conj a) (getQ1 p)
  have hV : Q4.Imaginary V := by
    change (Q4.mul (Q4.conj a) (getQ1 p)).r=0
    have hh : Q4.ip (getQ1 x) (getQ1 p)=0 := by
      rw [←getQ1Pairing]
      exact hp
    simpa [a,Q4.mul,Q4.conj,Q4.ip] using hh
  have hP : spAct A p=rightAct b (imag3 (imagCoordinates V)) := by
    apply (Function.LeftInverse.injective putGetQ1)
    rw [getQ1LeftAction,getQ1RightAction,getQ1Base,Q4.oneMul,imagCoordinatesInverse V hV]
  have hs := actualSpSupportInvariant F hF A hA x p hx
  rw [hbase,hP] at hs
  exact hs.symm

end
end HomogeneousRanders
