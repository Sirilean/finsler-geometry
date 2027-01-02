import HomogeneousRanders.QuaternionicConclusionLink
import HomogeneousRanders.QuaternionicTransitive

/-!
# Actual mixed support extracted from a fixed quaternionic chart

The normalized representative at a fixed basepoint is constructed
from the vertical moment coefficient and a genuine orthogonal
horizontal direction. Actual Sp(k) isotropy transitivity then proves
the support depends on that coefficient, rather than postulating phi.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators

def imagCoordinates (v : Q4) : Vec (Fin 3) :=
  fun i => if i.val=0 then v.i else if i.val=1 then v.j else v.k

theorem imagCoordinatesInverse (v : Q4) (hv : Q4.Imaginary v) :
    imag3 (imagCoordinates v)=v := by
  apply Q4.extCoordinates <;> simp [imag3,imagCoordinates,show v.r=0 from hv]

theorem imagCoordinatesNorm (v : Q4) (hv : Q4.Imaginary v) :
    dot (imagCoordinates v) (imagCoordinates v)=Q4.sqNorm v := by
  simp [dot,imagCoordinates,Q4.sqNorm,Q4.ip,show v.r=0 from hv,Fin.sum_univ_succ,add_assoc]

theorem qHermRealPart {k : ℕ} (x y : Vec (QIndex k)) :
    (qHerm (fromReal x) (fromReal y)).r=dot x y := by
  simpa only [realQuaternionRoundTrip] using
    (realHermitianDot (fromReal x) (fromReal y)).symm

theorem qMomentImaginary {k : ℕ} (x n : Vec (QIndex k)) (h : Tangent x n) :
    Q4.Imaginary (qHerm (fromReal x) (fromReal n)) := by
  change (qHerm (fromReal x) (fromReal n)).r=0
  rw [qHermRealPart]
  exact h

theorem qBasisX {k : ℕ} (hk : 1≤k) :
    fromReal (baseX hk)=fun i => if i.val=0 then Q4.one else Q4.zero := by
  funext i
  by_cases hi : i.val=0
  · apply Q4.extCoordinates <;> simp [fromReal,baseX,hi,Q4.one]
  · apply Q4.extCoordinates <;> simp [fromReal,baseX,hi,Q4.zero]

theorem qBasisE {k : ℕ} (hk : 2≤k) :
    fromReal (baseE hk)=fun i => if i.val=1 then Q4.one else Q4.zero := by
  funext i
  by_cases hi : i.val=1
  · apply Q4.extCoordinates <;> simp [fromReal,baseE,hi,Q4.one]
  · apply Q4.extCoordinates <;> simp [fromReal,baseE,hi,Q4.zero]

theorem qBasisEUnit {k : ℕ} (hk : 2≤k) :
    OnSphere (baseE hk) := by
  classical
  let i : Fin k := ⟨1,by omega⟩
  let j : Fin 4 := 0
  have he : baseE hk=fun a => if a=(i,j) then (1:ℝ) else 0 := by
    funext a
    rcases a with ⟨u,v⟩
    have h1 : u.val=1 ↔ u=i := by
      constructor
      · intro h; exact Fin.ext h
      · intro h; rw [h]
    have h2 : v.val=0 ↔ v=j := by
      constructor
      · intro h; exact Fin.ext h
      · intro h; rw [h]; rfl
    simp [baseE,h1,h2,Prod.mk.injEq]
  unfold OnSphere dot
  rw [he]
  simp [mul_ite]

theorem qBasisOrthogonal {k : ℕ} (hk : 2≤k) :
    qHerm (fromReal (baseX (by omega : 1≤k))) (fromReal (baseE hk))=Q4.zero := by
  rw [qBasisX,qBasisE]
  have he : (fun i : Fin k => Q4.mul
      (Q4.conj (if i.val=0 then Q4.one else Q4.zero))
      (if i.val=1 then Q4.one else Q4.zero)) = fun _ => Q4.zero := by
    funext i
    by_cases h0 : i.val=0
    · simp [h0,Q4.conj,Q4.mul,Q4.one,Q4.zero]
    · by_cases h1 : i.val=1 <;> simp [h0,h1,Q4.conj,Q4.mul,Q4.one,Q4.zero]
  unfold qHerm
  rw [he]
  apply Q4.extCoordinates <;> simp [qSum,Q4.zero]

theorem qHermRightActionActual {k : ℕ} (x y : Vec (QIndex k)) (a : Q4) :
    qHerm (fromReal x) (fromReal (rightAct y a))=
      Q4.mul (qHerm (fromReal x) (fromReal y)) a := by
  unfold rightAct
  rw [quaternionRealRoundTrip]
  exact qHermRightScalar (fromReal x) (fromReal y) a

theorem qHermLeftRightActionActual {k : ℕ} (x y : Vec (QIndex k)) (a : Q4) :
    qHerm (fromReal (rightAct x a)) (fromReal y)=
      Q4.mul (Q4.conj a) (qHerm (fromReal x) (fromReal y)) := by
  unfold rightAct
  rw [quaternionRealRoundTrip]
  exact qHermLeftScalar (fromReal x) (fromReal y) a

theorem qHermAddRealRight {k : ℕ} (x y z : Vec (QIndex k)) :
    qHerm (fromReal x) (fromReal (y+z))=
      Q4.add (qHerm (fromReal x) (fromReal y)) (qHerm (fromReal x) (fromReal z)) := by
  rw [fromRealAdd]
  exact qHermAddRight (fromReal x) (fromReal y) (fromReal z)

theorem qHermScaleRealRight {k : ℕ} (x y : Vec (QIndex k)) (a : ℝ) :
    qHerm (fromReal x) (fromReal (a • y))=
      Q4.scale a (qHerm (fromReal x) (fromReal y)) := by
  rw [fromRealScale]
  unfold qHerm
  have he : (fun i : Fin k => Q4.mul (Q4.conj (fromReal x i))
      ((qVecScale a (fromReal y)) i)) =
      qVecScale a (fun i => Q4.mul (Q4.conj (fromReal x i)) (fromReal y i)) := by
    funext i
    apply Q4.extCoordinates <;> simp [qVecScale,Q4.mul,Q4.scale] <;> ring
  rw [he,qSumScale]

def mixedRepresentative {k : ℕ} (hk : 2≤k) (v : Q4) : Vec (QIndex k) :=
  rightAct (baseX (by omega : 1≤k)) v+
    Real.sqrt (1-Q4.sqNorm v) • baseE hk

theorem mixedRepresentativeMoment {k : ℕ} (hk : 2≤k) (v : Q4) :
    qHerm (fromReal (baseX (by omega : 1≤k))) (fromReal (mixedRepresentative hk v))=v := by
  have hx := quaternionicBaseXUnit (by omega : 1≤k)
  unfold mixedRepresentative
  rw [qHermAddRealRight,qHermRightActionActual,qHermUnitFromSphere _ hx,
    qHermScaleRealRight,qBasisOrthogonal hk,Q4.oneMul]
  apply Q4.extCoordinates <;> simp [Q4.add,Q4.scale,Q4.zero]

theorem mixedRepresentativeUnit {k : ℕ} (hk : 2≤k) (v : Q4)
    (hv : Q4.sqNorm v≤1) :
    dot (mixedRepresentative hk v) (mixedRepresentative hk v)=1 := by
  let x := baseX (by omega : 1≤k)
  let e := baseE hk
  let a := Real.sqrt (1-Q4.sqNorm v)
  have hx : dot x x=1 := quaternionicBaseXUnit _
  have he : dot e e=1 := qBasisEUnit hk
  have hxe : dot (rightAct x v) e=0 := by
    rw [←qHermRealPart,qHermLeftRightActionActual]
    change (Q4.mul (Q4.conj v) (qHerm (fromReal (baseX _)) (fromReal (baseE hk)))).r=0
    rw [qBasisOrthogonal hk]
    simp [Q4.mul,Q4.zero]
  have hsq : a^2=1-Q4.sqNorm v := Real.sq_sqrt (sub_nonneg.mpr hv)
  change dot (rightAct x v+a • e) (rightAct x v+a • e)=1
  rw [dotAddLeft,dotAddRight,dotAddRight,dotSmulLeft,dotSmulLeft,
    dotSmulRight,dotSmulRight,realRightActionNorm,hx,one_mul,
    hxe,dotSwapActual e (rightAct x v),hxe,he]
  nlinarith

/-- At the fixed basepoint the actual support is precisely phi of
the vertical moment coordinates. This derives the invariant
representation in the paper instead of assuming it. -/
theorem supportAtBaseFromMoment {k : ℕ} (hk : 2≤k)
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F) (n : Vec (QIndex k))
    (hn : Tangent (baseX (by omega : 1≤k)) n) (hnn : dot n n=1)
    (hbound : Q4.sqNorm (qHerm (fromReal (baseX (by omega : 1≤k))) (fromReal n))≤1) :
    support F.F (baseX (by omega : 1≤k)) n =
      phiFromSupport hk F (imagCoordinates (qHerm
        (fromReal (baseX (by omega : 1≤k))) (fromReal n))) := by
  let x := baseX (by omega : 1≤k)
  let v := qHerm (fromReal x) (fromReal n)
  have hv := qMomentImaginary x n hn
  let m := mixedRepresentative hk v
  have hmm := mixedRepresentativeUnit hk v hbound
  have hc := mixedRepresentativeMoment hk v
  have hm : Tangent x m := by
    change dot x m=0
    rw [←qHermRealPart]
    change (qHerm (fromReal (baseX _)) (fromReal (mixedRepresentative hk v))).r=0
    rw [mixedRepresentativeMoment hk v]
    exact hv
  have he := supportSameVertical hk F hF x n m (quaternionicBaseXUnit _) hn hm hnn hmm hc.symm
  unfold phiFromSupport
  rw [imagCoordinatesInverse v hv,imagCoordinatesNorm v hv]
  exact he

/-- The actual vertical moment is bounded by one, by the norm of
the explicit orthogonal residual n-xv. -/
theorem unitMomentBound {k : ℕ} (x n : Vec (QIndex k))
    (hx : OnSphere x) (hnn : dot n n=1) :
    Q4.sqNorm (qHerm (fromReal x) (fromReal n))≤1 := by
  let v := qHerm (fromReal x) (fromReal n)
  have hp : dot n (rightAct x v)=Q4.sqNorm v :=
    (qMomentPairingActual x n v).symm
  have hnorm : dot (rightAct x v) (rightAct x v)=Q4.sqNorm v := by
    rw [realRightActionNorm,show dot x x=1 from hx,one_mul]
  have h := roundDotSelfNonneg (n-rightAct x v)
  rw [dotSubLeft,dotSubRight,dotSubRight,hnn,hp,
    dotSwapActual (rightAct x v) n,hp,hnorm] at h
  linarith

/-- The true support on any round-unit tangent covector is given by
the fixed-basepoint phi. The group transformation is constructed and
its original Hermitian invariant is used exactly. -/
theorem actualUnitSupportOrbitFormula {k : ℕ} (hk : 2≤k)
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (x n : Vec (QIndex k)) (hx : OnSphere x) (hn : Tangent x n)
    (hnn : dot n n=1) :
    support F.F x n = phiFromSupport hk F
      (imagCoordinates (qHerm (fromReal x) (fromReal n))) := by
  let b := baseX (by omega : 1≤k)
  have hb : OnSphere b := quaternionicBaseXUnit _
  obtain ⟨A,hA,hAx⟩ := spRoundTransitive x b hx hb
  let m := spAct A n
  have hm : Tangent b m := by
    change Tangent b (spAct A n)
    rw [←hAx]
    exact spActPreservesTangent A hA x n hn
  have hmm : dot m m=1 := by
    change dot (spAct A n) (spAct A n)=1
    rw [spActPreservesDot A hA]
    exact hnn
  have hc : qHerm (fromReal b) (fromReal m)=qHerm (fromReal x) (fromReal n) := by
    rw [←hAx]
    change qHerm (fromReal (spAct A x)) (fromReal (spAct A n))=_
    unfold spAct
    rw [quaternionRealRoundTrip,quaternionRealRoundTrip]
    exact hA _ _
  have hs := actualSpSupportInvariant F hF A hA x n hx
  rw [hAx] at hs
  have hbase := supportAtBaseFromMoment hk F hF m hm hmm (unitMomentBound b m hb hmm)
  change support F.F b m=_ at hbase
  rw [hc] at hbase
  exact hs.symm.trans hbase

/-- Final true link from an affine formula of the actual phi on its
whole closed unit ball to the original all-direction theorem. It
retains the exact form of the remaining curvature-driven assertion. -/
theorem quaternionicConclusionFromPhiFormula {k : ℕ} (hk : 2≤k)
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F) (w : Q4)
    (hw : Q4.Imaginary w)
    (hphi : ∀ v : Q4, Q4.Imaginary v → Q4.sqNorm v≤1 →
      phiFromSupport hk F (imagCoordinates v)=1+Q4.ip v w) :
    QuaternionicConclusion F := by
  apply quaternionicConclusionFromUnitFormula (by omega : 1≤k) F w hw
  intro x n hx hn hnn
  rw [actualUnitSupportOrbitFormula hk F hF x n hx hn hnn,
    hphi _ (qMomentImaginary x n hn) (unitMomentBound x n hx hnn),
    qMomentPairingActual]

/-- The actual Hamiltonian support in mixed ambient coordinates,
H=R phi(V/R), derived from unit orbit invariance and homogeneity. -/
theorem actualMixedSupportGeneral {k : ℕ} (hk : 2≤k)
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (x p : Vec (QIndex k)) (hx : OnSphere x) (hp : Tangent x p)
    (hpn : p≠0) :
    support F.F x p=roundLength p*phiFromSupport hk F
      (imagCoordinates (Q4.scale (roundLength p)⁻¹
        (qHerm (fromReal x) (fromReal p)))) := by
  let R := roundLength p
  let n := R⁻¹ • p
  have hR : 0<R := roundLengthPositive p hpn
  have hn : Tangent x n := tangentScaled x p _ hp
  have hnn : dot n n=1 := normalizedRoundDirection p hpn
  have hne : n≠0 := smul_ne_zero (inv_ne_zero (ne_of_gt hR)) hpn
  have hm := supportHomogeneousPositive F x n R hR hx hn hne
  have he : R • n=p := by unfold n; rw [smul_smul,mul_inv_cancel₀ (ne_of_gt hR),one_smul]
  rw [he,actualUnitSupportOrbitFormula hk F hF x n hx hn hnn] at hm
  unfold n at hm
  rw [qHermScaleRealRight] at hm
  exact hm

end
end HomogeneousRanders
