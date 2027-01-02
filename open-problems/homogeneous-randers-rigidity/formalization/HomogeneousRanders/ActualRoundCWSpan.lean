import HomogeneousRanders.ActualOrthogonalComplexConjugacy
import HomogeneousRanders.QuotientGoals

/-! For a round CW subgroup, pairings of two group elements
are constant on the unit sphere. The real linear span inherits
this exact property from linearity in each argument. It is
closed under matrix products and transpose. These are actual
algebraic properties of the given subgroup, not assumptions
of a real/complex/quaternionic model. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Set
variable {n : ℕ}

abbrev CWMatrix (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℝ

def cwBase (n : ℕ) : Vec (Fin (n+1)) := localBasis 0

theorem cwBaseUnit (n : ℕ) : OnSphere (cwBase n) := actualCoordinateBasisSphere _

def cwMatrixPair (U V : CWMatrix n) : ℝ :=
  dot (ambientAct U (cwBase n)) (ambientAct V (cwBase n))

def cwMatrixSpan (Γ : Set (CWMatrix n)) : Submodule ℝ (CWMatrix n) :=
  Submodule.span ℝ Γ

theorem cwMatrixActAdd (A B : CWMatrix n) (x : Vec (Fin (n+1))) :
    ambientAct (A+B) x=ambientAct A x+ambientAct B x := by
  funext i
  simp [ambientAct,add_mul,Finset.sum_add_distrib]

theorem cwMatrixActZero (x : Vec (Fin (n+1))) :
    ambientAct (0:CWMatrix n) x=0 := by
  funext i;simp [ambientAct]

theorem cwMatrixActExt (U V : CWMatrix n)
    (h : ∀ x,ambientAct U x=ambientAct V x) : U=V := by
  ext i j
  have he := congrFun (h (localBasis j)) i
  simpa [ambientAct,localBasis,mul_ite] using he

theorem cwSpanMul (Γ : Set (CWMatrix n)) (hΓ : MatrixSubgroup Γ)
    (A B : CWMatrix n) (hA : A∈cwMatrixSpan Γ) (hB : B∈cwMatrixSpan Γ) :
    A*B∈cwMatrixSpan Γ := by
  let S := cwMatrixSpan Γ
  have hRight (b : CWMatrix n) (hb : b∈Γ) : ∀ a∈S,a*b∈S := by
    let T : Submodule ℝ (CWMatrix n) :=
      { carrier:={a | a*b∈S}
        zero_mem':=by simp
        add_mem':=by intro a c ha hc;change (a+c)*b∈S;rw [add_mul];exact S.add_mem ha hc
        smul_mem':=by intro r a ha;change (r • a)*b∈S;rw [smul_mul_assoc];exact S.smul_mem _ ha }
    have hle : S≤T := Submodule.span_le.mpr (fun a ha=>Submodule.subset_span (hΓ.2.2.2 a ha b hb))
    exact fun a ha=>hle ha
  let T : Submodule ℝ (CWMatrix n) :=
    { carrier:={b | A*b∈S}
      zero_mem':=by simp
      add_mem':=by intro b c hb hc;change A*(b+c)∈S;rw [mul_add];exact S.add_mem hb hc
      smul_mem':=by intro r b hb;change A*(r • b)∈S;rw [mul_smul_comm];exact S.smul_mem _ hb }
  have hle : S≤T := Submodule.span_le.mpr (fun b hb=>hRight b hb A hA)
  exact hle hB

theorem cwSpanTranspose (Γ : Set (CWMatrix n)) (hΓ : MatrixSubgroup Γ)
    (A : CWMatrix n) (hA : A∈cwMatrixSpan Γ) : A.transpose∈cwMatrixSpan Γ := by
  let S := cwMatrixSpan Γ
  let T : Submodule ℝ (CWMatrix n) :=
    { carrier:={a | a.transpose∈S}
      zero_mem':=by simp
      add_mem':=by intro a b ha hb;change (a+b).transpose∈S;rw [Matrix.transpose_add];exact S.add_mem ha hb
      smul_mem':=by intro r a ha;change (r • a).transpose∈S;rw [Matrix.transpose_smul];exact S.smul_mem _ ha }
  have hle : S≤T := Submodule.span_le.mpr (fun a ha=>Submodule.subset_span (hΓ.2.2.1 a ha))
  exact hle hA

theorem cwSpanPairConstant (Γ : Set (CWMatrix n)) (hΓ : MatrixSubgroup Γ)
    (hCW : ∀ U∈Γ,∃ s : ℝ,∀ x,OnSphere x→dot x (ambientAct U x)=s)
    (A B : CWMatrix n) (hA : A∈cwMatrixSpan Γ) (hB : B∈cwMatrixSpan Γ) :
    ∀ x,OnSphere x→dot (ambientAct A x) (ambientAct B x)=cwMatrixPair A B := by
  let S := cwMatrixSpan Γ
  have actMul (a b : CWMatrix n) (v : Vec (Fin (n+1))) : ambientAct (a*b) v=ambientAct a (ambientAct b v) := matrixActMulActual a b v
  have actScale (r : ℝ) (a : CWMatrix n) (v : Vec (Fin (n+1))) : ambientAct (r • a) v=r • ambientAct a v := matrixActSmulActual r a v
  have hgroup (a b : CWMatrix n) (ha : a∈Γ) (hb : b∈Γ) :
      ∀ x,OnSphere x→dot (ambientAct a x) (ambientAct b x)=cwMatrixPair a b := by
    obtain ⟨c,hc⟩ := hCW (a.transpose*b) (hΓ.2.2.2 _ (hΓ.2.2.1 a ha) b hb)
    intro x hx
    unfold cwMatrixPair
    rw [navigationWindDotTranspose,←actMul,navigationWindDotTranspose,←actMul,
      hc x hx,hc (cwBase n) (cwBaseUnit n)]
  have hRight (b : CWMatrix n) (hb : b∈Γ) : ∀ a∈S,∀ x,OnSphere x→
      dot (ambientAct a x) (ambientAct b x)=cwMatrixPair a b := by
    let T : Submodule ℝ (CWMatrix n) :=
      { carrier:={a | ∀ x,OnSphere x→dot (ambientAct a x) (ambientAct b x)=cwMatrixPair a b}
        zero_mem':=by intro x hx;unfold cwMatrixPair;rw [cwMatrixActZero,cwMatrixActZero];simp [dot]
        add_mem':=by
          intro a c ha hc x hx
          unfold cwMatrixPair at *
          rw [cwMatrixActAdd,dotAddLeft,ha x hx,hc x hx,cwMatrixActAdd,dotAddLeft]
        smul_mem':=by
          intro r a ha x hx
          unfold cwMatrixPair at *
          rw [actScale,dotSmulLeft,ha x hx,actScale,dotSmulLeft] }
    have hle : S≤T := Submodule.span_le.mpr (fun a ha=>hgroup a b ha hb)
    exact fun a ha=>hle ha
  let T : Submodule ℝ (CWMatrix n) :=
    { carrier:={b | ∀ x,OnSphere x→dot (ambientAct A x) (ambientAct b x)=cwMatrixPair A b}
      zero_mem':=by intro x hx;unfold cwMatrixPair;rw [cwMatrixActZero,cwMatrixActZero];simp [dot]
      add_mem':=by
        intro b c hb hc x hx
        unfold cwMatrixPair at *
        rw [cwMatrixActAdd,dotAddRight,hb x hx,hc x hx,cwMatrixActAdd,dotAddRight]
      smul_mem':=by
        intro r b hb x hx
        unfold cwMatrixPair at *
        rw [actScale,dotSmulRight,hb x hx,actScale,dotSmulRight] }
  have hle : S≤T := Submodule.span_le.mpr (fun b hb=>hRight b hb A hA)
  exact hle hB

theorem cwSpanPairAll (Γ : Set (CWMatrix n)) (hΓ : MatrixSubgroup Γ)
    (hCW : ∀ U∈Γ,∃ s : ℝ,∀ x,OnSphere x→dot x (ambientAct U x)=s)
    (A B : CWMatrix n) (hA : A∈cwMatrixSpan Γ) (hB : B∈cwMatrixSpan Γ)
    (x : Vec (Fin (n+1))) :
    dot (ambientAct A x) (ambientAct B x)=cwMatrixPair A B*dot x x := by
  by_cases hzero : x=0
  · simp [hzero,ambientAct,dot]
  · let r := roundLength x
    let y := r⁻¹ • x
    have hr : 0<r := roundLengthPositive x hzero
    have hy : OnSphere y := normalizedRoundDirection x hzero
    have he : r • y=x := by dsimp [y];rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
    have h := cwSpanPairConstant Γ hΓ hCW A B hA hB y hy
    rw [←he,show ambientAct A (r • y)=r • ambientAct A y from (navigationWindLinear A).map_smul _ _,
      show ambientAct B (r • y)=r • ambientAct B y from (navigationWindLinear B).map_smul _ _,
      dotSmulLeft,dotSmulRight,dotSmulLeft,dotSmulRight,h,show dot y y=1 from hy]
    ring

theorem cwSpanPairSymmetricProduct (Γ : Set (CWMatrix n)) (hΓ : MatrixSubgroup Γ)
    (hCW : ∀ U∈Γ,∃ s : ℝ,∀ x,OnSphere x→dot x (ambientAct U x)=s)
    (A B : CWMatrix n) (hA : A∈cwMatrixSpan Γ) (hB : B∈cwMatrixSpan Γ) :
    A.transpose*B+B.transpose*A=(2*cwMatrixPair A B) • (1:CWMatrix n) := by
  have actMul (a b : CWMatrix n) (v : Vec (Fin (n+1))) : ambientAct (a*b) v=ambientAct a (ambientAct b v) := matrixActMulActual a b v
  have actScale (r : ℝ) (a : CWMatrix n) (v : Vec (Fin (n+1))) : ambientAct (r • a) v=r • ambientAct a v := matrixActSmulActual r a v
  have actAdd (a : CWMatrix n) (v w : Vec (Fin (n+1))) : ambientAct a (v+w)=ambientAct a v+ambientAct a w := matrixActAddActual a v w
  have actOne (v : Vec (Fin (n+1))) : ambientAct (1 : CWMatrix n) v=v := matrixActOne v
  let c := cwMatrixPair A B
  have hself := cwSpanPairAll Γ hΓ hCW A B hA hB
  have hcross (x y : Vec (Fin (n+1))) :
      dot (ambientAct A x) (ambientAct B y)+dot (ambientAct A y) (ambientAct B x)=
        2*c*dot x y := by
    have h := hself (x+y)
    rw [actAdd,actAdd,dotAddLeft,dotAddRight,dotAddRight,hself x,hself y,
      dotAddLeft,dotAddRight,dotAddRight,dotComm y x] at h
    unfold c;linarith
  apply cwMatrixActExt
  intro y
  apply pairingSeparates
  intro x
  rw [cwMatrixActAdd,dotAddRight,actMul,actMul,
    ←navigationWindDotTranspose A x (ambientAct B y),
    ←navigationWindDotTranspose B x (ambientAct A y),dotComm (ambientAct B x) (ambientAct A y),
    hcross,actScale,actOne,dotSmulRight]

theorem cwSpanPairPositive (Γ : Set (CWMatrix n)) (hΓ : MatrixSubgroup Γ)
    (hCW : ∀ U∈Γ,∃ s : ℝ,∀ x,OnSphere x→dot x (ambientAct U x)=s)
    (A : CWMatrix n) (hA : A∈cwMatrixSpan Γ) (hne : A≠0) :
    0<cwMatrixPair A A := by
  have hn : 0≤cwMatrixPair A A := roundDotSelfNonneg _
  by_contra! h
  have hc : cwMatrixPair A A=0 := le_antisymm h hn
  apply hne
  apply cwMatrixActExt
  intro x
  rw [cwMatrixActZero]
  apply roundDotSelfZero
  rw [cwSpanPairAll Γ hΓ hCW A A hA hA x,hc,zero_mul]

end
end HomogeneousRanders
