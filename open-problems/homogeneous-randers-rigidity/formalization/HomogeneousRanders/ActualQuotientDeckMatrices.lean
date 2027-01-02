import HomogeneousRanders.ActualHomogeneousQuotientCW
import HomogeneousRanders.ActualNormalizedNavigationCWCentralizer

/-! Extract the genuine orthogonal deck group in normalized
navigation coordinates and apply the proved CW classification. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Topology
variable {n : ℕ}

def actualDeckMatrixSet (Γ : ActualHomeomorphGroup (RoundSphereType n)) : Set (CWMatrix n) :=
  {U | Orthogonal U ∧ ∃ g∈Γ.carrier,∀ x : RoundSphereType n,
    (g x).val=ambientAct U x.val}

theorem actualDeckMatrixSetSubgroup (Γ : ActualHomeomorphGroup (RoundSphereType n)) :
    MatrixSubgroup (actualDeckMatrixSet Γ) := by
  refine ⟨?_,fun U hU=>hU.1,?_,?_⟩
  · refine ⟨by simp [Orthogonal],Homeomorph.refl _,Γ.identity,?_⟩
    intro x
    change x.val=matrixAct (1:CWMatrix n) x.val
    exact (matrixActOne x.val).symm
  · intro U hU
    obtain ⟨hO,g,hg,hrep⟩ := hU
    refine ⟨?_,g.symm,Γ.inverse g hg,?_⟩
    · unfold Orthogonal
      rw [Matrix.transpose_transpose]
      exact ⟨hO.2,hO.1⟩
    · intro x
      have he := hrep (g.symm x)
      rw [g.apply_symm_apply] at he
      calc
        (g.symm x).val = matrixAct (1:CWMatrix n) (g.symm x).val := (matrixActOne _).symm
        _ = matrixAct U.transpose (matrixAct U (g.symm x).val) := by
          rw [←hO.1,matrixActMulActual]
        _ = ambientAct U.transpose x.val := congrArg (ambientAct U.transpose) he.symm
  · intro U hU V hV
    obtain ⟨hUO,g,hg,hgRep⟩ := hU
    obtain ⟨hVO,k,hk,hkRep⟩ := hV
    refine ⟨?_,k.trans g,Γ.product k hk g hg,?_⟩
    · unfold Orthogonal
      rw [Matrix.transpose_mul]
      constructor
      · rw [Matrix.mul_assoc,←Matrix.mul_assoc U.transpose U V,hUO.1,one_mul,hVO.1]
      · rw [Matrix.mul_assoc,←Matrix.mul_assoc V V.transpose U.transpose,hVO.2,one_mul,hUO.2]
    · intro x
      change (g (k x)).val=ambientAct (U*V) x.val
      rw [hgRep,hkRep]
      change matrixAct U (matrixAct V x.val)=matrixAct (U*V) x.val
      exact (matrixActMulActual U V x.val).symm

theorem actualDeckMatrixSetFinite (Γ : ActualHomeomorphGroup (RoundSphereType n))
    (hfin : Γ.carrier.Finite) : (actualDeckMatrixSet Γ).Finite := by
  classical
  letI : Finite Γ.carrier := hfin.to_subtype
  let f : actualDeckMatrixSet Γ→Γ.carrier := fun U =>
    ⟨Classical.choose U.property.2,(Classical.choose_spec U.property.2).1⟩
  have he (U : actualDeckMatrixSet Γ) (x : RoundSphereType n) :
      ((f U).val x).val=ambientAct U.val x.val := (Classical.choose_spec U.property.2).2 x
  have hi : Injective f := by
    intro U V h
    apply Subtype.ext
    ext i j
    let x : RoundSphereType n := ⟨localBasis j,actualCoordinateBasisSphere j⟩
    have h' : ambientAct U.val x.val=ambientAct V.val x.val := by
      calc
        ambientAct U.val x.val = ((f U).val x).val := (he U x).symm
        _ = ((f V).val x).val := congrArg (fun g : Γ.carrier => (g.val x).val) h
        _ = ambientAct V.val x.val := he V x
    have h'' := congrFun h' i
    simpa [x,localBasis,ambientAct,mul_ite] using h''
  letI : Finite (actualDeckMatrixSet Γ) := Finite.of_injective f hi
  exact Set.toFinite _

theorem actualDeckMatrixSetIsometric (Γ : ActualHomeomorphGroup (RoundSphereType n))
    (F : SphereMetric (Fin (n+1))) (hsmooth : ActualSmoothSphereAction F Γ) :
    MatrixGroupIsometric F (actualDeckMatrixSet Γ) := by
  intro U hU x v hx hv
  obtain ⟨hO,g,hg,hrep⟩ := hU
  obtain ⟨D,hD,hDrep⟩ := hsmooth g hg
  have he : ∀ z,OnSphere z→D.f z=ambientAct U z := by
    intro z hz
    exact (hDrep ⟨z,hz⟩).symm.trans (hrep ⟨z,hz⟩)
  have hm := hD x v hx hv
  rw [he x hx,actualSphereMatrixDerivative D U he x v hx hv] at hm
  exact hm

theorem actualNormalizedDeckEveryMatrix
    (hn : 2≤n) (Γ : ActualHomeomorphGroup (RoundSphereType n))
    (F : SphereMetric (Fin (n+1))) (hsmooth : ActualSmoothSphereAction F Γ)
    (A : CWMatrix n) (b : ℝ) (hA : Skew A) (hb : ConstantLength A b)
    (hb0 : 0≤b) (hb1 : b<1) (hNav : NavigationSupport F.F A)
    (g : RoundSphereType n ≃ₜ RoundSphereType n) (hg : g∈Γ.carrier) :
    ∃ U∈actualDeckMatrixSet Γ, U*A=A*U ∧
      ∀ x : RoundSphereType n,(g x).val=ambientAct U x.val := by
  obtain ⟨D,hD,hrep⟩ := hsmooth g hg
  obtain ⟨U,hO,hcomm,hUrep⟩ := (actualNavigationFullIsometryCentralizer n (by omega) F A b hA hb hb0 hb1 hNav D).mp hD
  have he : ∀ x : RoundSphereType n,(g x).val=ambientAct U x.val :=
    fun x=>(hrep x).trans (hUrep x.val x.property)
  exact ⟨U,⟨hO,g,hg,he⟩,hcomm,he⟩

theorem actualHomogeneousNormalizedQuotientMatrixCW
    (hn : 2≤n) (Γ : ActualHomeomorphGroup (RoundSphereType n))
    (hfin : Γ.carrier.Finite)
    (hfree : ∀ g∈Γ.carrier,g≠Homeomorph.refl (RoundSphereType n) → ∀ x,g x≠x)
    (F : SphereMetric (Fin (n+1))) (A : CWMatrix n) (b : ℝ)
    (hA : Skew A) (hb : ConstantLength A b) (hb0 : 0≤b) (hb1 : b<1)
    (hNav : NavigationSupport F.F A) (hH : ActualOrbitSmoothHomogeneous Γ F) :
    ∀ U∈actualDeckMatrixSet Γ,MatrixCW F U := by
  intro U hU
  obtain ⟨hO,g,hg,hrep⟩ := hU
  obtain ⟨s,hs⟩ := actualHomogeneousNormalizedQuotientEveryDeckCW hn Γ hfin hfree F A b hA hb hb0 hb1 hNav hH g hg
  refine ⟨s,?_⟩
  intro x hx
  have he := hs ⟨x,hx⟩
  unfold actualSphereForwardDistance at he
  rw [hrep] at he
  exact he

theorem actualHomogeneousNormalizedQuotientCentralizer
    (hn : 2≤n) (Γ : ActualHomeomorphGroup (RoundSphereType n))
    (hfin : Γ.carrier.Finite)
    (hfree : ∀ g∈Γ.carrier,g≠Homeomorph.refl (RoundSphereType n) → ∀ x,g x≠x)
    (F : SphereMetric (Fin (n+1))) (hsmooth : ActualSmoothSphereAction F Γ)
    (A : CWMatrix n) (b : ℝ) (hA : Skew A) (hb : ConstantLength A b)
    (hb0 : 0≤b) (hb1 : b<1) (hNav : NavigationSupport F.F A)
    (hH : ActualOrbitSmoothHomogeneous Γ F) :
    CentralizerTransitive F (actualDeckMatrixSet Γ) := by
  apply (actualNormalizedNavigationCWCentralizer n (by omega) F A b hA hb hb0 hb1 hNav
    (actualDeckMatrixSet Γ) (actualDeckMatrixSetSubgroup Γ)
    (actualDeckMatrixSetIsometric Γ F hsmooth)).mp
  exact actualHomogeneousNormalizedQuotientMatrixCW hn Γ hfin hfree F A b hA hb hb0 hb1 hNav hH

end
end HomogeneousRanders
