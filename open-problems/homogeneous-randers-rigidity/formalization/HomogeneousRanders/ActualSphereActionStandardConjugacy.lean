import HomogeneousRanders.ActualSphereActionConjugacyTransport

/-! Actual smooth equivariance of each non-real standard
representation suffices for the manuscript standard presentation.
The finite coordinate relabeling, real-linear action and tangent
metric transport are all explicit. A classical theorem must still
supply one such equivariance for an arbitrary homogeneous action. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff BigOperators
open Set Filter Topology

def actualReindexLinearConjugate {ι κ:Type*} [Fintype ι] [Fintype κ] (e:ι≃κ)
    (U:Vec κ→L[ℝ]Vec κ):Vec ι→L[ℝ]Vec ι:=
  (actualVecReindex e).symm.toContinuousLinearMap.comp (U.comp (actualVecReindex e).toContinuousLinearMap)

def ActualReindexLinearConjugacy {ι κ:Type*} [Fintype ι] [Fintype κ]
    (F:SphereMetric ι) (D:SphereDiffeomorphism ι) (e:ι≃κ) (U:Vec κ→L[ℝ]Vec κ):Prop:=
  ∃ E:SphereDiffeomorphism ι,MetricIsometry F E ∧
    ∀ x,OnSphere x→D.f (actualReindexLinearConjugate e U x)=E.f (D.f x)

theorem actualReindexLinearConjugacy_invariant {ι κ:Type*} [Fintype ι] [Fintype κ]
    (F:SphereMetric ι) (D:SphereDiffeomorphism ι) (e:ι≃κ) (U:Vec κ→L[ℝ]Vec κ)
    (hU:∀ x,OnSphere x→OnSphere (U x)) (h:ActualReindexLinearConjugacy F D e U)
    (x v:Vec κ) (hx:OnSphere x) (hv:Tangent x v):
    (actualReindexedMetric (actualSpherePullbackMetric F D) e).F (U x) (U v)=
      (actualReindexedMetric (actualSpherePullbackMetric F D) e).F x v:=by
  let A:=actualVecReindex e
  obtain ⟨E,hE,hDE⟩:=h
  have hDot:∀ x y:Vec κ,dot (A.symm x) (A.symm y)=dot x y:=by
    intro x y
    have H:=actualVecReindexDot e (A.symm x) (A.symm y)
    rw [A.apply_symm_apply,A.apply_symm_apply] at H
    exact H.symm
  have hx':OnSphere (A.symm x):=by unfold OnSphere;rw [hDot];exact hx
  have hv':Tangent (A.symm x) (A.symm v):=by unfold Tangent;rw [hDot];exact hv
  have hU':∀ z,OnSphere z→OnSphere (actualReindexLinearConjugate e U z):=by
    intro z hz
    change dot (A.symm (U (A z))) (A.symm (U (A z)))=1
    rw [hDot]
    apply hU
    unfold OnSphere;rw [actualVecReindexDot];exact hz
  have H:=actualSphereLinearConjugacyPullbackInvariant F D E hE (actualReindexLinearConjugate e U) hU' hDE
    (A.symm x) (A.symm v) hx' hv'
  change (actualSpherePullbackMetric F D).F (A.symm (U (A (A.symm x)))) (A.symm (U (A (A.symm v))))=_
    at H
  rw [A.apply_symm_apply,A.apply_symm_apply] at H
  exact H

def actualComplexLinearAction {l:ℕ} (A:Matrix (Fin l) (Fin l) ℂ):
    Vec (CIndex l)→L[ℝ]Vec (CIndex l):=
  ({toFun:=complexMatrixAct A
    map_add':=by
      intro x y
      have he:cFromReal (x+y)=cFromReal x+cFromReal y:=by funext i;apply Complex.ext <;> rfl
      unfold complexMatrixAct
      rw [he,Matrix.mulVec_add]
      funext p;rcases p with ⟨i,j⟩;fin_cases j <;> simp [cToReal]
    map_smul':=by
      intro r x
      have he:cFromReal (r • x)=(r:ℂ) • cFromReal x:=by
        funext i;apply Complex.ext <;> simp [cFromReal,Complex.mul_re,Complex.mul_im]
      unfold complexMatrixAct
      rw [he,Matrix.mulVec_smul]
      funext p;rcases p with ⟨i,j⟩;fin_cases j <;> simp [cToReal,Complex.mul_re,Complex.mul_im]}:
      Vec (CIndex l)→ₗ[ℝ]Vec (CIndex l)).toContinuousLinearMap

def ActualQuaternionicClassicalConjugacy {n k:ℕ} (F:SphereMetric (Fin (n+1)))
    (D:SphereDiffeomorphism (Fin (n+1))) (e:Fin (n+1)≃QIndex k):Prop:=
  ∀ A:QMat k,IsSp A→ActualReindexLinearConjugacy F D e (spLinear A).toContinuousLinearMap

def ActualComplexClassicalConjugacy {n l:ℕ} (special:Bool) (F:SphereMetric (Fin (n+1)))
    (D:SphereDiffeomorphism (Fin (n+1))) (e:Fin (n+1)≃CIndex l):Prop:=
  ∀ A:Matrix (Fin l) (Fin l) ℂ,ComplexUnitaryMatrix A→(special=true→A.det=1)→
    ActualReindexLinearConjugacy F D e (actualComplexLinearAction A)

def ActualSpin9ClassicalConjugacy {n:ℕ} (F:SphereMetric (Fin (n+1)))
    (D:SphereDiffeomorphism (Fin (n+1))) (e:Fin (n+1)≃Spin9Index):Prop:=
  ∀ a b:Vec (Fin 9),dot a a=1→dot b b=1→dot a b=0→∀ t:ℝ,
    ActualReindexLinearConjugacy F D e (spin9MatrixLinear (spin9SimpleRotation a b t)).toContinuousLinearMap

theorem actualQuaternionicConjugacy_standardPresentation {n k:ℕ} (hk:1≤k) (hn:n=4*k-1)
    (F:SphereMetric (Fin (n+1))) (D:SphereDiffeomorphism (Fin (n+1)))
    (e:Fin (n+1)≃QIndex k) (h:ActualQuaternionicClassicalConjugacy F D e):
    ActualStandardSpherePresentation n (actualSpherePullbackMetric F D):=by
  apply Or.inr;apply Or.inl
  refine ⟨k,hk,hn,e,?_⟩
  intro A hA x y hx hy
  have hU:∀ x,OnSphere x→OnSphere ((spLinear A).toContinuousLinearMap x):=by
    intro x hx
    change dot (spAct A x) (spAct A x)=1
    rwa [spActPreservesDot A hA]
  exact actualReindexLinearConjugacy_invariant F D e (spLinear A).toContinuousLinearMap hU (h A hA) x y hx hy

theorem actualComplexConjugacy_standardPresentation {n l:ℕ} (hl:2≤l) (hn:n=2*l-1)
    (special:Bool) (hls:special=true→3≤l)
    (F:SphereMetric (Fin (n+1))) (D:SphereDiffeomorphism (Fin (n+1)))
    (e:Fin (n+1)≃CIndex l) (h:ActualComplexClassicalConjugacy special F D e):
    ActualStandardSpherePresentation n (actualSpherePullbackMetric F D):=by
  apply Or.inr;apply Or.inr;apply Or.inl
  refine ⟨l,hl,hn,special,hls,e,?_⟩
  intro A hA hAd x y hx hy
  have hU:∀ x,OnSphere x→OnSphere (actualComplexLinearAction A x):=by
    intro x hx
    change dot (complexMatrixAct A x) (complexMatrixAct A x)=1
    rwa [complexUnitary_real_pairing A hA]
  exact actualReindexLinearConjugacy_invariant F D e (actualComplexLinearAction A) hU (h A hA hAd) x y hx hy

theorem actualSpin9Conjugacy_standardPresentation {n:ℕ} (hn:n=15)
    (F:SphereMetric (Fin (n+1))) (D:SphereDiffeomorphism (Fin (n+1)))
    (e:Fin (n+1)≃Spin9Index) (h:ActualSpin9ClassicalConjugacy F D e):
    ActualStandardSpherePresentation n (actualSpherePullbackMetric F D):=by
  apply Or.inr;apply Or.inr;apply Or.inr
  refine ⟨hn,e,?_⟩
  intro a b ha hb hab t x y hx hy
  let U:=(spin9MatrixLinear (spin9SimpleRotation a b t)).toContinuousLinearMap
  have hG:=spin9Generated_rotation a b ha hb hab t
  have hU:∀ x,OnSphere x→OnSphere (U x):=by
    intro x hx
    change dot ((spin9SimpleRotation a b t).mulVec x) ((spin9SimpleRotation a b t).mulVec x)=1
    rwa [spin9Generated_pairing hG]
  exact actualReindexLinearConjugacy_invariant F D e U hU (h a b ha hb hab t) x y hx hy

end
end HomogeneousRanders
