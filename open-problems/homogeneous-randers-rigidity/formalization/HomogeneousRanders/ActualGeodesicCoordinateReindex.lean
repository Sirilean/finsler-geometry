import HomogeneousRanders.ActualChartCoordinateReindex

/-! The original UnitGeodesic and NormalJacobi predicates are
unchanged by orthogonal coordinate relabeling. Every chart is
transported with the same local q, j and literally equal chart
energy. This connects the Fin-index sphere topology to the
quaternionic product-index original manuscript. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology Set

theorem actualDerivPostCLE {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : E≃L[ℝ]G) (f : ℝ→E) (t : ℝ) :
    deriv (A ∘ f) t=A (deriv f t) := by
  unfold deriv
  rw [actualFderivPostCLE A f t]
  rfl

theorem actualReindexedMetricInverse {ι κ : Type*} [Fintype ι] [Fintype κ]
    (F : SphereMetric ι) (e : ι≃κ) :
    actualReindexedMetric (actualReindexedMetric F e) e.symm=F := by
  have he : (actualReindexedMetric (actualReindexedMetric F e) e.symm).F=F.F := by
    funext x y
    change F.F ((actualVecReindex e).symm ((actualVecReindex e.symm).symm x))
      ((actualVecReindex e).symm ((actualVecReindex e.symm).symm y))=_
    rw [actualVecReindexSymm,ContinuousLinearEquiv.symm_symm,
      ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]
  have ext (G H : SphereMetric ι) (eq : G.F = H.F) : G = H := by
    cases G; cases H; simp only at eq; cases eq; rfl
  exact ext _ _ he

theorem actualReindexUnitGeodesic {ι κ : Type*} [Fintype ι] [Fintype κ] {n : ℕ}
    (F : SphereMetric ι) (e : ι≃κ) (γ : ℝ→Vec ι) (hγ : UnitGeodesic n F γ) :
    UnitGeodesic n (actualReindexedMetric F e) (actualVecReindex e ∘ γ) := by
  let A := actualVecReindex e
  let δ := A ∘ γ
  refine ⟨A.contDiff.comp hγ.1,?_,?_⟩
  · intro t
    have hD := actualDerivPostCLE A γ t
    change OnSphere (A (γ t)) ∧ Tangent (A (γ t)) (deriv δ t) ∧ _
    rw [hD]
    refine ⟨?_,?_,?_⟩
    · unfold OnSphere;rw [actualVecReindexDot];exact (hγ.2.1 t).1
    · unfold Tangent;rw [actualVecReindexDot];exact (hγ.2.1 t).2.1
    · change F.F (A.symm (A (γ t))) (A.symm (A (deriv γ t)))=1
      rw [A.symm_apply_apply,A.symm_apply_apply]
      exact (hγ.2.1 t).2.2
  · intro D t ht
    let C := actualReindexChart e.symm D
    have hc : γ t∈C.X '' C.U := by
      obtain ⟨q,hq,hqx⟩ := ht
      refine ⟨q,hq,?_⟩
      change actualVecReindex e.symm (D.X q)=γ t
      rw [hqx,actualVecReindexSymm]
      exact A.symm_apply_apply _
    have h := hγ.2.2 C t hc
    have he : (fun r=>C.Y (γ r))=(fun r=>D.Y (δ r)) := by
      funext r
      change D.Y ((actualVecReindex e.symm).symm (γ r))=D.Y (A (γ r))
      rw [actualVecReindexSymm,ContinuousLinearEquiv.symm_symm]
    rw [he] at h
    change deriv (deriv (fun r=>D.Y (δ r))) t=
      (-2:ℝ) • spray (chartEnergy F C) (D.Y (δ t)) (deriv (fun r=>D.Y (δ r)) t) at h
    rw [actualReindexChartEnergyBack F e D] at h
    exact h

theorem actualReindexNormalJacobi {ι κ : Type*} [Fintype ι] [Fintype κ] {n : ℕ}
    (F : SphereMetric ι) (e : ι≃κ) (γ J : ℝ→Vec ι)
    (hγ : UnitGeodesic n F γ) (hJ : NormalJacobi n F γ J) :
    NormalJacobi n (actualReindexedMetric F e) (actualVecReindex e ∘ γ) (actualVecReindex e ∘ J) := by
  let A := actualVecReindex e
  let δ := A ∘ γ
  let K := A ∘ J
  refine ⟨A.contDiff.comp hJ.1,?_,?_⟩
  · intro t
    have hD := actualDerivPostCLE A γ t
    change Tangent (A (γ t)) (A (J t)) ∧ _
    refine ⟨?_,?_⟩
    · unfold Tangent;rw [actualVecReindexDot];exact (hJ.2.1 t).1
    · change fibreHessian (fun a b=>F.F (A.symm a) (A.symm b)) (A (γ t)) (deriv δ t)
        (deriv δ t) (A (J t))=0
      rw [hD]
      have hx : OnSphere (A.symm (A (γ t))) := by rw [A.symm_apply_apply];exact (hγ.2.1 t).1
      have hy : Tangent (A.symm (A (γ t))) (A.symm (A (deriv γ t))) := by
        rw [A.symm_apply_apply,A.symm_apply_apply];exact (hγ.2.1 t).2.1
      have hv : A (deriv γ t)≠0 := by
        intro h
        have hn : deriv γ t=0 := A.injective (by simpa using h)
        have he := (hγ.2.1 t).2.2
        rw [hn,F.zero _ (hγ.2.1 t).1] at he
        norm_num at he
      rw [actualReindexFibreHessian F e _ _ _ _ hx hy hv,
        A.symm_apply_apply,A.symm_apply_apply,A.symm_apply_apply]
      exact (hJ.2.1 t).2
  · intro D t ht
    let C := actualReindexChart e.symm D
    have hc : γ t∈C.X '' C.U := by
      obtain ⟨q,hq,hqx⟩ := ht
      refine ⟨q,hq,?_⟩
      change actualVecReindex e.symm (D.X q)=γ t
      rw [hqx,actualVecReindexSymm]
      exact A.symm_apply_apply _
    have h := hJ.2.2 C t hc
    have heq : (fun r=>C.Y (γ r))=(fun r=>D.Y (δ r)) := by
      funext r
      change D.Y ((actualVecReindex e.symm).symm (γ r))=D.Y (A (γ r))
      rw [actualVecReindexSymm,ContinuousLinearEquiv.symm_symm]
    have hej : (fun r=>fderiv ℝ C.Y (γ r) (J r))=
        (fun r=>fderiv ℝ D.Y (δ r) (K r)) := by
      funext r
      change fderiv ℝ (D.Y ∘ (actualVecReindex e.symm).symm) (γ r) (J r)=_
      rw [actualVecReindexSymm,ContinuousLinearEquiv.symm_symm,actualFderivPreCLE]
      rfl
    dsimp only at h
    rw [heq,hej] at h
    have eq1 : C.Y (γ t)=D.Y (δ t) := congrFun heq t
    have eq2 : fderiv ℝ C.Y (γ t) (J t)=fderiv ℝ D.Y (δ t) (K t) := congrFun hej t
    rw [eq1,eq2] at h
    change _=(-2:ℝ) •
      (fderiv ℝ (fun p=>spray (chartEnergy F C) p (deriv (fun r=>D.Y (δ r)) t)) (D.Y (δ t))
          (fderiv ℝ D.Y (δ t) (K t))+
       fderiv ℝ (spray (chartEnergy F C) (D.Y (δ t))) (deriv (fun r=>D.Y (δ r)) t)
          (deriv (fun r=>fderiv ℝ D.Y (δ r) (K r)) t)) at h
    unfold C at h
    rw [actualReindexChartEnergyBack F e D] at h
    exact h

theorem actualReindexConjugate {ι κ : Type*} [Fintype ι] [Fintype κ] {n : ℕ}
    (F : SphereMetric ι) (e : ι≃κ) (γ : ℝ→Vec ι)
    (hγ : UnitGeodesic n F γ) (T : ℝ) :
    ConjugateAt n F γ T →
      ConjugateAt n (actualReindexedMetric F e) (actualVecReindex e ∘ γ) T := by
  rintro ⟨J,hJ,hJ0,hJT,hJd⟩
  let A := actualVecReindex e
  refine ⟨A ∘ J,actualReindexNormalJacobi F e γ J hγ hJ,?_,?_,?_⟩
  · simp [hJ0]
  · simp [hJT]
  · rw [actualDerivPostCLE]
    exact fun h=>hJd (A.injective (by simpa using h))

theorem actualReindexConjugateIff {ι κ : Type*} [Fintype ι] [Fintype κ] {n : ℕ}
    (F : SphereMetric ι) (e : ι≃κ) (γ : ℝ→Vec ι)
    (hγ : UnitGeodesic n F γ) (T : ℝ) :
    ConjugateAt n F γ T ↔ ConjugateAt n (actualReindexedMetric F e) (actualVecReindex e ∘ γ) T := by
  constructor
  · exact actualReindexConjugate F e γ hγ T
  · intro h
    have hh := actualReindexConjugate (actualReindexedMetric F e) e.symm _
      (actualReindexUnitGeodesic F e γ hγ) T h
    rw [actualReindexedMetricInverse,actualVecReindexSymm] at hh
    have he : (actualVecReindex e).symm ∘ (actualVecReindex e ∘ γ)=γ := by funext t;simp
    rwa [he] at hh

theorem actualReindexFirstConjugateIff {ι κ : Type*} [Fintype ι] [Fintype κ] {n : ℕ}
    (F : SphereMetric ι) (e : ι≃κ) (γ : ℝ→Vec ι)
    (hγ : UnitGeodesic n F γ) (T : ℝ) :
    FirstConjugateAt n F γ T ↔ FirstConjugateAt n (actualReindexedMetric F e) (actualVecReindex e ∘ γ) T := by
  unfold FirstConjugateAt
  simp only [←actualReindexConjugateIff F e γ hγ]

end
end HomogeneousRanders
