import HomogeneousRanders.ActualFixedTimeCommonEndpoint
import HomogeneousRanders.ActualConjugateMetricTimeScale

/-! Orthogonal coordinate relabeling, not a geometric assumption.
The topology, norm, tangent condition, actual Hessian and chart
energy are transported by the exact finite-index equivalence.
The derivative identities hold everywhere, including outside a
chart's smooth patch, by the invertibility of the linear map. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff BigOperators
open Filter Topology Set

def actualVecReindex {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι≃κ) :
    Vec ι≃L[ℝ]Vec κ :=
  ({ toFun:=fun v j=>v (e.symm j)
     invFun:=fun w i=>w (e i)
     left_inv:=by intro v;funext i;simp
     right_inv:=by intro w;funext j;simp
     map_add':=by intro v w;rfl
     map_smul':=by intro r v;rfl } : Vec ι≃ₗ[ℝ]Vec κ).toContinuousLinearEquiv

theorem actualVecReindexDot {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι≃κ) (x y : Vec ι) :
    dot (actualVecReindex e x) (actualVecReindex e y)=dot x y := by
  unfold dot
  exact Fintype.sum_equiv e.symm _ _ (fun j=>rfl)

theorem actualVecReindexProjection {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι≃κ) (x y : Vec ι) :
    tangentProjection (actualVecReindex e x) (actualVecReindex e y)=
      actualVecReindex e (tangentProjection x y) := by
  funext j
  simp only [tangentProjection,actualVecReindexDot]
  rfl

theorem actualFderivPostCLE {E G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : G≃L[ℝ]H) (f : E→G) (x : E) :
    fderiv ℝ (A ∘ f) x=A.toContinuousLinearMap.comp (fderiv ℝ f x) := by
  by_cases h : DifferentiableAt ℝ f x
  · exact (A.hasFDerivAt.comp x h.hasFDerivAt).fderiv
  · have hn : ¬DifferentiableAt ℝ (A ∘ f) x := by
      intro hh
      have he : A.symm ∘ (A ∘ f)=f := by funext y;simp
      exact h (he ▸ A.symm.differentiableAt.comp x hh)
    rw [fderiv_zero_of_not_differentiableAt h,fderiv_zero_of_not_differentiableAt hn,ContinuousLinearMap.comp_zero]

theorem actualFderivPreCLE {E G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : E≃L[ℝ]G) (f : G→H) (x : E) :
    fderiv ℝ (f ∘ A) x=(fderiv ℝ f (A x)).comp A.toContinuousLinearMap := by
  by_cases h : DifferentiableAt ℝ f (A x)
  · exact (h.hasFDerivAt.comp x A.hasFDerivAt).fderiv
  · have hn : ¬DifferentiableAt ℝ (f ∘ A) x := by
      intro hh
      have he : (f ∘ A) ∘ A.symm=f := by funext y;simp
      have hh' : DifferentiableAt ℝ (f ∘ A) (A.symm (A x)) := by simpa using hh
      have h' := hh'.comp (A x) A.symm.differentiableAt
      exact h (he ▸ h')
    rw [fderiv_zero_of_not_differentiableAt h,fderiv_zero_of_not_differentiableAt hn,ContinuousLinearMap.zero_comp]

theorem actualReindexFibreHessian {ι κ : Type*} [Fintype ι] [Fintype κ]
    (F : SphereMetric ι) (e : ι≃κ) (x y u v : Vec κ)
    (hx : OnSphere ((actualVecReindex e).symm x))
    (hy : Tangent ((actualVecReindex e).symm x) ((actualVecReindex e).symm y))
    (hyn : y≠0) :
    fibreHessian (fun a b=>F.F ((actualVecReindex e).symm a) ((actualVecReindex e).symm b)) x y u v=
      fibreHessian F.F ((actualVecReindex e).symm x) ((actualVecReindex e).symm y)
        ((actualVecReindex e).symm u) ((actualVecReindex e).symm v) := by
  let A := (actualVecReindex e).symm
  let E := energy F.F (A x)
  have hyN : A y≠0 := fun h=>hyn (A.injective (by simpa using h))
  have hE : DifferentiableAt ℝ (fderiv ℝ E) (A y) :=
    ((fibreEnergyContDiffAt F (A x) (A y) hx hy hyN).fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  have hD : fderiv ℝ (energy (fun a b=>F.F (A a) (A b)) x)=
      fun z=>(fderiv ℝ E (A z)).comp A.toContinuousLinearMap := by
    funext z
    exact actualFderivPreCLE A E z
  have hd := (hE.hasFDerivAt.comp y A.hasFDerivAt).clm_comp
    (hasFDerivAt_const A.toContinuousLinearMap y)
  unfold fibreHessian
  simp only [Function.comp_def] at hd
  rw [hD,hd.fderiv]
  simp [E,A]

def actualReindexedMetric {ι κ : Type*} [Fintype ι] [Fintype κ]
    (F : SphereMetric ι) (e : ι≃κ) : SphereMetric κ := by
  let A := (actualVecReindex e).symm
  have hdot : ∀ x y,dot (A x) (A y)=dot x y := by
    intro x y
    have h := actualVecReindexDot e (A x) (A y)
    rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply] at h
    exact h.symm
  have ht : ∀ x y,Tangent x y→Tangent (A x) (A y) := by intro x y h;unfold Tangent at *;rwa [hdot]
  have hs : ∀ x,OnSphere x→OnSphere (A x) := by intro x h;unfold OnSphere at *;rwa [hdot]
  have hn : ∀ y,y≠0→A y≠0 := fun y h he=>h (A.injective (by simpa using he))
  refine { F:=fun x y=>F.F (A x) (A y)
           smoothSlit:=?_
           zero:=fun x hx=>by simp [F.zero _ (hs x hx)]
           positive:=fun x y hx hy hne=>F.positive _ _ (hs x hx) (ht x y hy) (hn y hne)
           posHomogeneous:=?_
           strongConvex:=?_ }
  · have hA : ContDiff ℝ ∞ (fun p : Vec κ×Vec κ=>(A p.1,A p.2)) :=
      (A.contDiff.comp contDiff_fst).prodMk (A.contDiff.comp contDiff_snd)
    apply F.smoothSlit.comp hA.contDiffOn
    intro p hp
    constructor
    · change 0<dot (A p.1) (A p.1)
      rw [hdot];exact hp.1
    · intro he
      have hh := actualVecReindexProjection e (A p.1) (A p.2)
      rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply,he,map_zero] at hh
      exact hp.2 hh
  · intro x y r hx hy hr
    rw [map_smul]
    exact F.posHomogeneous _ _ _ (hs x hx) (ht x y hy) hr
  · intro x y u hx hy hyn hu hun
    rw [actualReindexFibreHessian F e x y u u (hs x hx) (ht x y hy) hyn]
    exact F.strongConvex _ _ _ (hs x hx) (ht x y hy) (hn y hyn) (ht x u hu) (hn u hun)

end
end HomogeneousRanders
