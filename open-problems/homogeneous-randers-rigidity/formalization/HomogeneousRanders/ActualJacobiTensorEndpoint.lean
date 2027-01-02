import HomogeneousRanders.ActualParallelJacobiCoordinates
import HomogeneousRanders.ActualTerminalJacobiDerivative

/-! The true angular derivative of the actual complete F-unit
flow yields every zero-initial Jacobi direction. The original
common-endpoint assumption forces every such direction to
vanish at the common time; injectivity of the true ambient
flow derivative gives the terminal derivative nondegeneracy.
No scalar curvature condition is needed. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set
open scoped ContDiff BigOperators

theorem actualUnitFamilyVariationInjective {ι : Type*} [Fintype ι] {n : ℕ}
    {F : SphereMetric ι} {hAtlas : HasAtlas (ι:=ι) n}
    (P : ActualUnitFlowFamily F hAtlas) (z : Vec ι×Vec ι) (t : ℝ) :
    Function.Injective (fun u=>actualFamilyVariation P z u t) := by
  obtain ⟨L,hLip⟩ := P.smoothA.lipschitzWith_of_hasCompactSupport P.compactA (by simp)
  have hgroup := boundaryActualFlowGroupLaw P.A L hLip P.flow P.initial P.solution
  let f := fun w=>P.flow w t
  let g := fun w=>P.flow w (-t)
  have hgf : g ∘ f=id := by
    funext w
    change P.flow (P.flow w t) (-t) = w
    rw [hgroup,add_neg_cancel,P.initial]
  have hf := (P.initialSmooth t).differentiable (by simp) z
  have hg := (P.initialSmooth (-t)).differentiable (by simp) (f z)
  have hh := (hg.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  rw [hgf,fderiv_id] at hh
  intro u v huv
  change fderiv ℝ f z u=fderiv ℝ f z v at huv
  have he := congrArg (fderiv ℝ g (f z)) huv
  change ((fderiv ℝ g (f z)).comp (fderiv ℝ f z)) u=
    ((fderiv ℝ g (f z)).comp (fderiv ℝ f z)) v at he
  rwa [←hh] at he

theorem actualAngularJacobiCommonEndpoint {ι : Type*} [Fintype ι] {n : ℕ}
    {F : SphereMetric ι} {hAtlas : HasAtlas (ι:=ι) n}
    (P : ActualUnitFlowFamily F hAtlas) (x y w : Vec ι)
    (hx : OnSphere x) (hy : Tangent x y) (hw : Tangent x w)
    (hunit : F.F x y=1) (horth : fibreHessian F.F x y y w=0)
    (T : ℝ) (p : Vec ι)
    (hEnd : ∀ v,(x,v)∈finslerUnitTangentLocus F→(P.flow (x,v) T).1=p) :
    let J := fun t=>(actualFamilyVariation P (x,y) ((0:Vec ι),w) t).1
    J T=0 ∧ (deriv J T=0→w=0) := by
  let z := (x,y)
  let u : Vec ι×Vec ι := (0,w)
  let J := fun t=>(actualFamilyVariation P z u t).1
  let c := fun s=>(x,actualAngularCurve F x y w s)
  obtain ⟨hc0,hcD,hcK⟩ := actualAngularCurveSpec F x y w hx hy hw hunit horth
  have hc0' : c 0=z := by simp [c,z,hc0]
  have hcD' : HasDerivAt c u 0 := (hasDerivAt_const (0:ℝ) x).prodMk hcD
  have hd : HasDerivAt (fun s => (P.flow (c s) T).1) (J T) 0 := (actualFamilyVariationFromCurve P z u c hc0' hcD' T).fst
  have he : (fun s=>(P.flow (c s) T).1)=ᶠ[nhds 0] (fun _=>p) := by
    filter_upwards [hcK] with s hs
    exact hEnd _ hs
  have hJT : J T=0 := hd.unique ((hasDerivAt_const (0:ℝ) p).congr_of_eventuallyEq he)
  refine ⟨hJT,?_⟩
  intro hJd
  have hAngular := actualNormalAngularJacobi P x y w hx hy hw hunit horth
  have hV : actualFamilyVariation P z u T=0 := by
    apply Prod.ext
    · exact hJT
    · exact (hAngular.2.2.2 T).symm.trans hJd
  have hInj := actualUnitFamilyVariationInjective P z T
  have hzero : actualFamilyVariation P z (0:Vec ι×Vec ι) T=0 := by
    unfold actualFamilyVariation
    rw [map_zero]
  exact congrArg Prod.snd (hInj (hV.trans hzero.symm))

theorem actualAngularVariationCombination {ι : Type*} [Fintype ι] {n k : ℕ}
    {F : SphereMetric ι} {hAtlas : HasAtlas (ι:=ι) n}
    (P : ActualUnitFlowFamily F hAtlas) (x y : Vec ι)
    (E : Fin k→Vec ι) (a : Vec (Fin k)) (t : ℝ) :
    (actualFamilyVariation P (x,y) ((0:Vec ι),∑ i,a i • E i) t).1=
      ∑ i,a i • (actualFamilyVariation P (x,y) ((0:Vec ι),E i) t).1 := by
  have he : ((0:Vec ι),∑ i,a i • E i)=(∑ i,a i • ((0:Vec ι),E i)) := by
    apply Prod.ext <;> simp [Prod.fst_sum,Prod.snd_sum]
  rw [he]
  unfold actualFamilyVariation
  rw [map_sum]
  simp only [map_smul,Prod.fst_sum,Prod.smul_fst]

/-- The normal angular Jacobi values are nondegenerate on every
strictly earlier time, and their terminal derivatives are
nondegenerate at a common endpoint. These claims use genuine
normal angular variations, not an assumed fundamental tensor. -/
theorem actualAngularJacobiNoReturnKernel {n : ℕ}
    {F : SphereMetric (Fin (n+1))} {hAtlas : HasAtlas (ι:=Fin (n+1)) n}
    (P : ActualUnitFlowFamily F hAtlas) (x y : Vec (Fin (n+1)))
    (hx : OnSphere x) (hy : Tangent x y) (hunit : F.F x y=1)
    (T : ℝ) (hT : 0<T)
    (hNC : ∀ t,0<t→t<T→¬ConjugateAt n F (fun r=>(P.flow (x,y) r).1) t)
    (p : Vec (Fin (n+1)))
    (hEnd : ∀ v,(x,v)∈finslerUnitTangentLocus F→(P.flow (x,v) T).1=p)
    (w : Vec (Fin (n+1))) (hw : Tangent x w)
    (horth : fibreHessian F.F x y y w=0) :
    let J := fun t=>(actualFamilyVariation P (x,y) ((0:Vec (Fin (n+1))),w) t).1
    (∀ t,0<t→t<T→J t=0→w=0) ∧ J T=0 ∧ (deriv J T=0→w=0) := by
  let J := fun t=>(actualFamilyVariation P (x,y) ((0:Vec (Fin (n+1))),w) t).1
  obtain ⟨hJ,hJ0,hJd,_⟩ := actualNormalAngularJacobi P x y w hx hy hw hunit horth
  refine ⟨?_,actualAngularJacobiCommonEndpoint P x y w hx hy hw hunit horth T p hEnd⟩
  intro t ht htT hJt
  have _hpos := hT.ne'
  by_contra hn
  exact hNC t ht htT ⟨J,hJ,hJ0,hJt,by rwa [hJd]⟩

end
end HomogeneousRanders
