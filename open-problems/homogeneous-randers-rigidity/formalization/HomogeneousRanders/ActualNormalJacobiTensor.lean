import HomogeneousRanders.ActualJacobiTensorEndpoint

/-! Build the actual Jacobi tensor from the differentiated complete
F-unit flow and the independently constructed parallel orthonormal
frame. Its values are invertible at all nonconjugate interior
times and its derivative is invertible at the common terminal
endpoint; these are consequences of the actual geometry. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set
open scoped ContDiff BigOperators

theorem actualFibreHessianSumFirst {ι : Type*} [Fintype ι] {k : ℕ}
    (F : SphereMetric ι) (x y W : Vec ι) (E : Fin k→Vec ι) (a : Vec (Fin k)) :
    fibreHessian F.F x y (∑ i,a i • E i) W=
      ∑ i,a i*fibreHessian F.F x y (E i) W := by
  unfold fibreHessian
  rw [map_sum]
  simp only [map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]

theorem actualFibreHessianSumSecond {ι : Type*} [Fintype ι] {k : ℕ}
    (F : SphereMetric ι) (x y W : Vec ι) (E : Fin k→Vec ι) (a : Vec (Fin k)) :
    fibreHessian F.F x y W (∑ i,a i • E i)=
      ∑ i,a i*fibreHessian F.F x y W (E i) := by
  unfold fibreHessian
  rw [map_sum]
  simp only [map_smul,smul_eq_mul]

theorem actualHessianOrthonormalSynthesisInjective {ι : Type*} [Fintype ι] {k : ℕ}
    (F : SphereMetric ι) (x y : Vec ι) (E : Fin k→Vec ι)
    (hE : ∀ i j,fibreHessian F.F x y (E i) (E j)=if i=j then 1 else 0)
    (a : Vec (Fin k)) (ha : ∑ i,a i • E i=0) : a=0 := by
  funext i
  have hh := actualFibreHessianSumFirst F x y (E i) E a
  rw [ha] at hh
  simp only [fibreHessian,map_zero,ContinuousLinearMap.zero_apply] at hh
  have he : (∑ j,a j*fibreHessian F.F x y (E j) (E i))=a i := by
    simp_rw [hE,mul_ite,mul_one,mul_zero]
    simp
  exact he ▸ hh.symm

theorem actualZeroFieldPairDerivative {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (γ J W : ℝ→Vec (Fin (n+1))) (hγ : UnitGeodesic n F γ)
    (t : ℝ) (hJ : HasDerivAt J (deriv J t) t) (hW : DifferentiableAt ℝ W t) (hJ0 : J t=0) :
    HasDerivAt (fun r=>fibreHessian F.F (γ r) (deriv γ r) (J r) (W r))
      (fibreHessian F.F (γ t) (deriv γ t) (deriv J t) (W t)) t := by
  have hz := hγ.2.1 t
  have hyn : deriv γ t≠0 := by intro h;have hu:=hz.2.2;rw [h,F.zero _ hz.1] at hu;norm_num at hu
  let H := fun r=>fderiv ℝ (fun v=>fderiv ℝ (energy F.F (γ r)) v) (deriv γ r)
  have hs := actualJointFibreHessianSmooth F (γ t) (deriv γ t) hz.1 hz.2.1 hyn
  have hγs := hγ.1.contDiffAt (x:=t)
  have hvs : ContDiffAt ℝ ∞ (deriv γ) t := (hγs.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  have hHs : ContDiffAt ℝ ∞ H t := by exact ContDiffAt.comp (f := fun r => (γ r, deriv γ r)) (g := fun z => fderiv ℝ (fun w => fderiv ℝ (energy F.F z.1) w) z.2) t hs (hγs.prodMk hvs)
  have hD := (((hHs.differentiableAt (by simp)).hasDerivAt.clm_apply hJ).clm_apply hW.hasDerivAt)
  rw [hJ0,map_zero,zero_add,map_zero,ContinuousLinearMap.zero_apply,add_zero] at hD
  exact hD

theorem actualAngularTensorDetNonzero {n : ℕ} (hn : 1≤n)
    {F : SphereMetric (Fin (n+1))} {hAtlas : HasAtlas (ι:=Fin (n+1)) n}
    (P : ActualUnitFlowFamily F hAtlas) (x y : Vec (Fin (n+1)))
    (hx : OnSphere x) (hy : Tangent x y) (hunit : F.F x y=1)
    (T : ℝ) (hT : 0<T)
    (hNC : ∀ t,0<t→t<T→¬ConjugateAt n F (fun r=>(P.flow (x,y) r).1) t)
    (p : Vec (Fin (n+1)))
    (hEnd : ∀ v,(x,v)∈finslerUnitTangentLocus F→(P.flow (x,v) T).1=p)
    (E : Fin (n-1)→ℝ→Vec (Fin (n+1)))
    (hEt : ∀ i t,t∈Icc 0 T→Tangent ((P.flow (x,y) t).1) (E i t))
    (hEN : ∀ i t,t∈Icc 0 T→fibreHessian F.F ((P.flow (x,y) t).1)
      ((P.flow (x,y) t).2) ((P.flow (x,y) t).2) (E i t)=0)
    (hGram : ∀ i j t,t∈Icc 0 T→fibreHessian F.F ((P.flow (x,y) t).1)
      ((P.flow (x,y) t).2) (E i t) (E j t)=if i=j then 1 else 0) :
    let J := fun j t=>(actualFamilyVariation P (x,y) ((0:Vec (Fin (n+1))),E j 0) t).1
    let Y : ℝ→Matrix (Fin (n-1)) (Fin (n-1)) ℝ:=fun t i j=>
      fibreHessian F.F ((P.flow (x,y) t).1) ((P.flow (x,y) t).2) (J j t) (E i t)
    let V : Matrix (Fin (n-1)) (Fin (n-1)) ℝ:=fun i j=>
      fibreHessian F.F ((P.flow (x,y) T).1) ((P.flow (x,y) T).2) (deriv (J j) T) (E i T)
    (∀ t,0<t→t<T→(Y t).det≠0) ∧ Y 0=0 ∧ Y T=0 ∧ V.det≠0 := by
  let z := (x,y)
  let γ := fun t=>(P.flow z t).1
  let J := fun j t=>(actualFamilyVariation P z ((0:Vec (Fin (n+1))),E j 0) t).1
  let Y : ℝ→Matrix (Fin (n-1)) (Fin (n-1)) ℝ:=fun t i j=>
    fibreHessian F.F ((P.flow z t).1) ((P.flow z t).2) (J j t) (E i t)
  let V : Matrix (Fin (n-1)) (Fin (n-1)) ℝ:=fun i j=>
    fibreHessian F.F ((P.flow z T).1) ((P.flow z T).2) (deriv (J j) T) (E i T)
  have hz : z∈finslerUnitTangentLocus F := ⟨hx,hy,hunit⟩
  obtain ⟨hγ,hvel⟩ := P.geodesic z hz
  have ht0 : (0:ℝ)∈Icc 0 T := ⟨le_rfl,hT.le⟩
  have hEt0 : ∀ i,Tangent x (E i 0) := by
    intro i;have hh:=hEt i 0 ht0;rw [P.initial] at hh;exact hh
  have hEN0 : ∀ i,fibreHessian F.F x y y (E i 0)=0 := by
    intro i;have hh:=hEN i 0 ht0;rw [P.initial] at hh;exact hh
  have hGram0 : ∀ i j,fibreHessian F.F x y (E i 0) (E j 0)=if i=j then 1 else 0 := by
    intro i j;have hh:=hGram i j 0 ht0;rw [P.initial] at hh;exact hh
  have hJ : ∀ i,NormalJacobi n F γ (J i) ∧ J i 0=0 ∧ deriv (J i) 0=E i 0 ∧
      ∀ t,deriv (J i) t=(actualFamilyVariation P z ((0:Vec (Fin (n+1))),E i 0) t).2 :=
    fun i=>actualNormalAngularJacobi P x y (E i 0) hx hy (hEt0 i) hunit (hEN0 i)
  have hJT : ∀ i,J i T=0 := fun i=>
    (actualAngularJacobiCommonEndpoint P x y (E i 0) hx hy (hEt0 i) hunit (hEN0 i) T p hEnd).1
  have hW : ∀ a : Vec (Fin (n-1)),Tangent x (∑ i,a i • E i 0) ∧
      fibreHessian F.F x y y (∑ i,a i • E i 0)=0 := by
    intro a
    constructor
    · change dot x (∑ i,a i • E i 0)=0
      rw [dotSwapActual,←dotCLM_apply,map_sum]
      simp_rw [map_smul,dotCLM_apply]
      apply Finset.sum_eq_zero
      intro i hi
      rw [dotSwapActual (E i 0) x,show dot x (E i 0)=0 from hEt0 i,smul_zero]
    · rw [actualFibreHessianSumSecond]
      simp [hEN0]
  have hCombination : ∀ (a : Vec (Fin (n-1))) t,
      (actualFamilyVariation P z ((0:Vec (Fin (n+1))),∑ i,a i • E i 0) t).1=
        ∑ i,a i • J i t := fun a t=>actualAngularVariationCombination P x y (fun i=>E i 0) a t
  have hJdCombination : ∀ (a : Vec (Fin (n-1))) t,
      deriv (fun r=>(actualFamilyVariation P z ((0:Vec (Fin (n+1))),∑ i,a i • E i 0) r).1) t=
        ∑ i,a i • deriv (J i) t := by
    intro a t
    have h := HasDerivAt.sum (u:=Finset.univ) (fun i _=>((hJ i).1.1.differentiable (by simp) t).hasDerivAt.const_smul (a i))
    rw [show (∑ i,a i • J i)=(fun r=>∑ i,a i • J i r) from by ext; simp [Finset.sum_apply]] at h
    rw [show (fun r=>∑ i,a i • J i r)=(fun r=>(actualFamilyVariation P z ((0:Vec (Fin (n+1))),∑ i,a i • E i 0) r).1) from (funext (hCombination a)).symm] at h
    exact h.deriv
  have hNormalZero : ∀ t∈Icc 0 T,∀ w,Tangent (γ t) w→
      fibreHessian F.F (γ t) (deriv γ t) (deriv γ t) w=0→
      (∀ i,fibreHessian F.F (γ t) (deriv γ t) w (E i t)=0)→w=0 := by
    intro t ht w hwt hwn hzero
    let C := actualCurveChosenChart hAtlas γ (fun r=>(hγ.2.1 r).1) t
    have hC := actualCurveChosenChartMember hAtlas γ (fun r=>(hγ.2.1 r).1) t
    have hh := actualNormalParallelCoordinates hn F γ hγ C t hC (fun i=>E i t) w
      (fun i=>hEt i t ht) hwt (fun i=>by rw [hvel t];exact hEN i t ht) hwn
      (fun i j=>by rw [hvel t];exact hGram i j t ht)
    simpa [hzero] using hh
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht htT
    have htI : t∈Icc 0 T := ⟨ht.le,htT.le⟩
    have hker : ∀ a,matrixAct (Y t) a=0→a=0 := by
      intro a ha
      let w := ∑ i,a i • E i 0
      let K := fun r=>(actualFamilyVariation P z ((0:Vec (Fin (n+1))),w) r).1
      have hK := actualNormalAngularJacobi P x y w hx hy (hW a).1 hunit (hW a).2
      have hq : ∀ i,fibreHessian F.F (γ t) (deriv γ t) (K t) (E i t)=0 := by
        intro i
        have he := congrFun ha i
        unfold K w
        rw [hCombination,hvel t,actualFibreHessianSumFirst]
        simpa [Y,matrixAct,mul_comm] using he
      have hKt : K t=0 := hNormalZero t htI _ (hK.1.2.1 t).1 (hK.1.2.1 t).2 hq
      have hw := (actualAngularJacobiNoReturnKernel P x y hx hy hunit T hT hNC p hEnd w (hW a).1 (hW a).2).1 t ht htT hKt
      exact actualHessianOrthonormalSynthesisInjective F x y _ hGram0 a hw
    have hInj : Function.Injective (Y t).mulVec := by
      intro a b hab
      apply sub_eq_zero.mp
      apply hker
      rw [matrixActSubVector,show matrixAct (Y t) a=matrixAct (Y t) b from hab,sub_self]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hInj)).ne_zero
  · ext i j
    change Y 0 i j = 0
    unfold Y
    rw [(hJ j).2.1]
    simp [fibreHessian]
  · ext i j
    change Y T i j = 0
    unfold Y
    rw [hJT j]
    simp [fibreHessian]
  · have hker : ∀ a,matrixAct V a=0→a=0 := by
      intro a ha
      let w := ∑ i,a i • E i 0
      let K := fun r=>(actualFamilyVariation P z ((0:Vec (Fin (n+1))),w) r).1
      have hK := actualNormalAngularJacobi P x y w hx hy (hW a).1 hunit (hW a).2
      have hEndK := actualAngularJacobiCommonEndpoint P x y w hx hy (hW a).1 hunit (hW a).2 T p hEnd
      have hD := actualAmbientCovariantAtZeroFieldAt F γ K hγ hK.1 hAtlas T hEndK.1
      have htI : T∈Icc 0 T := ⟨hT.le,le_rfl⟩
      have hDt := actualAmbientCovariantTangent F γ K hγ hK.1 hAtlas T
      have hDn := actualAmbientCovariantNormal F γ K hγ hK.1 hAtlas T
      rw [hD] at hDt hDn
      have hq : ∀ i,fibreHessian F.F (γ T) (deriv γ T) (deriv K T) (E i T)=0 := by
        intro i
        have he := congrFun ha i
        unfold K w
        rw [hJdCombination,hvel T,actualFibreHessianSumFirst]
        simpa [V,matrixAct,mul_comm] using he
      have hd0 := hNormalZero T htI _ hDt hDn hq
      exact actualHessianOrthonormalSynthesisInjective F x y _ hGram0 a (hEndK.2 hd0)
    have hInj : Function.Injective V.mulVec := by
      intro a b hab
      apply sub_eq_zero.mp
      apply hker
      rw [matrixActSubVector,show matrixAct V a=matrixAct V b from hab,sub_self]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hInj)).ne_zero

end
end HomogeneousRanders
