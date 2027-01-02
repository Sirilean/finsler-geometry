import HomogeneousRanders.ActualSineTraceCriterion

/-! Actual Finsler geodesic trace inequality, under precisely the
common endpoint and absence of earlier conjugate point appearing
in the paper. The matrix index proof is instantiated by the
constructed parallel frame and true angular variational tensor. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set MeasureTheory
open scoped BigOperators Interval ContDiff

theorem actualBilinearSumFirst {n k : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (a : Vec (Fin k)) (X : Fin k→Vec (Fin n)) (w : Vec (Fin n)) :
    bilinear G (∑ i,a i • X i) w=∑ i,a i*bilinear G (X i) w := by
  classical
  have h : ∀ S : Finset (Fin k),bilinear G (∑ i∈S,a i • X i) w=∑ i∈S,a i*bilinear G (X i) w := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [bilinear]
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,bilinearAddFirst,bilinearSmulFirst,ih]
  exact h Finset.univ

theorem actualBilinearSumSecond {n k : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (a : Vec (Fin k)) (X : Fin k→Vec (Fin n)) (w : Vec (Fin n)) :
    bilinear G w (∑ i,a i • X i)=∑ i,a i*bilinear G w (X i) := by
  classical
  have h : ∀ S : Finset (Fin k),bilinear G w (∑ i∈S,a i • X i)=∑ i∈S,a i*bilinear G w (X i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [bilinear]
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,bilinearAddSecond,bilinearSmulSecondActual,ih]
  exact h Finset.univ

theorem actualMatrixActSum {n k : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (a : Vec (Fin k)) (X : Fin k→Vec (Fin n)) :
    matrixAct R (∑ i,a i • X i)=∑ i,a i • matrixAct R (X i) := by
  classical
  have h : ∀ S : Finset (Fin k),matrixAct R (∑ i∈S,a i • X i)=∑ i∈S,a i • matrixAct R (X i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => funext i; simp [matrixAct]
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,matrixActAddActual,matrixActSmulVector,ih]
  exact h Finset.univ

theorem actualGeodesicTraceIndex {n : ℕ} (hn : 1<n)
    (F : SphereMetric (Fin (n+1))) (hAtlas : HasAtlas (ι:=Fin (n+1)) n)
    (P : ActualUnitFlowFamily F hAtlas) (x y : Vec (Fin (n+1)))
    (hx : OnSphere x) (hy : Tangent x y) (hunit : F.F x y=1)
    (p : Vec (Fin (n+1)))
    (hEnd : ∀ v,(x,v)∈finslerUnitTangentLocus F→(P.flow (x,v) Real.pi).1=p)
    (hNC : ∀ t,0<t→t<Real.pi→¬ConjugateAt n F (fun r=>(P.flow (x,y) r).1) t) :
    let z := (x,y)
    let γ := fun r=>(P.flow z r).1
    let Ric := fun t=>stateRicci F (⟨P.flow z t,P.unitInvariant z ⟨hx,hy,hunit⟩ t⟩ : UnitTangent F)
    let I := fun t=>((n-1:ℕ):ℝ)*Real.cos t^2-Ric t*Real.sin t^2
    (0≤∫ t in 0..Real.pi,I t) ∧
      ((∫ t in 0..Real.pi,I t)=0→
        ∀ t∈Ioo 0 Real.pi,∀ C : SphereChart (Fin (n+1)) n,
          γ t∈C.X '' C.U →
          let q := C.Y (γ t)
          let v := deriv (fun r=>C.Y (γ r)) t
          FlagEquation (chartEnergy F C) q v 1) := by
  let z := (x,y)
  let γ := fun r=>(P.flow z r).1
  let Ric := fun t=>stateRicci F (⟨P.flow z t,P.unitInvariant z ⟨hx,hy,hunit⟩ t⟩ : UnitTangent F)
  let I := fun t=>((n-1:ℕ):ℝ)*Real.cos t^2-Ric t*Real.sin t^2
  have hz : z∈finslerUnitTangentLocus F := ⟨hx,hy,hunit⟩
  obtain ⟨hγ,hvel⟩ := P.geodesic z hz
  obtain ⟨E,hEd,hEt,hEN,hGram⟩ := actualNormalParallelFrameExists (by omega : 1≤n)
    F γ hγ hAtlas Real.pi Real.pi_pos.le
  have ht0 : (0:ℝ)∈Icc 0 Real.pi := ⟨le_rfl,Real.pi_pos.le⟩
  have htP : Real.pi∈Icc 0 Real.pi := ⟨Real.pi_pos.le,le_rfl⟩
  have hγ0 : γ 0=x := by unfold γ;rw [P.initial]
  have hvel0 : deriv γ 0=y := by rw [hvel,P.initial]
  have hE0t : ∀ i,Tangent x (E i 0) := fun i=>by rw [←hγ0];exact hEt i 0 ht0
  have hE0n : ∀ i,fibreHessian F.F x y y (E i 0)=0 := by
    intro i;rw [←hγ0,←hvel0];exact hEN i 0 ht0
  let J := fun j t=>(actualFamilyVariation P z ((0:Vec (Fin (n+1))),E j 0) t).1
  have hJspec : ∀ j,NormalJacobi n F γ (J j) ∧ J j 0=0 ∧ deriv (J j) 0=E j 0 ∧
      ∀ t,deriv (J j) t=(actualFamilyVariation P z ((0:Vec (Fin (n+1))),E j 0) t).2 := fun j=>
    actualNormalAngularJacobi P x y (E j 0) hx hy (hE0t j) hunit (hE0n j)
  have hJ : ∀ j,NormalJacobi n F γ (J j) := fun j=>(hJspec j).1
  have hJT : ∀ j,J j Real.pi=0 := fun j=>
    (actualAngularJacobiCommonEndpoint P x y (E j 0) hx hy (hE0t j) hunit (hE0n j) Real.pi p hEnd).1
  let Y : ℝ→Matrix (Fin (n-1)) (Fin (n-1)) ℝ:=fun t i j=>
    fibreHessian F.F (γ t) (deriv γ t) (J j t) (E i t)
  let V : ℝ→Matrix (Fin (n-1)) (Fin (n-1)) ℝ:=fun t i j=>
    fibreHessian F.F (γ t) (deriv γ t) (actualAmbientCovariant F γ (J j) hγ hAtlas t) (E i t)
  let R := actualFrameCurvature F γ hγ hAtlas E
  have hMat := actualAngularTensorDetNonzero (by omega : 1≤n) P x y hx hy hunit Real.pi Real.pi_pos
    hNC p hEnd E (fun i t ht=>hEt i t ht)
    (fun i t ht=>by rw [←hvel t];exact hEN i t ht)
    (fun i j t ht=>by rw [←hvel t];exact hGram i j t ht)
  obtain ⟨hdet,hY0,hYT,hVT⟩ := hMat
  have hdet' : ∀ t∈Ioo 0 Real.pi,(Y t).det≠0 := by
    intro t ht;unfold Y;rw [hvel t];exact hdet t ht.1 ht.2
  have hYzero : Y 0=0 := by unfold Y;rw [hvel 0];exact hY0
  have hYP : Y Real.pi=0 := by unfold Y;rw [hvel Real.pi];exact hYT
  have hVP : (V Real.pi).det≠0 := by
    unfold V
    have he : (fun i j=>fibreHessian F.F (γ Real.pi) (deriv γ Real.pi)
      (actualAmbientCovariant F γ (J j) hγ hAtlas Real.pi) (E i Real.pi))=
      (fun i j=>fibreHessian F.F (γ Real.pi) (deriv γ Real.pi) (deriv (J j) Real.pi) (E i Real.pi)) := by
      funext i j;rw [actualAmbientCovariantAtZeroFieldAt F γ (J j) hγ (hJ j) hAtlas Real.pi (hJT j)]
    rw [he,hvel]
    exact hVT
  have hVzero : V 0=1 := by
    ext i j
    unfold V
    rw [actualAmbientCovariantAtZeroFieldAt F γ (J j) hγ (hJ j) hAtlas 0 (hJspec j).2.1,
      (hJspec j).2.2.1,hGram j i 0 ht0]
    simp [Matrix.one_apply,eq_comm]
  have hV0det : (V 0).det≠0 := by rw [hVzero,Matrix.det_one];norm_num
  have hRate : ∀ t∈Ioo 0 Real.pi,∀ i j,HasDerivAt (fun r=>Y r i j) (V t i j) t ∧
      HasDerivAt (fun r=>V r i j) ((-R t*Y t) i j) t :=
    fun t ht=>actualNormalJacobiMatrixRate (by omega : 1≤n) F γ hγ hAtlas Real.pi E J hJ hEd hEt hEN hGram t ht
  have hY : ∀ t∈Icc 0 Real.pi,∀ i j,HasDerivAt (fun r=>Y r i j) (V t i j) t := by
    intro t ht i j
    by_cases hi : t∈Ioo 0 Real.pi
    · exact (hRate t hi i j).1
    have hEndTime : t=0∨t=Real.pi := by
      by_contra hh
      push_neg at hh
      exact hi ⟨lt_of_le_of_ne ht.1 hh.1.symm,lt_of_le_of_ne ht.2 hh.2⟩
    have hJt : J j t=0 := by rcases hEndTime with rfl|rfl;exact (hJspec j).2.1;exact hJT j
    have h := actualZeroFieldPairDerivative F γ (J j) (E i) hγ t
      ((hJ j).1.differentiable (by simp) t).hasDerivAt (hEd i t ht).differentiableAt hJt
    unfold Y V
    rw [actualAmbientCovariantAtZeroFieldAt F γ (J j) hγ (hJ j) hAtlas t hJt]
    exact h
  have hVc : ∀ i j,ContinuousOn (fun r=>V r i j) (Icc 0 Real.pi) := by
    intro i j t ht
    have hDs := actualAmbientCovariantSmooth F γ (J j) hγ (hJ j) hAtlas
    have hz := hγ.2.1 t
    have hyn : deriv γ t≠0 := by intro he;have hu:=hz.2.2;rw [he,F.zero _ hz.1] at hu;norm_num at hu
    have hS := actualJointFibreHessianSmooth F (γ t) (deriv γ t) hz.1 hz.2.1 hyn
    have hγs := hγ.1.contDiffAt (x := t)
    have hvs : ContDiffAt ℝ ∞ (deriv γ) t := (hγs.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
    exact (((hS.comp (f := fun r => (γ r,deriv γ r)) t (hγs.prodMk hvs)).continuousAt.clm_apply hDs.continuous.continuousAt).clm_apply
      (hEd i t ht).continuousAt).continuousWithinAt
  have hRc : ∀ i j,ContinuousOn (fun r=>R r i j) (Icc 0 Real.pi) :=
    fun i j=>actualFrameCurvatureContinuousOn F γ hγ hAtlas E Real.pi hEt
      (fun i t ht=>(hEd i t ht).continuousAt.continuousWithinAt) i j
  have hR : ∀ t∈Ioo 0 Real.pi,(R t).transpose=R t := fun t _=>actualFrameCurvatureSymmetric F γ hγ hAtlas E t
  have hTrace := actualSineTraceInequality Y V R hY (fun t ht i j=>(hRate t ht i j).2)
    hVc hRc hR hYzero hYP hV0det hVP hdet'
  have hRic : ∀ t∈Icc 0 Real.pi, (∑ i,R t i i)=Ric t := by
    intro t ht
    have h := actualFrameCurvatureTraceState (by omega : 1≤n) F γ hγ hAtlas E t
      (fun i=>hEt i t ht) (fun i=>hEN i t ht) (fun i j=>hGram i j t ht)
    have hz : (⟨(γ t,deriv γ t),hγ.2.1 t⟩ : UnitTangent F)=⟨P.flow z t,P.unitInvariant z ⟨hx,hy,hunit⟩ t⟩ := by
      apply Subtype.ext;apply Prod.ext;rfl;exact hvel t
    rwa [hz] at h
  have hIntegral : (∫ t in 0..Real.pi,((n-1:ℕ):ℝ)*Real.cos t^2-(∑ i,R t i i)*Real.sin t^2)=
      ∫ t in 0..Real.pi,I t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le Real.pi_pos.le] at ht
    unfold I
    dsimp only
    rw [hRic t ht]
  dsimp only at hTrace
  rw [hIntegral] at hTrace
  refine ⟨hTrace.1,?_⟩
  intro hzero t ht C hC
  have hRt : R t=1 := hTrace.2 hzero t ht
  let q := C.Y (γ t)
  let v := deriv (fun r=>C.Y (γ r)) t
  let G := gMatrix (chartEnergy F C) q v
  let RC := curvatureMatrix (chartEnergy F C) q v
  let e := fun i=>fderiv ℝ C.Y (γ t) (E i t)
  have htI : t∈Icc 0 Real.pi := ⟨ht.1.le,ht.2.le⟩
  obtain ⟨hqt,_,hvelC,hvt⟩ := geodesicChartVelocity F C γ hγ t hC
  have hX : C.X q=γ t := C.rightInverse _ hC
  have he : ∀ i,fderiv ℝ C.X q (e i)=E i t := by
    intro i;unfold e;rw [←hX]
    exact chartDifferentialInverseOnTangent C _ _ hqt (hX ▸ hEt i t htI)
  have hG : ∀ i j,bilinear G (e i) (e j)=if i=j then 1 else 0 := by
    intro i j
    have h := actualChartPairAmbientRegistration F C γ hγ t hC (e i) (e j)
    dsimp only at h
    rw [he,he] at h
    exact h.trans (hGram i j t htI)
  have hK : ∀ i j,bilinear G (matrixAct RC (e i)) (e j)=bilinear G (e i) (e j) := by
    intro i j
    have h := congrFun (congrFun hRt j) i
    unfold R at h
    rw [actualFrameCurvatureRegistration F γ hγ hAtlas E t (fun i=>hEt i t htI) C hC] at h
    change bilinear G (matrixAct RC (e i)) (e j)=_ at h
    rw [h,hG];simp [Matrix.one_apply,eq_comm]
  have hL : 2*chartEnergy F C q v=1 := by unfold chartEnergy energy;rw [hX,hvelC,(hγ.2.1 t).2.2];ring
  change FlagEquation (chartEnergy F C) q v 1
  intro u hu
  let w := fderiv ℝ C.X q u
  have hw : Tangent (γ t) w := hX ▸ C.tangentImage q hqt u
  have hwn : fibreHessian F.F (γ t) (deriv γ t) (deriv γ t) w=0 := by
    have h := actualChartPairAmbientRegistration F C γ hγ t hC v u
    dsimp only at h
    rw [hvelC] at h
    exact h.symm.trans hu
  have hExp := actualNormalParallelCoordinates (by omega : 1≤n) F γ hγ C t hC
    (fun i=>E i t) w (fun i=>hEt i t htI) hw (fun i=>hEN i t htI) hwn
    (fun i j=>hGram i j t htI)
  let a := fun i=>fibreHessian F.F (γ t) (deriv γ t) w (E i t)
  have huExp : u=∑ i,a i • e i := by
    apply chartTangentInjective C q hqt
    rw [map_sum]
    simp_rw [map_smul,he]
    exact hExp
  rw [hL,one_mul,one_mul,huExp,actualMatrixActSum]
  rw [actualBilinearSumFirst,actualBilinearSumFirst]
  simp_rw [actualBilinearSumSecond]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (a i * ·)
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (a j * ·) (hK i j)

end
end HomogeneousRanders
