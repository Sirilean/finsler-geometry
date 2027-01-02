import HomogeneousRanders.ActualParallelGramPreservation

/-! Construct a real orthonormal normal frame from the positive
canonical fundamental tensor. Extend a finite frame by using
the exact dimension of the simultaneous orthogonality equations;
normalize with the positive quadratic form, then transport each
vector by the actual global parallel ODE. -/
namespace HomogeneousRanders
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped BigOperators

def actualGNormalFrame {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (v : Vec (Fin n)) (k : ℕ) : Type :=
  {e : Fin k→Vec (Fin n) //
    (∀ i j,bilinear G (e i) (e j)=if i=j then 1 else 0) ∧
    (∀ i,bilinear G v (e i)=0)}

def actualGNormalAnalysis {n k : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (v : Vec (Fin n)) (e : Fin k→Vec (Fin n)) :
    Vec (Fin n)→ₗ[ℝ](Vec (Fin k)×ℝ) where
  toFun u := (fun i=>bilinear G (e i) u,bilinear G v u)
  map_add' := by intro x y;apply Prod.ext <;> simp [bilinearAddSecond]; rfl
  map_smul' := by intro a u;apply Prod.ext <;> simp [bilinearSmulSecondActual,smul_eq_mul]; rfl

theorem actualGNormalNewDirection {n k : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (v : Vec (Fin n)) (e : Fin k→Vec (Fin n)) (hk : k+1<n)
    (hpos : ∀ u,u≠0→0<bilinear G u u) :
    ∃ u : Vec (Fin n),bilinear G u u=1 ∧ bilinear G v u=0 ∧
      ∀ i,bilinear G (e i) u=0 := by
  let L := actualGNormalAnalysis G v e
  have hni : ¬Function.Injective L := by
    intro hi
    have hh := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card,
      Module.finrank_self] at hh
    simp at hh
    omega
  change ¬∀ ⦃x y : Vec (Fin n)⦄,L x=L y→x=y at hni
  push_neg at hni
  obtain ⟨x,y,hxy,hne⟩ := hni
  let w := x-y
  have hwn : w≠0 := sub_ne_zero.mpr hne
  have hw : L w=0 := by rw [map_sub,hxy,sub_self]
  let r := Real.sqrt (bilinear G w w)
  let u := r⁻¹ • w
  have hr : 0<r := Real.sqrt_pos.mpr (hpos w hwn)
  have hr2 : r^2=bilinear G w w := Real.sq_sqrt (hpos w hwn).le
  have hu : L u=0 := by rw [map_smul,hw,smul_zero]
  refine ⟨u,?_,?_,?_⟩
  · unfold u
    rw [bilinearSmulFirst,bilinearSmulSecondActual,←hr2]
    field_simp [hr.ne']
  · exact congrArg Prod.snd hu
  · intro i
    exact congrFun (congrArg Prod.fst hu) i

theorem actualGNormalFrameExists {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (v : Vec (Fin n)) (hsym : G.transpose=G)
    (hpos : ∀ u,u≠0→0<bilinear G u u) (k : ℕ) (hk : k+1≤n) :
    Nonempty (actualGNormalFrame G v k) := by
  induction k with
  | zero =>
    exact ⟨⟨fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i⟩⟩
  | succ k ih =>
    obtain ⟨e⟩ := ih (by omega)
    obtain ⟨u,hu,hvu,heu⟩ := actualGNormalNewDirection G v e.val (by omega) hpos
    let f : Fin (k+1)→Vec (Fin n) := Fin.snoc e.val u
    refine ⟨⟨f,?_,?_⟩⟩
    · intro i j
      refine Fin.lastCases ?_ (fun i=>?_) i <;> refine Fin.lastCases ?_ (fun j=>?_) j
      · simpa [f] using hu
      · have h := heu j
        rw [bilinearSymmetric G hsym] at h
        simpa [f,Ne.symm (Fin.castSucc_ne_last j)] using h
      · simpa [f] using heu i
      · simpa [f] using e.property.1 i j
    · intro i
      refine Fin.lastCases ?_ (fun i=>?_) i
      · simpa [f] using hvu
      · simpa [f] using e.property.2 i

theorem actualNormalParallelFrameExists {n : ℕ} (hn : 1≤n)
    (F : SphereMetric (Fin (n+1))) (γ : ℝ→Vec (Fin (n+1))) (hγ : UnitGeodesic n F γ)
    (hAtlas : HasAtlas (ι:=Fin (n+1)) n) (T : ℝ) (hT : 0≤T) :
    ∃ E : Fin (n-1)→ℝ→Vec (Fin (n+1)),
      (∀ i t,t∈Icc 0 T→HasDerivAt (E i)
        (actualParallelCoefficientAlong F γ hγ hAtlas t (E i t)) t) ∧
      (∀ i t,t∈Icc 0 T→Tangent (γ t) (E i t)) ∧
      (∀ i t,t∈Icc 0 T→fibreHessian F.F (γ t) (deriv γ t) (deriv γ t) (E i t)=0) ∧
      ∀ i j t,t∈Icc 0 T→fibreHessian F.F (γ t) (deriv γ t) (E i t) (E j t)=
        if i=j then 1 else 0 := by
  let x := γ 0
  let y := deriv γ 0
  obtain ⟨C,q,hq,hC⟩ := hAtlas x (hγ.2.1 0).1
  have hCt : γ 0∈C.X '' C.U := ⟨q,hq,hC⟩
  let v := deriv (fun t=>C.Y (γ t)) 0
  have hq0 : C.Y (γ 0)=q := by change C.Y x=q; rw [←hC,C.leftInverse q hq]
  obtain ⟨_,_,hv,hvn⟩ := geodesicChartVelocity F C γ hγ 0 hCt
  dsimp only at hv
  rw [hq0] at hv
  let G := gMatrix (chartEnergy F C) q v
  have hsym : G.transpose=G := actualChartMetricSymmetric F C q v hq hvn
  obtain ⟨f⟩ := actualGNormalFrameExists G v hsym
    (fun u hu=>actualChartMatrixPositive F C q v u hq hvn hu) (n-1) (by omega)
  let a := fun i=>fderiv ℝ C.X q (f.val i)
  have ha : ∀ i,Tangent x (a i) := fun i=>hC ▸ C.tangentImage q hq _
  have hN : ∀ i,fibreHessian F.F x y y (a i)=0 := by
    intro i
    have h := actualChartBilinearHessian F C q v v (f.val i) hq hvn
    rw [hC,hv] at h
    rw [bilinearSymmetric G hsym] at h
    exact h.symm.trans (f.property.2 i)
  have hA : ∀ i j,fibreHessian F.F x y (a i) (a j)=if i=j then 1 else 0 := by
    intro i j
    have h := actualChartBilinearHessian F C q v (f.val i) (f.val j) hq hvn
    rw [hC,hv,bilinearSymmetric G hsym] at h
    exact h.symm.trans (f.property.1 i j)
  have hE : ∀ i,∃ W : ℝ→Vec (Fin (n+1)),W 0=a i ∧
      (∀ t∈Icc 0 T,HasDerivAt W (actualParallelCoefficientAlong F γ hγ hAtlas t (W t)) t) ∧
      ∀ t∈Icc 0 T,Tangent (γ t) (W t) := fun i=>
    actualParallelAmbientSolutionTangent F γ hγ hAtlas T hT (a i) (ha i)
  choose E hE0 hEd hEt using hE
  have hγParallel : ∀ t∈Icc 0 T,HasDerivAt (deriv γ)
      (actualParallelCoefficientAlong F γ hγ hAtlas t (deriv γ t)) t := by
    intro t ht
    let D := actualCurveChosenChart hAtlas γ (fun r=>(hγ.2.1 r).1) t
    have hD := actualCurveChosenChartMember hAtlas γ (fun r=>(hγ.2.1 r).1) t
    let Q := fun r=>D.Y (γ r)
    let V := deriv Q
    obtain ⟨hQ,hQs,hV,hVn⟩ := geodesicChartVelocity F D γ hγ t hD
    have hDX : D.X (Q t)=γ t := D.rightInverse _ hD
    change fderiv ℝ D.X (Q t) (V t)=deriv γ t at hV
    have hunit : F.F (D.X (Q t)) (fderiv ℝ D.X (Q t) (V t))=1 := by rw [hDX,hV];exact (hγ.2.1 t).2.2
    have he := actualParallelCoefficientChartFormula F D (Q t) (V t) (V t) hQ hVn hunit
    rw [hDX,hV,actualCanonicalSprayEuler F D (Q t) (V t) hQ hVn] at he
    rw [actualParallelCoefficientRegistration F γ hγ hAtlas D t (deriv γ t) hD,he]
    have hq := (hQs.differentiableAt (by simp)).hasDerivAt
    have hv : HasDerivAt V ((-2:ℝ) • spray (chartEnergy F D) (Q t) (V t)) t := by
      have hd : ContDiffAt ℝ ∞ V t := (hQs.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
      have heq : deriv V t = (-2:ℝ) • spray (chartEnergy F D) (Q t) (V t) := hγ.2.2 D t hD
      rw [←heq]
      exact (hd.differentiableAt (by simp)).hasDerivAt
    have hd := chartAmbientVelocityDerivative F D Q V t hQ hq hv
    obtain ⟨U,hU,hDU⟩ := D.relativelyOpen
    have htU : γ t∈U := by rw [hDU] at hD;exact hD.1
    have hnear : (fun r=>fderiv ℝ D.X (Q r) (V r))=ᶠ[nhds t] deriv γ := by
      filter_upwards [hγ.1.continuous.continuousAt.eventually (hU.mem_nhds htU)] with r hr
      have hDr : γ r∈D.X '' D.U := by rw [hDU];exact ⟨hr,(hγ.2.1 r).1⟩
      exact (geodesicChartVelocity F D γ hγ r hDr).2.2.1
    have hh := hd.congr_of_eventuallyEq hnear.symm
    unfold chartAmbientAcceleration at hh
    rw [map_smul] at hh ⊢
    convert hh using 1; funext i; simp [Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul]; ring
  refine ⟨E,hEd,hEt,?_,?_⟩
  · intro i t ht
    have h := actualParallelAmbientGramConstant F γ hγ hAtlas T hT (deriv γ) (E i)
      hγParallel (hEd i) (fun r _=>(hγ.2.1 r).2.1) (hEt i) t ht
    rwa [hE0 i,hN i] at h
  · intro i j t ht
    have h := actualParallelAmbientGramConstant F γ hγ hAtlas T hT (E i) (E j)
      (hEd i) (hEd j) (hEt i) (hEt j) t ht
    rwa [hE0 i,hE0 j,hA i j] at h

end
end HomogeneousRanders
