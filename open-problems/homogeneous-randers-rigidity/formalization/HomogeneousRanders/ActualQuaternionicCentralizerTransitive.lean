import HomogeneousRanders.ActualQuaternionicCentralizerFrame

/-! Extend an arbitrary first unit seed to a complete actual
quaternionic frame. Equal-coordinate transfer between the
frames from x and y is an orthogonal matrix commuting with both
imaginary structures; hence it moves x to y. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators
variable {n k : ℕ}

def actualQuaternionicFrameSynthesis (J K : CWMatrix n)
    (e : Fin k→Vec (Fin (n+1))) :
    Vec (Fin k×Fin 4)→ₗ[ℝ]Vec (Fin (n+1)) where
  toFun a := ∑ i,a i • ambientAct (actualQAxisMatrix J K i.2) (e i.1)
  map_add' := by intro a b;simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' := by intro r a;simp only [Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul,RingHom.id_apply]

theorem actualQFrameAnalysisSynthesis (J K : CWMatrix n)
    (e : actualQuaternionicFrame J K k) (a : Vec (Fin k×Fin 4)) :
    actualQuaternionicFrameAnalysis J K e.val (actualQuaternionicFrameSynthesis J K e.val a)=a := by
  funext i
  change dot (ambientAct (actualQAxisMatrix J K i.2) (e.val i.1))
    (∑ j,a j • ambientAct (actualQAxisMatrix J K j.2) (e.val j.1))=a i
  rw [dotComm,←dotCLM_apply,map_sum]
  simp only [dotCLM_apply,dotSmulLeft,e.property]
  have he (j : Fin k×Fin 4) : (j.1=i.1 ∧ j.2=i.2)↔j=i := Prod.ext_iff.symm
  simp only [he]
  simp [mul_ite]

theorem actualQFrameDimensionBound (J K : CWMatrix n)
    (e : actualQuaternionicFrame J K k) : 4*k≤n+1 := by
  have hs : Function.Surjective (actualQuaternionicFrameAnalysis J K e.val) :=
    fun a=>⟨actualQuaternionicFrameSynthesis J K e.val a,actualQFrameAnalysisSynthesis J K e a⟩
  have hd := LinearMap.finrank_le_finrank_of_injective (show Function.Injective (actualQuaternionicFrameSynthesis J K e.val) from Function.LeftInverse.injective (actualQFrameAnalysisSynthesis J K e))
  simp [Module.finrank_fintype_fun_eq_card,Fintype.card_prod] at hd
  omega

theorem actualQFrameAnalysisInjective (J K : CWMatrix n)
    (e : actualQuaternionicFrame J K k) (hn : n+1=4*k) :
    Function.Injective (actualQuaternionicFrameAnalysis J K e.val) := by
  have hs : Function.Surjective (actualQuaternionicFrameAnalysis J K e.val) :=
    fun a=>⟨actualQuaternionicFrameSynthesis J K e.val a,actualQFrameAnalysisSynthesis J K e a⟩
  have hd : Module.finrank ℝ (Vec (Fin (n+1)))=Module.finrank ℝ (Vec (Fin k×Fin 4)) := by
    simp [Module.finrank_fintype_fun_eq_card,Fintype.card_prod]
    omega
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs

theorem actualQFrameSynthesisAnalysis (J K : CWMatrix n)
    (e : actualQuaternionicFrame J K k) (hn : n+1=4*k) (x : Vec (Fin (n+1))) :
    actualQuaternionicFrameSynthesis J K e.val (actualQuaternionicFrameAnalysis J K e.val x)=x :=
  actualQFrameAnalysisInjective J K e hn
    (actualQFrameAnalysisSynthesis J K e _)

theorem actualQFrameDotAnalysis (J K : CWMatrix n)
    (e : actualQuaternionicFrame J K k) (hn : n+1=4*k) (x y : Vec (Fin (n+1))) :
    dot x y=dot (actualQuaternionicFrameAnalysis J K e.val x) (actualQuaternionicFrameAnalysis J K e.val y) := by
  conv_lhs => rw [←actualQFrameSynthesisAnalysis J K e hn x]
  rw [←dotCLM_apply]
  let c := actualQuaternionicFrameAnalysis J K e.val x
  change dotCLM y (∑ i : Fin k × Fin 4,c i • ambientAct (actualQAxisMatrix J K i.2) (e.val i.1)) = _
  rw [map_sum]
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, dotCLM_apply];rfl

theorem actualQFrameStarting (J K : CWMatrix n)
    (hJ : Skew J) (hK : Skew K) (hJ2 : J*J= -1) (hK2 : K*K= -1)
    (hJK : J*K= -(K*J)) (x : Vec (Fin (n+1))) (hx : OnSphere x)
    (k : ℕ) (hk : 4*(k+1)≤n+1) :
    ∃ e : actualQuaternionicFrame J K (k+1),e.val 0=x := by
  induction k with
  | zero =>
    let e : Fin 1→Vec (Fin (n+1)) := fun _=>x
    refine ⟨⟨e,?_⟩,rfl⟩
    intro i j a b
    have hij : i=j := by omega
    simpa [e,hij] using actualQAxisPair J K hJ hK hJ2 hK2 hJK x hx a b
  | succ k ih =>
    obtain ⟨e,he⟩ := ih (by omega)
    obtain ⟨f,hf⟩ := actualQuaternionicFrameExtend J K hJ hK hJ2 hK2 hJK e (by omega)
    refine ⟨f,?_⟩
    have h := hf (0:Fin (k+1))
    simpa using h.trans he

theorem actualQFrameCompleteStarting (J K : CWMatrix n)
    (hJ : Skew J) (hK : Skew K) (hJ2 : J*J= -1) (hK2 : K*K= -1)
    (hJK : J*K= -(K*J)) (x : Vec (Fin (n+1))) (hx : OnSphere x) :
    ∃ k : ℕ, n+1=4*(k+1) ∧ ∃ e : actualQuaternionicFrame J K (k+1),e.val 0=x := by
  let e : actualQuaternionicFrame J K 1 :=
    ⟨fun _=>x,fun i j a b=>by
      have hij : i=j := Subsingleton.elim _ _
      simpa [hij] using actualQAxisPair J K hJ hK hJ2 hK2 hJK x hx a b⟩
  have hd := actualQFrameDimensionBound J K e
  let k := (n+1)/4-1
  have hk : 4*(k+1)≤n+1 := by dsimp [k];omega
  obtain ⟨f,hf⟩ := actualQFrameStarting J K hJ hK hJ2 hK2 hJK x hx k hk
  have he : n+1=4*(k+1) := by
    by_contra hne
    have hlt : 4*(k+1)<n+1 := lt_of_le_of_ne hk (Ne.symm hne)
    obtain ⟨g,_⟩ := actualQuaternionicFrameExtend J K hJ hK hJ2 hK2 hJK f hlt
    have hh := actualQFrameDimensionBound J K g
    dsimp [k] at hh
    omega
  exact ⟨k,he,f,hf⟩

theorem actualQFrameAxisCoordinate (J K : CWMatrix n) (e : actualQuaternionicFrame J K k)
    (i : Fin k) (a : Fin 4) :
    actualQuaternionicFrameAnalysis J K e.val (ambientAct (actualQAxisMatrix J K a) (e.val i))=
      (fun j=>if j=(i,a) then 1 else 0) := by
  funext j
  change dot (ambientAct (actualQAxisMatrix J K j.2) (e.val j.1))
    (ambientAct (actualQAxisMatrix J K a) (e.val i))=_
  rw [e.property]
  simp [Prod.ext_iff]

theorem actualQFrameAnalysisEquivariantOnAxis (J K : CWMatrix n)
    (hJ : Skew J) (hK : Skew K) (hJ2 : J*J= -1) (hK2 : K*K= -1)
    (hJK : J*K= -(K*J)) (e f : actualQuaternionicFrame J K k)
    (B : CWMatrix n) (hB : B=J ∨ B=K) (i : Fin k) (a : Fin 4) :
    actualQuaternionicFrameAnalysis J K e.val (ambientAct B (ambientAct (actualQAxisMatrix J K a) (e.val i)))=
      actualQuaternionicFrameAnalysis J K f.val (ambientAct B (ambientAct (actualQAxisMatrix J K a) (f.val i))) := by
  have hL := actualQAxisSkewData J K hJ hK hJ2 hK2 hJK
  have hJL : J*(J*K)= -K := by rw [←mul_assoc,hJ2,neg_mul,one_mul]
  have hKL : K*(J*K)=J := by
    rw [thirdAnticommutesRight J K hL.2.2,mul_assoc,hK2,mul_neg,mul_one,neg_neg]
  have htable : ∃ c : Fin 4,∃ s : ℝ,B*actualQAxisMatrix J K a=s • actualQAxisMatrix J K c := by
    rcases hB with rfl|rfl <;> fin_cases a
    · exact ⟨1,1,by simp [actualQAxisMatrix]⟩
    · exact ⟨0,-1,by simp [actualQAxisMatrix,hJ2]⟩
    · exact ⟨3,1,by simp [actualQAxisMatrix]⟩
    · exact ⟨2,-1,by simp [actualQAxisMatrix,hJL]⟩
    · exact ⟨2,1,by simp [actualQAxisMatrix]⟩
    · exact ⟨3,-1,by simp [actualQAxisMatrix,hL.2.2]⟩
    · exact ⟨0,-1,by simp [actualQAxisMatrix,hK2]⟩
    · exact ⟨1,1,by simp [actualQAxisMatrix,hKL]⟩
  obtain ⟨c,s,hs⟩ := htable
  have hact (x : Vec (Fin (n+1))) : ambientAct B (ambientAct (actualQAxisMatrix J K a) x) = s • ambientAct (actualQAxisMatrix J K c) x := by
    change matrixAct B (matrixAct (actualQAxisMatrix J K a) x) = _
    rw [←matrixActMulActual,hs,matrixActSmulActual]; rfl
  rw [hact,hact,map_smul,map_smul,actualQFrameAxisCoordinate,actualQFrameAxisCoordinate]

theorem actualQuaternionicOrthogonalCentralizerTransitive (J K : CWMatrix n)
    (hJ : Skew J) (hK : Skew K) (hJ2 : J*J= -1) (hK2 : K*K= -1)
    (hJK : J*K= -(K*J)) (x y : Vec (Fin (n+1))) (hx : OnSphere x) (hy : OnSphere y) :
    ∃ U : CWMatrix n,Orthogonal U ∧ U*J=J*U ∧ U*K=K*U ∧ ambientAct U x=y := by
  obtain ⟨k,hn,e,he⟩ := actualQFrameCompleteStarting J K hJ hK hJ2 hK2 hJK x hx
  obtain ⟨f,hf⟩ := actualQFrameStarting J K hJ hK hJ2 hK2 hJK y hy k (by omega)
  let R := (actualQuaternionicFrameSynthesis J K f.val).comp (actualQuaternionicFrameAnalysis J K e.val)
  have hRdot (v w : Vec (Fin (n+1))) : dot (R v) (R w)=dot v w := by
    rw [actualQFrameDotAnalysis J K f hn]
    change dot (actualQuaternionicFrameAnalysis J K f.val
      (actualQuaternionicFrameSynthesis J K f.val (actualQuaternionicFrameAnalysis J K e.val v)))
      (actualQuaternionicFrameAnalysis J K f.val
      (actualQuaternionicFrameSynthesis J K f.val (actualQuaternionicFrameAnalysis J K e.val w)))=_
    rw [actualQFrameAnalysisSynthesis,actualQFrameAnalysisSynthesis]
    exact (actualQFrameDotAnalysis J K e hn v w).symm
  have hAxis (i : Fin (k+1)) (a : Fin 4) :
      R (ambientAct (actualQAxisMatrix J K a) (e.val i))=
        ambientAct (actualQAxisMatrix J K a) (f.val i) := by
    apply actualQFrameAnalysisInjective J K f hn
    change actualQuaternionicFrameAnalysis J K f.val
      (actualQuaternionicFrameSynthesis J K f.val (actualQuaternionicFrameAnalysis J K e.val
        (ambientAct (actualQAxisMatrix J K a) (e.val i))))=_
    rw [actualQFrameAnalysisSynthesis,actualQFrameAxisCoordinate,actualQFrameAxisCoordinate]
  have hRcomm (B : CWMatrix n) (hB : B=J ∨ B=K) (v : Vec (Fin (n+1))) :
      R (ambientAct B v)=ambientAct B (R v) := by
    have haxis' (i : Fin (k+1)×Fin 4) :
        R (ambientAct B (ambientAct (actualQAxisMatrix J K i.2) (e.val i.1)))=
          ambientAct B (R (ambientAct (actualQAxisMatrix J K i.2) (e.val i.1))) := by
      apply actualQFrameAnalysisInjective J K f hn
      rw [hAxis]
      change actualQuaternionicFrameAnalysis J K f.val
        (actualQuaternionicFrameSynthesis J K f.val (actualQuaternionicFrameAnalysis J K e.val
          (ambientAct B (ambientAct (actualQAxisMatrix J K i.2) (e.val i.1)))))=_
      rw [actualQFrameAnalysisSynthesis]
      exact actualQFrameAnalysisEquivariantOnAxis J K hJ hK hJ2 hK2 hJK e f B hB i.1 i.2
    let W := navigationWindLinear B
    change R (W v)=W (R v)
    rw [←actualQFrameSynthesisAnalysis J K e hn v]
    change R (W (∑ i : Fin (k+1)×Fin 4,(actualQuaternionicFrameAnalysis J K e.val v) i •
      ambientAct (actualQAxisMatrix J K i.2) (e.val i.1)))=
      W (R (∑ i : Fin (k+1)×Fin 4,(actualQuaternionicFrameAnalysis J K e.val v) i •
      ambientAct (actualQAxisMatrix J K i.2) (e.val i.1)))
    simp only [map_sum,map_smul]
    apply Finset.sum_congr rfl
    intro i hi
    exact congrArg (fun x=> (actualQuaternionicFrameAnalysis J K e.val v) i • x) (haxis' i)
  let U := actualLinearMatrix R
  have hUc (B : CWMatrix n) (hB : B=J ∨ B=K) : U*B=B*U := by
    apply cwMatrixActExt
    intro v
    have hm (P Q : CWMatrix n) : ambientAct (P*Q) v=ambientAct P (ambientAct Q v) := matrixActMulActual _ _ _
    unfold U;rw [hm,hm,actualLinearMatrixAction,actualLinearMatrixAction]
    exact hRcomm B hB v
  refine ⟨U,actualLinearMatrixOrthogonal R hRdot,hUc J (Or.inl rfl),hUc K (Or.inr rfl),?_⟩
  rw [actualLinearMatrixAction]
  have h := hAxis (0:Fin (k+1)) (0:Fin 4)
  have hid (z : Vec (Fin (n+1))) : ambientAct (1:CWMatrix n) z=z := matrixActOne z
  simpa [actualQAxisMatrix,hid,he,hf] using h

end
end HomogeneousRanders
