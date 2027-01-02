import HomogeneousRanders.ActualQuaternionicNavigationReduction
import HomogeneousRanders.ActualComplexNavigationReduction
import HomogeneousRanders.ActualSpin9Rigidity
import HomogeneousRanders.ActualSphereActionRoundRigidity
import HomogeneousRanders.ActualSpherePullbackHomogeneous
import HomogeneousRanders.ActualReindexHomogeneous

/-! Exact dependency boundary for the classical transitive compact
Lie group theorem quoted in the original manuscript. All standard
action conclusions below are constructed from the actual metrics.
The standalone proposition ClassicalSphereActionReductionGoal is
NOT an axiom, instance, theorem, or verified dependency: proving
it requires the classical effective compact Lie sphere-action
classification and the smooth equivariant conjugacy theorem. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

/-- The concrete outcomes of the classical action classification.
The first alternative describes a genuine orthogonal action with
transitive isotropy, not a postulated round metric. -/
def ActualStandardSpherePresentation (m : ℕ) (F : SphereMetric (Fin (m+1))) : Prop :=
  (∃ G : Matrix (Fin (m+1)) (Fin (m+1)) ℝ→Prop,
    ActualRoundIsotropyAction G ∧ ActualRoundActionInvariant G F) ∨
  (∃ k : ℕ,1≤k ∧ m=4*k-1 ∧
    ∃ e : Fin (m+1)≃QIndex k,SpInvariant (actualReindexedMetric F e)) ∨
  (∃ l : ℕ,2≤l ∧ m=2*l-1 ∧
    ∃ special : Bool,(special=true→3≤l) ∧
    ∃ e : Fin (m+1)≃CIndex l,ComplexStandardInvariant special (actualReindexedMetric F e)) ∨
  (m=15 ∧ ∃ e : Fin (m+1)≃Spin9Index,Spin9StandardInvariant (actualReindexedMetric F e))

/-- The exact separate remaining classical theorem. Its conclusion
is a geometric presentation, not scalar or constant flag curvature,
not Randers support, and not the target classification theorem. -/
def ClassicalSphereActionReductionGoal : Prop :=
  ∀ m : ℕ,1<m→∀ F : SphereMetric (Fin (m+1)),Homogeneous F→
    ∃ D : SphereDiffeomorphism (Fin (m+1)),
      ActualStandardSpherePresentation m (actualSpherePullbackMetric F D)

theorem actualConstantFlagValueUnique {m : ℕ}
    (hm : 1<m) (F : SphereMetric (Fin (m+1))) (a b : ℝ)
    (ha : ConstantFlag m F a) (hb : ConstantFlag m F b) : a=b := by
  let x := localBasis (0:Fin (m+1))
  have hx : OnSphere x := by simp [OnSphere,x,dot,localBasis]
  obtain ⟨C,q,hq,hxq⟩ := ha.1 x hx
  let v := localBasis (⟨0,by omega⟩ : Fin m)
  have hv : v≠0 := by
    intro h
    have hh := congrFun h (⟨0,by omega⟩ : Fin m)
    simp [v,localBasis] at hh
  obtain ⟨u,hu,hn⟩ := positiveNormalExists (by omega : 2≤m) (gMatrix (chartEnergy F C) q v) v hv
    (fun u hu=>actualChartMatrixPositive F C q v u hq hv hu)
  have hA := ha.2 C q v hq hv u hn
  have hB := hb.2 C q v hq hv u hn
  have huP := actualChartMatrixPositive F C q v u hq hv hu
  have hvP := F.positive (C.X q) (fderiv ℝ C.X q v)
    (C.sphereImage q hq) (C.tangentImage q hq v) (chartTangentNonzero C q v hq hv)
  have hL : 0<2*chartEnergy F C q v := by unfold chartEnergy energy;positivity
  have hprod : (a-b)*(2*chartEnergy F C q v)*bilinear (gMatrix (chartEnergy F C) q v) u u=0 := by
    linear_combination hB-hA
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right huP.ne')).resolve_right hL.ne')

theorem actualStandardSphereScalarClassification (m : ℕ) (hm : 1<m)
    (F : SphereMetric (Fin (m+1))) (hH : Homogeneous F)
    (hP : ActualStandardSpherePresentation m F) (hK : ScalarFlag m F) :
    ∃ s>0,∃ A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ, ∃ b : ℝ,
      ConstantFlag m F (s^2) ∧ Skew A ∧ ConstantLength A b ∧ 0≤b ∧ b<1 ∧
      ∀ x p,OnSphere x→Tangent x p→support F.F x p=s*(roundLength p+dot p (ambientAct A x)) := by
  rcases hP with ⟨G,hG,hI⟩|⟨k,hk,hmk,e,hI⟩|⟨l,hl,hml,special,hls,e,hI⟩|⟨hm15,e,hI⟩
  · let x := localBasis (0:Fin (m+1))
    let p := localBasis (⟨1,by omega⟩:Fin (m+1))
    have hx : OnSphere x := by simp [OnSphere,x,dot,localBasis]
    have hp : OnSphere p := by simp [OnSphere,p,dot,localBasis]
    have ht : Tangent x p := by
      have hn : (0:Fin (m+1)) ≠ ⟨1,by omega⟩ := by intro h; have hval := congrArg Fin.val h; simp at hval
      simp [Tangent,x,p,dot,localBasis,Ne.symm hn]
    obtain ⟨s,hs,hW,hC⟩ := actualRoundIsotropy_scalarFlag G hG F hI hK.1 x p hx hp ht
    refine ⟨s,hs,0,0,hC,by simp [Skew],by simp [ConstantLength],le_rfl,by norm_num,?_⟩
    intro x p hx hp
    rw [hW x p hx hp]
    simp [ambientAct,dot]
  · subst m
    let Q := actualReindexedMetric F e
    have hKQ := actualReindexScalarFlag F e hK
    obtain ⟨s,hs,A,b,hC,hA,hB,hb0,hb1,hW⟩ := actualQuaternionicScalarNavigation hk Q hI hKQ e.symm
    have hCF := actualReindexConstantFlag Q e.symm (s^2) hC
    rw [actualReindexedMetricInverse] at hCF hW
    exact ⟨s,hs,A,b,hCF,hA,hB,hb0,hb1,hW⟩
  · subst m
    let Q := actualReindexedMetric F e
    have hKQ := actualReindexScalarFlag F e hK
    have hHQ := actualReindexHomogeneous F e hH
    obtain ⟨s,hs,A,b,hC,hA,hB,hb0,hb1,hW⟩ := actualComplexScalarNavigation hl special hls Q hI hHQ hKQ e.symm
    have hCF := actualReindexConstantFlag Q e.symm (s^2) hC
    rw [actualReindexedMetricInverse] at hCF hW
    exact ⟨s,hs,A,b,hCF,hA,hB,hb0,hb1,hW⟩
  · subst m
    let Q := actualReindexedMetric F e
    have hKQ := actualReindexScalarFlag F e hK
    obtain ⟨s,hs,hW,hC⟩ := spin9_actual_scalar_constant_flag Q hI hKQ
    have hCF := actualReindexConstantFlag Q e.symm (s^2) hC
    rw [actualReindexedMetricInverse] at hCF
    refine ⟨s,hs,0,0,hCF,by simp [Skew],by simp [ConstantLength],le_rfl,by norm_num,?_⟩
    intro x p hx hp
    let E := actualVecReindex e
    have hx' : OnSphere (E x) := by unfold OnSphere;rw [actualVecReindexDot];exact hx
    have hp' : Tangent (E x) (E p) := by unfold Tangent;rw [actualVecReindexDot];exact hp
    have h := actualReindexSupport F e x p
    change support Q.F (E x) (E p)=support F.F x p at h
    rw [hW _ _ hx' hp'] at h
    rw [←h]
    have hlen : roundLength (E p) = roundLength p := by unfold roundLength; rw [actualVecReindexDot]
    rw [hlen];simp [ambientAct,dot]

theorem actualStandardSphereConstantClassification (m : ℕ) (hm : 1<m)
    (F : SphereMetric (Fin (m+1))) (hH : Homogeneous F)
    (hP : ActualStandardSpherePresentation m F) (hK : ConstantFlag m F 1) :
    ∃ A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ, ∃ b : ℝ,
      Skew A ∧ ConstantLength A b ∧ 0≤b ∧ b<1 ∧ NavigationSupport F.F A := by
  obtain ⟨s,hs,A,b,hC,hA,hB,hb0,hb1,hW⟩ :=
    actualStandardSphereScalarClassification m hm F hH hP (constantFlagToScalar F 1 hK)
  have hs2 := actualConstantFlagValueUnique hm F (s^2) 1 hC hK
  have hs1 : s=1 := by nlinarith
  refine ⟨A,b,hA,hB,hb0,hb1,?_⟩
  intro x p hx hp
  rw [hW x p hx hp,hs1,one_mul]

/-- Exact conditional reduction of Theorems 2 and 3 to the
separate classical action-presentation theorem. No global
classification theorem is asserted until hClass is proved. -/
theorem actualScalarClassificationReduction
    (hClass : ClassicalSphereActionReductionGoal) : ScalarClassificationGoal := by
  intro m hm F hH hK
  obtain ⟨D,hP⟩ := hClass m hm F hH
  let G := actualSpherePullbackMetric F D
  have hG := (actualPullbackHomogeneousIff F D).mpr hH
  have hKG := (actualPullbackScalarFlagIff (n:=m) F D).mpr hK
  obtain ⟨s,hs,A,b,hC,hA,hB,hb0,hb1,hW⟩ :=
    actualStandardSphereScalarClassification m hm G hG hP hKG
  refine ⟨s,D,A,b,hs,(actualPullbackConstantFlagIff (n:=m) F D (s^2)).mp hC,hA,hB,hb0,hb1,?_⟩
  intro x p hx hp
  rw [←actualSpherePullbackMetricSupport F D x p hx]
  exact hW x p hx hp

theorem actualConstantClassificationReduction
    (hClass : ClassicalSphereActionReductionGoal) : ConstantClassificationGoal := by
  intro m hm F hH hK
  obtain ⟨D,hP⟩ := hClass m hm F hH
  let G := actualSpherePullbackMetric F D
  have hG := (actualPullbackHomogeneousIff F D).mpr hH
  have hKG := (actualPullbackConstantFlagIff (n:=m) F D 1).mpr hK
  obtain ⟨A,b,hA,hB,hb0,hb1,hW⟩ := actualStandardSphereConstantClassification m hm G hG hP hKG
  refine ⟨D,A,b,hA,hB,hb0,hb1,?_⟩
  intro x p hx hp
  rw [←actualSpherePullbackMetricSupport F D x p hx]
  exact hW x p hx hp

end
end HomogeneousRanders
