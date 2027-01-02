import HomogeneousRanders.ActualSpin9BaseCW
import HomogeneousRanders.ActualArbitraryIsometryJacobi

namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped Matrix BigOperators

theorem spin9Rotation_transpose {a b:Vec (Fin 9)} (h:dot a b=0) (t:ℝ):
    (spin9SimpleRotation a b t).transpose=spin9SimpleRotation a b (-t):=by
  unfold spin9SimpleRotation
  rw [Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_smul,Matrix.transpose_one,spin9Bivector_skew h,
    Real.cos_neg,Real.sin_neg,smul_neg,neg_smul]

theorem spin9Rotation_orthogonal {a b:Vec (Fin 9)} (ha:dot a a=1) (hb:dot b b=1) (hab:dot a b=0) (t:ℝ):
    (spin9SimpleRotation a b t).transpose*spin9SimpleRotation a b t=1:=by
  rw [spin9Rotation_transpose hab]
  unfold spin9SimpleRotation
  rw [Real.cos_neg,Real.sin_neg,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add]
  simp_rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,smul_smul]
  rw [spin9Bivector_square ha hb hab,smul_neg]
  have H:Real.cos t*Real.sin t+(-Real.sin t)*Real.cos t=0:=by ring
  rw [add_assoc,←add_assoc ((Real.cos t*Real.sin t) • spin9Bivector a b) _,←add_smul,H,zero_smul,zero_add,
    ←sub_eq_add_neg,←sub_smul]
  have hTr:Real.cos t*Real.cos t-(-Real.sin t)*Real.sin t=1:=by nlinarith [Real.sin_sq_add_cos_sq t]
  rw [hTr,one_smul]

def Spin9Generated (A:Matrix Spin9Index Spin9Index ℝ):Prop:=
  ∃ L:List (Matrix Spin9Index Spin9Index ℝ),
    (∀ B∈L,∃ a b:Vec (Fin 9),dot a a=1 ∧ dot b b=1 ∧ dot a b=0 ∧ ∃ t:ℝ,B=spin9SimpleRotation a b t) ∧ L.prod=A

theorem spin9Generated_one:Spin9Generated 1:=⟨[],by simp⟩

theorem spin9Generated_mul {A B:Matrix Spin9Index Spin9Index ℝ}
    (hA:Spin9Generated A) (hB:Spin9Generated B):Spin9Generated (A*B):=by
  obtain ⟨L,hL,rfl⟩:=hA;obtain ⟨M,hM,rfl⟩:=hB
  exact ⟨L++M,fun X h=>by rcases List.mem_append.mp h with h|h;exact hL _ h;exact hM _ h,List.prod_append⟩

theorem spin9Generated_rotation (a b:Vec (Fin 9)) (ha:dot a a=1) (hb:dot b b=1) (hab:dot a b=0) (t:ℝ):
    Spin9Generated (spin9SimpleRotation a b t):=by
  refine ⟨[spin9SimpleRotation a b t],?_,by simp⟩
  intro B h;rw [List.mem_singleton] at h;exact ⟨a,b,ha,hb,hab,t,h⟩

theorem spin9Generated_transpose {A:Matrix Spin9Index Spin9Index ℝ} (hA:Spin9Generated A):Spin9Generated A.transpose:=by
  obtain ⟨L,hL,rfl⟩:=hA
  induction L with
  | nil => simpa using spin9Generated_one
  | cons B L ih =>
    have hB:=hL B (by simp)
    obtain ⟨a,b,ha,hb,hab,t,rfl⟩:=hB
    rw [List.prod_cons,Matrix.transpose_mul,spin9Rotation_transpose hab]
    exact spin9Generated_mul (ih (fun C hC=>hL C (by simp [hC]))) (spin9Generated_rotation a b ha hb hab (-t))

theorem spin9Generated_orthogonal {A:Matrix Spin9Index Spin9Index ℝ} (hA:Spin9Generated A):A.transpose*A=1:=by
  obtain ⟨L,hL,rfl⟩:=hA
  induction L with
  | nil => simp
  | cons B L ih =>
    obtain ⟨a,b,ha,hb,hab,t,hB⟩:=hL B (by simp)
    have hO:B.transpose*B=1:=by rw [hB];exact spin9Rotation_orthogonal ha hb hab t
    rw [List.prod_cons,Matrix.transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc B.transpose B,hO,Matrix.one_mul]
    exact ih (fun C hC=>hL C (by simp [hC]))

theorem spin9Generated_orthogonal_right {A:Matrix Spin9Index Spin9Index ℝ} (hA:Spin9Generated A):A*A.transpose=1:=by
  simpa using spin9Generated_orthogonal (spin9Generated_transpose hA)

theorem spin9Generated_pairing {A:Matrix Spin9Index Spin9Index ℝ} (hA:Spin9Generated A) (x y:Vec Spin9Index):
    dot (A.mulVec x) (A.mulVec y)=dot x y:=by
  have hO:=spin9Generated_orthogonal hA
  rw [sphereMatrix_dot_transpose,Matrix.mulVec_mulVec,hO,Matrix.one_mulVec]

theorem spin9Generated_metric (F:SphereMetric Spin9Index) (hF:Spin9StandardInvariant F)
    {A:Matrix Spin9Index Spin9Index ℝ} (hA:Spin9Generated A) (x y:Vec Spin9Index) (hx:OnSphere x) (hy:Tangent x y):
    F.F (A.mulVec x) (A.mulVec y)=F.F x y:=by
  obtain ⟨L,hL,rfl⟩:=hA
  induction L with
  | nil => simp
  | cons B L ih =>
    have hG:Spin9Generated L.prod:=⟨L,fun C h=>hL C (by simp [h]),rfl⟩
    obtain ⟨a,b,ha,hb,hab,t,hB⟩:=hL B (by simp)
    rw [List.prod_cons,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,hB]
    have H:=hF a b ha hb hab t (L.prod.mulVec x) (L.prod.mulVec y)
      (by unfold OnSphere;rw [spin9Generated_pairing hG];exact hx)
      (by unfold Tangent;rw [spin9Generated_pairing hG];exact hy)
    rw [H]
    exact ih (fun C h=>hL C (by simp [h]))

def spin9MatrixLinear (A:Matrix Spin9Index Spin9Index ℝ):Vec Spin9Index→ₗ[ℝ]Vec Spin9Index where
  toFun:=A.mulVec
  map_add':=fun _ _=>Matrix.mulVec_add _ _ _
  map_smul':=fun _ _=>Matrix.mulVec_smul _ _ _

def spin9Diffeomorphism (A:Matrix Spin9Index Spin9Index ℝ) (hA:Spin9Generated A):SphereDiffeomorphism Spin9Index where
  f:=A.mulVec
  inv:=A.transpose.mulVec
  smoothF:=(spin9MatrixLinear A).toContinuousLinearMap.contDiff
  smoothInv:=(spin9MatrixLinear A.transpose).toContinuousLinearMap.contDiff
  intoSphere:=fun x hx=>by unfold OnSphere;rw [spin9Generated_pairing hA];exact hx
  invIntoSphere:=fun x hx=>by unfold OnSphere;rw [spin9Generated_pairing (spin9Generated_transpose hA)];exact hx
  leftInverse:=fun x hx=>by rw [Matrix.mulVec_mulVec,spin9Generated_orthogonal hA,Matrix.one_mulVec]
  rightInverse:=fun x hx=>by rw [Matrix.mulVec_mulVec,spin9Generated_orthogonal_right hA,Matrix.one_mulVec]

theorem spin9Diffeomorphism_isometry (F:SphereMetric Spin9Index) (hF:Spin9StandardInvariant F)
    (A:Matrix Spin9Index Spin9Index ℝ) (hA:Spin9Generated A):MetricIsometry F (spin9Diffeomorphism A hA):=by
  intro x y hx hy
  have hD:fderiv ℝ (spin9Diffeomorphism A hA).f x y=A.mulVec y:=
    congrArg (fun L:Vec Spin9Index→L[ℝ]Vec Spin9Index=>L y) (spin9MatrixLinear A).toContinuousLinearMap.fderiv
  rw [hD]
  exact spin9Generated_metric F hF hA x y hx hy

theorem spin9Rotation_base_formula {a b:Vec (Fin 9)} (x:Vec Spin9Index) (t:ℝ):
    (spin9SimpleRotation a b t).mulVec x=Real.cos t • x+Real.sin t • ((spin9Bivector a b).mulVec x):=by
  unfold spin9SimpleRotation
  rw [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]

theorem spin9_generated_transitive_base (y:Vec Spin9Index) (hy:OnSphere y):
    ∃ A:Matrix Spin9Index Spin9Index ℝ,Spin9Generated A ∧ A.mulVec spin9Base=y:=by
  let x:=spin9Base
  have hx:=spin9_base_unit
  let a:=dot x y
  have hA:|a|≤1:=by
    have H:=roundDotSelfNonneg (y-a • x)
    rw [dotSubLeft,dotSubRight,dotSubRight,dotSmulLeft,dotSmulRight,dotSmulRight,dotSmulLeft,
      hx,hy,dotSwapActual y x] at H
    change 0≤1-a*a-(a*a-a*(a*1)) at H
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  by_cases hs:|a|=1
  · rcases (show dot x y=1 ∨ dot x y= -1 from by change |dot x y|=1 at hs; rcases le_total 0 (dot x y) with h|h; exact Or.inl ((abs_of_nonneg h).symm.trans hs); right; rw [abs_of_nonpos h] at hs; linarith) with ha|ha
    · have he:y=x:=by
        have H:dot (y-x) (y-x)=0:=by rw [dotSubLeft,dotSubRight,dotSubRight,hy,hx,dotSwapActual y x,ha];ring
        exact sub_eq_zero.mp (roundDotSelfZero _ H)
      exact ⟨1,spin9Generated_one,by simp [he,x]⟩
    · have he:y= -x:=by
        have H:dot (y+x) (y+x)=0:=by rw [dotAddLeft,dotAddRight,dotAddRight,hx,hy,dotSwapActual y x,ha];ring
        exact eq_neg_of_add_eq_zero_left (roundDotSelfZero _ H)
      let u:Vec (Fin 8):=fun i=>if i=1 then 1 else 0
      let n:=spin9Join u 0
      have hn:Tangent spin9Base n:=by unfold Tangent spin9Base n;rw [spin9_join_dot];simp [u,spin9UpperBase,dot]
      have hN:dot n n=1:=by unfold n;rw [spin9_join_dot];simp [u,dot]
      obtain ⟨p,q,hp,hq,hpq,hmap⟩:=spin9_CW_at_base n hn hN
      exact ⟨spin9SimpleRotation p q Real.pi,spin9Generated_rotation p q hp hq hpq _,
        by rw [spin9Rotation_base_formula,Real.cos_pi,Real.sin_pi,zero_smul,add_zero,neg_one_smul,he]⟩
  · have hlt:|a|<1:=lt_of_le_of_ne hA hs
    let r:=Real.sqrt (1-a^2)
    have hr:0<r:=Real.sqrt_pos.2 (by nlinarith [abs_lt.mp hlt])
    have hr2:r^2=1-a^2:=Real.sq_sqrt (by nlinarith [abs_lt.mp hlt])
    let n:=r⁻¹ • (y-a • x)
    have hn:Tangent x n:=by unfold Tangent n;rw [dotSmulRight,dotSubRight,dotSmulRight,hx];change r⁻¹*(a-a*1)=0;ring
    have hN:dot n n=1:=by
      unfold n;rw [dotSmulLeft,dotSmulRight,dotSubLeft,dotSubRight,dotSubRight,dotSmulLeft,dotSmulRight,dotSmulRight,dotSmulLeft,
        hx,hy,dotSwapActual y x]
      change r⁻¹*(r⁻¹*(1-a*a-(a*a-a*(a*1))))=1
      field_simp [hr.ne'];nlinarith
    obtain ⟨p,q,hp,hq,hpq,hmap⟩:=spin9_CW_at_base n hn hN
    let t:=Real.arccos a
    have hcos:Real.cos t=a:=Real.cos_arccos (abs_le.mp hA).1 (abs_le.mp hA).2
    have hsin:Real.sin t=r:=Real.sin_arccos a
    refine ⟨spin9SimpleRotation p q t,spin9Generated_rotation p q hp hq hpq t,?_⟩
    rw [spin9Rotation_base_formula,hmap,hcos,hsin]
    change a • x+r • (r⁻¹ • (y-a • x))=y
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul];abel

theorem spin9Standard_homogeneous (F:SphereMetric Spin9Index) (hF:Spin9StandardInvariant F):
    Homogeneous F:=by
  intro x y hx hy
  obtain ⟨A,hA,hAx⟩:=spin9_generated_transitive_base x hx
  obtain ⟨B,hB,hBy⟩:=spin9_generated_transitive_base y hy
  let C:=B*A.transpose
  have hC:=spin9Generated_mul hB (spin9Generated_transpose hA)
  refine ⟨spin9Diffeomorphism C hC,spin9Diffeomorphism_isometry F hF C hC,?_⟩
  change C.mulVec x=y
  unfold C
  rw [←Matrix.mulVec_mulVec,←hAx,Matrix.mulVec_mulVec _ A.transpose A,spin9Generated_orthogonal hA,Matrix.one_mulVec,hBy]

end
end HomogeneousRanders
