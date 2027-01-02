import HomogeneousRanders.ActualStandardOrbitLocalFactor

/-! A faithful compact transitive orthogonal matrix group has
a genuine full-rank local standard-sphere orbit parameter.
Kernel directions of the Lie algebra are actual stabilizer
exponentials. Complementary directions have injective
derivative; the local group factorization and open orbit map
show their image is a neighborhood, hence the derivative is
surjective by the proved finite-dimensional rank lemma. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
private abbrev orbitFullRankEndMonoid (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Monoid (E→L[ℝ]E) := inferInstance
local instance orbitFullRankEndMonoidInst (m : ℕ) : Monoid (Vec (Fin m)→L[ℝ]Vec (Fin m)) :=
  orbitFullRankEndMonoid (Vec (Fin m))

private abbrev orbitFullRankEndRing (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedRing (E→L[ℝ]E) := inferInstance
local instance orbitFullRankEndRingInst (m : ℕ) : NormedRing (Vec (Fin m)→L[ℝ]Vec (Fin m)) :=
  orbitFullRankEndRing (Vec (Fin m))

private abbrev orbitFullRankEndAlg (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAlgebra ℝ (E→L[ℝ]E) := inferInstance
local instance orbitFullRankEndAlgInst (m : ℕ) : NormedAlgebra ℝ (Vec (Fin m)→L[ℝ]Vec (Fin m)) :=
  orbitFullRankEndAlg (Vec (Fin m))

private abbrev orbitFullRankEndComplete (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    CompleteSpace (E→L[ℝ]E) := inferInstance
local instance orbitFullRankEndCompleteInst (m : ℕ) : CompleteSpace (Vec (Fin m)→L[ℝ]Vec (Fin m)) :=
  orbitFullRankEndComplete (Vec (Fin m))

private abbrev orbitFullRankEndFinite (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    FiniteDimensional ℝ (E→L[ℝ]E) := inferInstance
local instance orbitFullRankEndFiniteInst (m : ℕ) : FiniteDimensional ℝ (Vec (Fin m)→L[ℝ]Vec (Fin m)) :=
  orbitFullRankEndFinite (Vec (Fin m))

variable {n : ℕ}
local notation "V" => Vec (Fin (n+1))
variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MulAction K (RoundSphereType n)] [ContinuousSMul K (RoundSphereType n)]
  (φ : K→* (Vec (Fin (n+1))→L[ℝ]Vec (Fin (n+1)))ˣ) (hφ : Continuous φ) (hFaith : Injective φ)

def actualStandardOrbitMatrixEmbedding : ActualFiniteMatrixEmbedding K where
  A := V→L[ℝ]V
  φ := φ
  continuousφ := hφ
  injectiveφ := hFaith

set_option linter.unusedVariables false in
include hφ hFaith in
theorem actualStandardOrbitFullRankSmoothSection
    (hAct : ∀ g x,(g • x : RoundSphereType n).val=(φ g).val x.val)
    (hTrans : ∀ x y : RoundSphereType n,∃ g:K,g • x=y)
    (x : RoundSphereType n) :
    ∃ s : ℝ,∃ hs : s*s=1,∃ g : Vec (Fin n)→K,
      g 0=1 ∧ Continuous g ∧ ContDiff ℝ ∞ (fun z=>(φ (g z)).val) ∧
      (∀ᶠ z in nhds (0:Vec (Fin n)),(g z • x : RoundSphereType n).val∈actualStereoDomain s) ∧
      ContDiffAt ℝ ∞ (fun z=>actualStereoY s ((φ (g z)).val x.val)) 0 ∧
      Injective (fderiv ℝ (fun z=>actualStereoY s ((φ (g z)).val x.val)) 0) := by
  let D := actualStandardOrbitMatrixEmbedding φ hφ hFaith
  let L : Submodule ℝ (V→L[ℝ]V) := actualMatrixGroupDirections D
  let eval : L→L[ℝ]V := (ContinuousLinearMap.apply ℝ V x.val).comp L.subtypeL
  let Z := LinearMap.ker eval.toLinearMap
  obtain ⟨P,hP⟩ := Submodule.exists_isCompl Z
  have hP' : IsCompl P Z := hP.symm
  obtain ⟨s,hs,hxs⟩ := actualStereoTwoCover x
  let f := fun z : P=>actualStereoY s (NormedSpace.exp ℝ z.val.val x.val)
  have hf0 : f 0=actualStereoY s x.val := by simp [f,NormedSpace.exp_zero]
  have hE : ContDiff ℝ ∞ (fun z : P=>NormedSpace.exp ℝ z.val.val x.val) :=
    (ContinuousLinearMap.apply ℝ V x.val).contDiff.comp
      (actualMatrixExp_smooth.comp (L.subtypeL.contDiff.comp P.subtypeL.contDiff))
  have hExp0 : NormedSpace.exp ℝ ((0:P).val.val) x.val=x.val := by
    simp [NormedSpace.exp_zero]
  have hf : ContDiffAt ℝ ∞ f 0 := by
    have hS : ContDiffAt ℝ ∞ (actualStereoY s) (NormedSpace.exp ℝ ((0:P).val.val) x.val) := by
      rw [hExp0]
      exact actualStereoYSmoothAt s x.val hxs
    exact ContDiffAt.fun_comp (f:=fun z : P=>NormedSpace.exp ℝ z.val.val x.val)
      (g:=actualStereoY s) 0 hS hE.contDiffAt
  let J := (fderiv ℝ (actualStereoY s) x.val).comp (eval.comp P.subtypeL)
  have hDer : HasFDerivAt f J 0 := by
    let T : P→L[ℝ](V→L[ℝ]V) := L.subtypeL.comp P.subtypeL
    have he0 : HasFDerivAt (NormedSpace.exp ℝ : (V→L[ℝ]V)→(V→L[ℝ]V))
        (1:(V→L[ℝ]V)→L[ℝ](V→L[ℝ]V)) (T 0) := by
      rw [map_zero]
      exact hasFDerivAt_exp_zero
    have he := he0.comp (0:P) T.hasFDerivAt
    have h := (ContinuousLinearMap.apply ℝ V x.val).hasFDerivAt.comp (0:P) he
    have h' : HasFDerivAt (fun z : P=>NormedSpace.exp ℝ z.val.val x.val)
        (eval.comp P.subtypeL) 0 := by
      apply h.congr_fderiv
      ext z
      rfl
    have hd : HasFDerivAt (actualStereoY s) (fderiv ℝ (actualStereoY s) x.val)
        (NormedSpace.exp ℝ ((0:P).val.val) x.val) := by
      rw [hExp0]
      exact ((actualStereoYSmoothAt s x.val hxs).differentiableAt (by simp)).hasFDerivAt
    exact HasFDerivAt.comp (f:=fun z : P=>NormedSpace.exp ℝ z.val.val x.val)
      (g:=actualStereoY s) (0:P) hd h'
  have hTan : ∀ z : L,Tangent x.val (eval z) := by
    intro z
    let c := fun r : ℝ=>NormedSpace.exp ℝ (r • z.val) x.val
    have hC0 : c 0=x.val := by simp [c,NormedSpace.exp_zero]
    have hC : HasDerivAt c (eval z) 0 := by
      have h := actualLinearExpApplyDerivative z.val x.val 0
      simpa [c,eval,NormedSpace.exp_zero] using h
    have hunit : ∀ r,OnSphere (c r) := by
      intro r
      have he := actualMatrixGroupExp_value D (r • z)
      change (φ (actualMatrixGroupExp D (r • z))).val=NormedSpace.exp ℝ (r • z.val) at he
      have hx := hAct (actualMatrixGroupExp D (r • z)) x
      rw [he] at hx
      rw [show c r=(actualMatrixGroupExp D (r • z) • x : RoundSphereType n).val from hx.symm]
      exact (actualMatrixGroupExp D (r • z) • x : RoundSphereType n).property
    have hd := dotCurveDerivativeActual c c 0 _ _ hC hC
    rw [show (fun r=>dot (c r) (c r))=fun _=>(1:ℝ) from funext hunit] at hd
    have hzero := hd.unique (hasDerivAt_const (0:ℝ) (1:ℝ))
    rw [hC0,dotComm (eval z) x.val] at hzero
    exact show dot x.val (eval z)=0 by linarith
  have hInject : Injective J := by
    intro u v huv
    have h0 : J (u-v)=0 := by rw [map_sub,huv,sub_self]
    let z := eval (P.subtypeL (u-v))
    have hz : Tangent x.val z := hTan _
    have he : fderiv ℝ (actualStereoY s) x.val z=0 := h0
    have hX := actualStereoDifferentialRightInverse s hs (actualStereoY s x.val) z
      (by rwa [actualStereoRightInverse s hs x.val x.property hxs])
    rw [actualStereoRightInverse s hs x.val x.property hxs,he,map_zero] at hX
    have hZ : (u-v).val∈Z := hX.symm
    have hp := (u-v).property
    have hZero := Submodule.disjoint_def.mp hP'.disjoint _ hp hZ
    exact sub_eq_zero.mp (Subtype.ext hZero)
  have hOpen : ∀ U∈nhds (0:P),f '' U∈nhds (f 0) := by
    intro U hU
    obtain ⟨W,hW,hFactor⟩ := actualMatrixGroupLocalComplementFactor D P Z hP' U hU
    obtain ⟨O,hOW,hOo,hO1⟩ := mem_nhds_iff.mp hW
    let OX := (fun g : K=>g • x) '' O
    have hOX : IsOpen OX := actualCompactOrbitMapOpen x hTrans _ hOo
    have hxO : x∈OX := ⟨1,hO1,one_smul K x⟩
    have hNear : ∀ᶠ r in nhds (f 0),actualStereoPointMap s hs r∈OX :=
      (actualStereoPointMap_openEmbedding s hs).continuous.continuousAt.eventually
        (by rw [hf0,show actualStereoPointMap s hs (actualStereoY s x.val)=x from
          Subtype.ext (actualStereoRightInverse s hs x.val x.property hxs)];exact hOX.mem_nhds hxO)
    filter_upwards [hNear] with r hr
    obtain ⟨g,hg,he⟩ := hr
    obtain ⟨u,hu,v,hgv⟩ := hFactor g (hOW hg)
    let u₀ : V→L[ℝ]V := u.val.val
    let v₀ : V→L[ℝ]V := v.val.val
    have hv0 : v₀ x.val=0 := v.property
    have hvExp := actualLinearExpFixesKernel v₀ x.val hv0 1
    rw [one_smul] at hvExp
    have huVal : (φ (actualMatrixGroupExp D u.val)).val=NormedSpace.exp ℝ u₀ :=
      actualMatrixGroupExp_value D u.val
    have hvVal : (φ (actualMatrixGroupExp D v.val)).val=NormedSpace.exp ℝ v₀ :=
      actualMatrixGroupExp_value D v.val
    have he' : (actualStereoPointMap s hs r).val=(NormedSpace.exp ℝ u₀) x.val := by
      rw [←he,hAct,hgv,map_mul,Units.val_mul,huVal,hvVal,ContinuousLinearMap.mul_apply,hvExp]
    refine ⟨u,hu,?_⟩
    unfold f
    rw [←he']
    exact actualStereoLeftInverse s hs r
  have hSurj : Surjective J := by
    rw [←hDer.fderiv]
    exact actualInjectiveDerivativeOpenGermSurjective f 0 (hf.of_le (WithTop.coe_le_coe.mpr (le_top : (1:ℕ∞) ≤ ⊤))) (by rwa [hDer.fderiv]) hOpen
  let B := (LinearEquiv.ofBijective J.toLinearMap ⟨hInject,hSurj⟩).toContinuousLinearEquiv
  let g := fun z : Vec (Fin n)=>actualMatrixGroupExp D (B.symm z).val
  have hg0 : g 0=1 := by
    apply D.injectiveφ
    apply Units.ext
    simp [g,actualMatrixGroupExp_value,NormedSpace.exp_zero]
  have he : (fun z=>actualStereoY s ((φ (g z)).val x.val))=f∘B.symm := by
    funext z
    change actualStereoY s ((φ (actualMatrixGroupExp D (B.symm z).val)).val x.val)=_
    have hVal : (φ (actualMatrixGroupExp D (B.symm z).val)).val=
        NormedSpace.exp ℝ ((B.symm z).val.val : V→L[ℝ]V) :=
      actualMatrixGroupExp_value D (B.symm z).val
    rw [hVal]
    rfl
  have hC : ContDiffAt ℝ ∞ (f∘B.symm) (0:Vec (Fin n)) := by
    have hFB : ContDiffAt ℝ ∞ f (B.symm 0) := by rw [map_zero]; exact hf
    exact hFB.comp 0 B.symm.contDiff.contDiffAt
  have heD : fderiv ℝ (f∘B.symm) (0:Vec (Fin n))=ContinuousLinearMap.id ℝ (Vec (Fin n)) := by
    have hD' : HasFDerivAt f J (B.symm 0) := by rw [map_zero]; exact hDer
    have h := HasFDerivAt.comp (f:=fun z : Vec (Fin n)=>B.symm z) (g:=f)
      0 hD' B.symm.hasFDerivAt
    rw [h.fderiv]
    apply ContinuousLinearMap.ext
    intro z
    exact B.apply_symm_apply z
  have hg : Continuous g := (actualMatrixGroupExp_continuous D).comp
    (continuous_subtype_val.comp B.symm.continuous)
  have hgS : ContDiff ℝ ∞ (fun z=>(φ (g z)).val) := by
    have he : (fun z=>(φ (g z)).val)=fun z=>NormedSpace.exp ℝ (B.symm z).val.val :=
      funext (fun z=>actualMatrixGroupExp_value D (B.symm z).val)
    rw [he]
    exact actualMatrixExp_smooth.comp (L.subtypeL.contDiff.comp (P.subtypeL.contDiff.comp B.symm.contDiff))
  refine ⟨s,hs,g,hg0,hg,hgS,?_,he ▸ hC,?_⟩
  · have hc : ContinuousAt (fun z : Vec (Fin n)=>(g z • x : RoundSphereType n).val) 0 := by
      exact (continuous_subtype_val.comp (hg.smul continuous_const)).continuousAt
    exact hc.eventually (by
      change actualStereoDomain s ∈ nhds ((g 0 • x : RoundSphereType n).val)
      rw [hg0,one_smul]
      exact (actualStereoDomainOpen s).mem_nhds hxs)
  · rw [he,heD]
    exact fun _ _ h=>h

set_option linter.unusedVariables false in
include hφ hFaith in
theorem actualStandardOrbitFullRankSection
    (hAct : ∀ g x,(g • x : RoundSphereType n).val=(φ g).val x.val)
    (hTrans : ∀ x y : RoundSphereType n,∃ g:K,g • x=y)
    (x : RoundSphereType n) :
    ∃ s : ℝ,∃ hs : s*s=1,∃ g : Vec (Fin n)→K,
      g 0=1 ∧
      (∀ᶠ z in nhds (0:Vec (Fin n)),(g z • x : RoundSphereType n).val∈actualStereoDomain s) ∧
      ContDiffAt ℝ ∞ (fun z=>actualStereoY s ((φ (g z)).val x.val)) 0 ∧
      Injective (fderiv ℝ (fun z=>actualStereoY s ((φ (g z)).val x.val)) 0) := by
  obtain ⟨s,hs,g,hg0,_,_,hNear,hS,hReg⟩ :=
    actualStandardOrbitFullRankSmoothSection φ hφ hFaith hAct hTrans x
  exact ⟨s,hs,g,hg0,hNear,hS,hReg⟩

end
end HomogeneousRanders
