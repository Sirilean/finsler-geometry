import HomogeneousRanders.OptionalQuotientIsometryEndpoints
import HomogeneousRanders.ActualOrthogonalComplexConjugacy
import HomogeneousRanders.ActualNonzeroWindCW
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Group.Subgroup.Finite

/-! Optional normalized positive-wind endpoint. Finite scalar
circle subgroups of the same order coincide, not merely abstractly
isomorphic: both are the complete roots of unity of that order. -/
namespace HomogeneousRanders
noncomputable section
open Set Function
open scoped ContDiff
variable {n : ℕ}

theorem actualFiniteComplexUnitsSubgroupRoots (H : Subgroup ℂˣ) [Finite H] :
    H=rootsOfUnity (Nat.card H) ℂ := by
  classical
  letI : NeZero (Nat.card H) := ⟨Nat.card_pos.ne'⟩
  apply Subgroup.eq_of_le_of_card_ge
  · intro z hz
    rw [mem_rootsOfUnity]
    exact congrArg Subtype.val (pow_card_eq_one' (x:= (⟨z,hz⟩ : H)))
  · rw [Nat.card_eq_fintype_card,Complex.card_rootsOfUnity]

theorem actualFiniteComplexUnitsSubgroupSameCard (H K : Subgroup ℂˣ)
    [Finite H] [Finite K] (h : Nat.card H=Nat.card K) : H=K := by
  rw [actualFiniteComplexUnitsSubgroupRoots H,actualFiniteComplexUnitsSubgroupRoots K,h]

/-- The complex algebra embedding a+ic ↦ aI+cJ. -/
def actualWindComplexEmbed (J : CWMatrix n) (hJ : J*J= -1) : ℂ →ₐ[ℝ] CWMatrix n :=
  Complex.liftAux J hJ

theorem actualWindComplexEmbedFormula (J : CWMatrix n) (hJ : J*J= -1) (z : ℂ) :
    actualWindComplexEmbed J hJ z=z.re • (1:CWMatrix n)+z.im • J := by
  unfold actualWindComplexEmbed
  rw [Complex.liftAux_apply,Algebra.algebraMap_eq_smul_one]

theorem actualWindComplexEmbedInjective (J : CWMatrix n) (hJ : J*J= -1) :
    Injective (actualWindComplexEmbed J hJ) :=
  (actualWindComplexEmbed J hJ).toRingHom.injective

/-- The genuine finite subgroup in ℂˣ obtained by inverse image. -/
def actualWindCircleSubgroup (J : CWMatrix n) (hJ : J*J= -1)
    (S : Set (CWMatrix n)) (hS : MatrixSubgroup S) : Subgroup ℂˣ where
  carrier := {z | actualWindComplexEmbed J hJ (z:ℂ)∈S}
  one_mem' := by
    change actualWindComplexEmbed J hJ 1∈S
    rw [map_one]
    exact hS.1
  mul_mem' := by
    intro z w hz hw
    change actualWindComplexEmbed J hJ ((z:ℂ)*(w:ℂ))∈S
    rw [map_mul]
    exact hS.2.2.2 _ hz _ hw
  inv_mem' := by
    intro z hz
    let φ := actualWindComplexEmbed J hJ
    have hz' : φ (z:ℂ)∈S := hz
    have ho := hS.2.1 _ hz'
    have he : φ (z:ℂ)*φ ((z⁻¹:ℂˣ):ℂ)=1 := by
      rw [←map_mul,←Units.val_mul,mul_inv_cancel]
      change φ 1=1
      exact map_one φ
    have h : φ ((z⁻¹:ℂˣ):ℂ)=(φ (z:ℂ)).transpose := by
      calc
        _=(φ (z:ℂ)).transpose*φ (z:ℂ)*φ ((z⁻¹:ℂˣ):ℂ) := by rw [ho.1,one_mul]
        _=(φ (z:ℂ)).transpose := by rw [Matrix.mul_assoc,he,mul_one]
    change φ ((z⁻¹:ℂˣ):ℂ)∈S
    rw [h]
    exact hS.2.2.1 _ hz'

def actualWindCircleEquiv (J : CWMatrix n) (hJ : J*J= -1)
    (S : Set (CWMatrix n)) (hS : MatrixSubgroup S)
    (hCircle : ∀ U∈S,∃ a c : ℝ,a^2+c^2=1 ∧ U=a • (1:CWMatrix n)+c • J) :
    actualWindCircleSubgroup J hJ S hS ≃ S := by
  let H := actualWindCircleSubgroup J hJ S hS
  let f : H→S := fun z=>⟨actualWindComplexEmbed J hJ (z.val:ℂ),z.property⟩
  apply Equiv.ofBijective f
  constructor
  · intro z w he
    apply Subtype.ext
    apply Units.ext
    exact actualWindComplexEmbedInjective J hJ (congrArg Subtype.val he)
  · intro U
    obtain ⟨a,c,hn,hU⟩ := hCircle U.val U.property
    let z : ℂ := ⟨a,c⟩
    have hz : z≠0 := by
      intro he
      have ha : a=0 := congrArg Complex.re he
      have hc : c=0 := congrArg Complex.im he
      rw [ha,hc] at hn
      norm_num at hn
    let u := Units.mk0 z hz
    have he : actualWindComplexEmbed J hJ (u:ℂ)=U.val := by
      rw [actualWindComplexEmbedFormula]
      exact hU.symm
    have hu : u∈H := by
      change actualWindComplexEmbed J hJ (u:ℂ)∈S
      rw [he]
      exact U.property
    exact ⟨⟨u,hu⟩,Subtype.ext he⟩

theorem actualWindCircleSameCardIntertwines
    (J K : CWMatrix n) (hJ : J*J= -1) (hK : K*K= -1)
    (S T : Set (CWMatrix n)) (hS : MatrixSubgroup S) (hT : MatrixSubgroup T)
    (hfin : S.Finite) (hfin' : T.Finite)
    (hCircle : ∀ U∈S,∃ a c : ℝ,a^2+c^2=1 ∧ U=a • (1:CWMatrix n)+c • J)
    (hCircle' : ∀ U∈T,∃ a c : ℝ,a^2+c^2=1 ∧ U=a • (1:CWMatrix n)+c • K)
    (hc : Nat.card S=Nat.card T) (R : CWMatrix n) (hR : R*J=K*R) :
    (∀ U∈S,∃ V∈T,R*U=V*R) ∧ (∀ V∈T,∃ U∈S,R*U=V*R) := by
  let H := actualWindCircleSubgroup J hJ S hS
  let L := actualWindCircleSubgroup K hK T hT
  let e := actualWindCircleEquiv J hJ S hS hCircle
  let f := actualWindCircleEquiv K hK T hT hCircle'
  letI : Finite S := hfin.to_subtype
  letI : Finite T := hfin'.to_subtype
  letI : Finite H := Finite.of_injective e e.injective
  letI : Finite L := Finite.of_injective f f.injective
  have hEq : H=L := actualFiniteComplexUnitsSubgroupSameCard H L
    ((Nat.card_congr e).trans (hc.trans (Nat.card_congr f).symm))
  have hInter (z : ℂ) :
      R*actualWindComplexEmbed J hJ z=actualWindComplexEmbed K hK z*R := by
    rw [actualWindComplexEmbedFormula,actualWindComplexEmbedFormula,mul_add,add_mul,
      mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,mul_one,one_mul,hR]
  constructor
  · intro U hU
    obtain ⟨z,hz⟩ := e.surjective ⟨U,hU⟩
    have hzu : actualWindComplexEmbed J hJ (z.val:ℂ)=U := by
      have hh := congrArg Subtype.val hz
      change actualWindComplexEmbed J hJ (z.val:ℂ)=U at hh
      exact hh
    have hzt : z.val∈L := hEq ▸ z.property
    refine ⟨actualWindComplexEmbed K hK (z.val:ℂ),hzt,?_⟩
    rw [←hzu]
    exact hInter _
  · intro V hV
    obtain ⟨z,hz⟩ := f.surjective ⟨V,hV⟩
    have hzv : actualWindComplexEmbed K hK (z.val:ℂ)=V := by
      have hh := congrArg Subtype.val hz
      change actualWindComplexEmbed K hK (z.val:ℂ)=V at hh
      exact hh
    have hzs : z.val∈H := hEq.symm ▸ z.property
    refine ⟨actualWindComplexEmbed J hJ (z.val:ℂ),hzs,?_⟩
    rw [←hzv]
    exact hInter _

def actualDeckMatrixCarrierEquiv (Γ : ActualHomeomorphGroup (RoundSphereType n))
    (hΓ : ∀ g∈Γ.carrier,∃ A∈actualDeckMatrixSet Γ,∀ x : RoundSphereType n,(g x).val=ambientAct A x.val) :
    actualDeckMatrixSet Γ ≃ Γ.carrier := by
  let f : actualDeckMatrixSet Γ→Γ.carrier := fun U=>
    ⟨Classical.choose U.property.2,(Classical.choose_spec U.property.2).1⟩
  have he (U : actualDeckMatrixSet Γ) (x : RoundSphereType n) :
      ((f U).val x).val=ambientAct U.val x.val := (Classical.choose_spec U.property.2).2 x
  apply Equiv.ofBijective f
  constructor
  · intro U V h
    apply Subtype.ext
    ext i j
    let x : RoundSphereType n := ⟨localBasis j,actualCoordinateBasisSphere j⟩
    have hUV : ((f U).val x).val=((f V).val x).val :=
      congrArg (fun g : Γ.carrier => (g.val x).val) h
    have h' := (he U x).symm.trans (hUV.trans (he V x))
    simpa [x,matrixAct,localBasis,ambientAct,mul_ite] using congrFun h' i
  · intro g
    obtain ⟨A,hA,hrep⟩ := hΓ g.val g.property
    refine ⟨⟨A,hA⟩,Subtype.ext (Homeomorph.ext (fun x=>Subtype.ext ?_))⟩
    exact (he ⟨A,hA⟩ x).trans (hrep x).symm

theorem actualDeckIntertwiningCard (Γ Λ : ActualHomeomorphGroup (RoundSphereType n))
    (U : RoundSphereType n ≃ₜ RoundSphereType n) (hC : ActualDeckIntertwining Γ Λ U) :
    Nat.card Γ.carrier=Nat.card Λ.carrier := by
  let e : Γ.carrier ≃ Λ.carrier :=
    { toFun:=fun g=>⟨(U.symm.trans g.val).trans U,(hC g.val).mp g.property⟩
      invFun:=fun k=>⟨(U.trans k.val).trans U.symm,(hC _).mpr (by
        have he : (U.symm.trans ((U.trans k.val).trans U.symm)).trans U=k.val :=
          Homeomorph.ext (fun z=>by
            change U (U.symm (k.val (U (U.symm z))))=k.val z
            rw [U.apply_symm_apply,U.apply_symm_apply])
        exact he.symm ▸ k.property)⟩
      left_inv:=fun g=>Subtype.ext (Homeomorph.ext (fun z=>by
        change U.symm (U (g.val (U.symm (U z))))=g.val z
        rw [U.symm_apply_apply,U.symm_apply_apply]))
      right_inv:=fun k=>Subtype.ext (Homeomorph.ext (fun z=>by
        change U (U.symm (k.val (U (U.symm z))))=k.val z
        rw [U.apply_symm_apply,U.apply_symm_apply])) }
  exact Nat.card_congr e

/-- Support depends only on the tangent restriction of the norm. -/
theorem actualTangentSupportCongr (F G : Vec (Fin (n+1))→Vec (Fin (n+1))→ℝ)
    (x p : Vec (Fin (n+1))) (h : ∀ y,Tangent x y→F x y=G x y) :
    support F x p=support G x p := by
  unfold support
  congr 1
  ext a
  constructor <;> rintro ⟨y,hy,hF,he⟩ <;> refine ⟨y,hy,?_,he⟩
  · rwa [←h y hy]
  · rwa [h y hy]

theorem actualNavigationBetweenParameterEq (hn : 2≤n)
    (F G : SphereMetric (Fin (n+1))) (D : SphereDiffeomorphism (Fin (n+1)))
    (hD : ActualMetricIsometryBetween F G D)
    (A B : CWMatrix n) (b d : ℝ) (hA : Skew A) (hAl : ConstantLength A b)
    (hb : 0≤b) (hb1 : b<1) (hB : Skew B) (hBl : ConstantLength B d) (hd : 0≤d) (hd1 : d<1)
    (hNavA : NavigationSupport F.F A) (hNavB : NavigationSupport G.F B) : b=d := by
  have h1 : NavigationSupport (pullbackNorm G D) A := by
    intro x p hx hp
    rw [actualTangentSupportCongr (pullbackNorm G D) F.F x p (fun y hy=>hD x y hx hy)]
    exact hNavA x p hx hp
  have h2 : NavigationSupport (pullbackNorm G sphereIdentityDiffeomorphism) B := by
    intro x p hx hp
    rw [actualTangentSupportCongr (pullbackNorm G sphereIdentityDiffeomorphism) G.F x p
      (fun y hy=>sphereIdentityIsometry G x y hx hy)]
    exact hNavB x p hx hp
  exact actualNavigationParameterUnique n (by omega) G D sphereIdentityDiffeomorphism A B b d
    hA hAl hb hb1 hB hBl hd hd1 h1 h2

/-- A support-preserving orthogonal map between possibly different
navigation models preserves their primal norms, by unit Legendre
maximizers in both directions. -/
theorem actualCrossNavigationMatrixIsometry
    (F G : SphereMetric (Fin (n+1))) (A B R : CWMatrix n)
    (hNavA : NavigationSupport F.F A) (hNavB : NavigationSupport G.F B)
    (hR : Orthogonal R) (hComm : R*A=B*R) :
    ActualMetricIsometryBetween F G (actualMatrixSphereDiffeomorphism R hR) := by
  let D := actualMatrixSphereDiffeomorphism R hR
  let L := navigationWindLinear R
  have hL (x y : Vec (Fin (n+1))) : dot (L x) (L y)=dot x y := actualOrthogonalMatrixDot R hR x y
  have hRc (u : Vec (Fin (n+1))) : L (ambientAct A u)=ambientAct B (L u) := by
    change matrixAct R (matrixAct A u)=matrixAct B (matrixAct R u)
    rw [←matrixActMulActual,←matrixActMulActual,hComm]
  have hSupport (x p : Vec (Fin (n+1))) (hx : OnSphere x) (hp : Tangent x p) :
      support G.F (L x) (L p)=support F.F x p := by
    have hx' : OnSphere (L x) := by change dot (L x) (L x)=1; rwa [hL]
    have hp' : Tangent (L x) (L p) := by change dot (L x) (L p)=0; rwa [hL]
    rw [hNavB (L x) (L p) hx' hp',hNavA x p hx hp]
    have hlen : roundLength (L p)=roundLength p := by unfold roundLength; rw [hL]
    rw [hlen,←hRc,hL]
  intro x y hx hy
  change G.F (D.f x) (fderiv ℝ D.f x y)=F.F x y
  have hrep : ∀ z,OnSphere z→D.f z=ambientAct R z := fun _ _=>rfl
  rw [hrep x hx,actualSphereMatrixDerivative D R hrep x y hx hy]
  change G.F (L x) (L y)=F.F x y
  have hi := navigationLinearDotInjective L hL
  have hs := LinearMap.injective_iff_surjective.mp hi
  have hx' : OnSphere (L x) := by change dot (L x) (L x)=1; rwa [hL]
  have hy' : Tangent (L x) (L y) := by change dot (L x) (L y)=0; rwa [hL]
  by_cases hzero : y=0
  · rw [hzero,map_zero,G.zero _ hx',F.zero _ hx]
  have hyne : L y≠0 := fun h=>hzero (hi (h.trans (map_zero L).symm))
  let r := F.F x y
  have hr : 0<r := F.positive x y hx hy hzero
  let u := r⁻¹ • y
  have hu : Tangent x u := tangentScaled x y _ hy
  have hu1 : F.F x u=1 := by dsimp [u,r];rw [F.posHomogeneous x y _ hx hy (inv_pos.mpr hr),inv_mul_cancel₀ hr.ne']
  let p := primalMomentum F x u
  obtain ⟨hp,hpH,hpu⟩ := actualUnitMomentumLegendre F x u hx hu hu1
  have hpn : p≠0 := actualUnitMomentumNonzero F x u hx hu hu1
  have hLp : L p≠0 := fun he=>hpn (hi (he.trans (map_zero L).symm))
  have hLpT : Tangent (L x) (L p) := by change dot (L x) (L p)=0;rwa [hL]
  have hLpH : support G.F (L x) (L p)=1 := by rw [hSupport x p hx hp,hpH]
  have hpy : dot p y=r := by
    have he : r • u=y := by dsimp [u];rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
    rw [←he,dotSmulRight,hpu,mul_one]
  have hfirst := primalSupportPairingBound G (L x) (L p) (L y) hx' hLpT hLp hy'
  rw [hL,hpy,hLpH,one_mul] at hfirst
  let s := G.F (L x) (L y)
  have hs0 : 0<s := G.positive (L x) (L y) hx' hy' hyne
  let v := s⁻¹ • L y
  have hv : Tangent (L x) v := tangentScaled (L x) (L y) _ hy'
  have hv1 : G.F (L x) v=1 := by dsimp [v,s];rw [G.posHomogeneous _ _ _ hx' hy' (inv_pos.mpr hs0),inv_mul_cancel₀ hs0.ne']
  let q := primalMomentum G (L x) v
  obtain ⟨hq,hqH,hqv⟩ := actualUnitMomentumLegendre G (L x) v hx' hv hv1
  have hqn : q≠0 := actualUnitMomentumNonzero G (L x) v hx' hv hv1
  obtain ⟨w,hw⟩ := hs q
  have hwt : Tangent x w := by change dot x w=0;rw [←hL x w,hw];exact hq
  have hwn : w≠0 := by intro h;apply hqn;rw [←hw,h,map_zero]
  have hwH : support F.F x w=1 := by rw [←hSupport x w hx hwt,hw,hqH]
  have hwy : dot w y=s := by
    have he : s • v=L y := by dsimp [v];rw [smul_smul,mul_inv_cancel₀ hs0.ne',one_smul]
    rw [←hL w y,hw,←he,dotSmulRight,hqv,mul_one]
  have hsecond := primalSupportPairingBound F x w y hx hwt hwn hy
  rw [hwy,hwH,one_mul] at hsecond
  exact le_antisymm hsecond hfirst

theorem actualPositiveWindQuotientIsometryClassification (hn : 2≤n)
    (Γ Λ : ActualHomeomorphGroup (RoundSphereType n))
    (hfin : Γ.carrier.Finite) (hfin' : Λ.carrier.Finite)
    (hfree : ∀ g∈Γ.carrier,g≠Homeomorph.refl (RoundSphereType n)→∀ x,g x≠x)
    (hfree' : ∀ g∈Λ.carrier,g≠Homeomorph.refl (RoundSphereType n)→∀ x,g x≠x)
    (F G : SphereMetric (Fin (n+1))) (hS : ActualSmoothSphereAction F Γ) (hS' : ActualSmoothSphereAction G Λ)
    (A B : CWMatrix n) (b d : ℝ)
    (hA : Skew A) (hAl : ConstantLength A b) (hb : 0<b) (hb1 : b<1)
    (hB : Skew B) (hBl : ConstantLength B d) (hd : 0<d) (hd1 : d<1)
    (hNavA : NavigationSupport F.F A) (hNavB : NavigationSupport G.F B)
    (hCW : ∀ U∈actualDeckMatrixSet Γ,MatrixCW F U)
    (hCW' : ∀ U∈actualDeckMatrixSet Λ,MatrixCW G U) :
    ActualQuotientIsometric Γ Λ F G ↔ b=d ∧ Nat.card Γ.carrier=Nat.card Λ.carrier := by
  rw [actualQuotientLiftDescendIff hn Γ Λ hfin hfin' hfree hfree' F G hS hS']
  constructor
  · rintro ⟨D,hD,hC⟩
    exact ⟨actualNavigationBetweenParameterEq hn F G D hD A B b d hA hAl hb.le hb1 hB hBl hd.le hd1 hNavA hNavB,
      actualDeckIntertwiningCard Γ Λ _ hC⟩
  · rintro ⟨rfl,hCard⟩
    let J := b⁻¹ • A
    let K := b⁻¹ • B
    have hJ := actualWindComplexMatrix A b hA hAl hb
    have hK := actualWindComplexMatrix B b hB hBl hb
    obtain ⟨R,hR,hInt⟩ := actualOrthogonalComplexConjugacy (n+1) J K hJ.1 hK.1 hJ.2 hK.2
    have hComm : R*A=B*R := by
      have hEq := congrArg (fun U : CWMatrix n=>b • U) hInt
      change b • (R*(b⁻¹ • A))=b • ((b⁻¹ • B)*R) at hEq
      rwa [mul_smul_comm,smul_mul_assoc,smul_smul,smul_smul,mul_inv_cancel₀ hb.ne',one_smul,one_smul] at hEq
    have coverA (g : RoundSphereType n ≃ₜ RoundSphereType n) (hg : g∈Γ.carrier) :
        ∃ U∈actualDeckMatrixSet Γ,∀ x : RoundSphereType n,(g x).val=ambientAct U x.val := by
      obtain ⟨U,hU,_,hRep⟩ := actualNormalizedDeckEveryMatrix hn Γ F hS A b hA hAl hb.le hb1 hNavA g hg
      exact ⟨U,hU,hRep⟩
    have coverB (g : RoundSphereType n ≃ₜ RoundSphereType n) (hg : g∈Λ.carrier) :
        ∃ U∈actualDeckMatrixSet Λ,∀ x : RoundSphereType n,(g x).val=ambientAct U x.val := by
      obtain ⟨U,hU,_,hRep⟩ := actualNormalizedDeckEveryMatrix hn Λ G hS' B b hB hBl hb.le hd1 hNavB g hg
      exact ⟨U,hU,hRep⟩
    have hCard' : Nat.card (actualDeckMatrixSet Γ)=Nat.card (actualDeckMatrixSet Λ) :=
      (Nat.card_congr (actualDeckMatrixCarrierEquiv Γ coverA)).trans
        (hCard.trans (Nat.card_congr (actualDeckMatrixCarrierEquiv Λ coverB)).symm)
    have hCircle (U : CWMatrix n) (hU : U∈actualDeckMatrixSet Γ) :
        ∃ a c : ℝ,a^2+c^2=1 ∧ U=a • (1:CWMatrix n)+c • J := by
      obtain ⟨a,c,hac,hRep⟩ := actualNonzeroWindCW n (by omega) F A b hA hAl hb hb1 hNavA
        (actualDeckMatrixSet Γ) (actualDeckMatrixSetSubgroup Γ) (actualDeckMatrixSetIsometric Γ F hS) hCW U hU
      exact ⟨a,c,hac,by simpa only [J,smul_smul,div_eq_mul_inv] using hRep⟩
    have hCircle' (U : CWMatrix n) (hU : U∈actualDeckMatrixSet Λ) :
        ∃ a c : ℝ,a^2+c^2=1 ∧ U=a • (1:CWMatrix n)+c • K := by
      obtain ⟨a,c,hac,hRep⟩ := actualNonzeroWindCW n (by omega) G B b hB hBl hb hd1 hNavB
        (actualDeckMatrixSet Λ) (actualDeckMatrixSetSubgroup Λ) (actualDeckMatrixSetIsometric Λ G hS') hCW' U hU
      exact ⟨a,c,hac,by simpa only [K,smul_smul,div_eq_mul_inv] using hRep⟩
    have hDeck : ActualOrthogonalDeckIntertwining Γ Λ R :=
      actualWindCircleSameCardIntertwines J K hJ.2 hK.2 _ _ (actualDeckMatrixSetSubgroup Γ)
        (actualDeckMatrixSetSubgroup Λ) (actualDeckMatrixSetFinite Γ hfin)
        (actualDeckMatrixSetFinite Λ hfin') hCircle hCircle' hCard' R hInt
    let D := actualMatrixSphereDiffeomorphism R hR
    have hD := actualCrossNavigationMatrixIsometry F G A B R hNavA hNavB hR hComm
    have he (x : RoundSphereType n) :
        (actualSphereDiffeomorphismHomeomorph D x).val=ambientAct R x.val := rfl
    exact ⟨D,hD,(actualDeckIntertwiningMatrixIff Γ Λ _ R he coverA coverB).mpr hDeck⟩

end
end HomogeneousRanders
