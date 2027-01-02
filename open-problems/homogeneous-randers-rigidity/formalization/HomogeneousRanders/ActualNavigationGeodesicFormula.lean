import HomogeneousRanders.ActualNavigationMomentumEquation
import HomogeneousRanders.ActualSmoothAmbientFlowFamily
import HomogeneousRanders.JacobiScalar

/-! Explicit rotation solution of the actual canonical navigation
Hamilton equations, computed from the original smooth strongly
convex metric. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
variable {m d : ℕ}

def actualNavigationRotation (A : Matrix (Fin m) (Fin m) ℝ) (b t : ℝ) :
    Vec (Fin m) →ₗ[ℝ] Vec (Fin m) :=
  if b=0 then LinearMap.id else
    complexScalarRotation (b⁻¹ • navigationWindLinear A) (Real.cos (b*t)) (Real.sin (b*t))

theorem actualNavigationRotationZero (A : Matrix (Fin m) (Fin m) ℝ) (b : ℝ)
    (u : Vec (Fin m)) : actualNavigationRotation A b 0 u=u := by
  by_cases h : b=0 <;> simp [actualNavigationRotation,h,complexScalarRotation]

theorem actualNavigationRotationDot (A : Matrix (Fin m) (Fin m) ℝ) (b : ℝ)
    (hA : Skew A) (hb : ConstantLength A b) (t : ℝ) (u v : Vec (Fin m)) :
    dot (actualNavigationRotation A b t u) (actualNavigationRotation A b t v)=dot u v := by
  by_cases hn : b=0
  · simp [actualNavigationRotation,hn]
  · have hJ := navigationWindComplexStructure A b hA hb hn
    rw [actualNavigationRotation,if_neg hn]
    exact complexScalarRotationDot _ hJ.1 hJ.2 _ _ (Real.cos_sq_add_sin_sq _) u v

theorem actualNavigationRotationDerivative
    (A : Matrix (Fin m) (Fin m) ℝ) (b : ℝ)
    (hA : Skew A) (hb : ConstantLength A b)
    (u : Vec (Fin m)) (t : ℝ) :
    HasDerivAt (fun s=>actualNavigationRotation A b s u)
      (ambientAct A (actualNavigationRotation A b t u)) t := by
  by_cases hn : b=0
  · have hz (v : Vec (Fin m)) : ambientAct A v=0 := by
      apply roundDotSelfZero
      rw [navigationWindLengthPairing A b hb,hn];ring
    simpa [actualNavigationRotation,hn,hz] using hasDerivAt_const t u
  · let J := b⁻¹ • navigationWindLinear A
    have hJ := navigationWindComplexStructure A b hA hb hn
    have hAj : ∀ v, ambientAct A v=b • J v := by
      intro v
      change ambientAct A v=b • (b⁻¹ • ambientAct A v)
      rw [smul_smul,mul_inv_cancel₀ hn,one_smul]
    have hR : ∀ s, actualNavigationRotation A b s u=
      Real.cos (b*s) • u+Real.sin (b*s) • J u := by
      intro s;rw [actualNavigationRotation,if_neg hn,complexScalarRotationApply]
    have ht := (hasDerivAt_id t).const_mul b
    have hc := (Real.hasDerivAt_cos (b*t)).comp t ht
    have hs := (Real.hasDerivAt_sin (b*t)).comp t ht
    have hd := (hc.smul_const u).add (hs.smul_const (J u))
    rw [show (fun s=>actualNavigationRotation A b s u)=_ from funext hR]
    rw [hAj]
    convert hd using 1
    rw [hR t,map_add,map_smul,map_smul,show J (J u)=-u from hJ.2 u,smul_add,smul_smul,smul_smul]
    module

theorem actualNavigationMomentumLengthConstant
    (F : SphereMetric (Fin m)) (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : Skew A) (hNav : NavigationSupport F.F A)
    (hAtlas : HasAtlas (ι:=Fin m) d)
    (γ : ℝ→Vec (Fin m)) (hγ : UnitGeodesic d F γ) (t : ℝ) :
    roundLength (primalMomentum F (γ t) (deriv γ t))=
      roundLength (primalMomentum F (γ 0) (deriv γ 0)) := by
  let P := fun s=>primalMomentum F (γ s) (deriv γ s)
  have hD : ∀ s,HasDerivAt (fun z=>dot (P z) (P z)) 0 s := by
    intro s
    obtain ⟨hx,hy,hu⟩ := hγ.2.1 s
    have hp := (actualUnitMomentumLegendre F _ _ hx hy hu).1
    have hd := ((actualPrimalMomentumAlongGeodesic F γ hγ).differentiable (by simp) s).hasDerivAt
    have h := dotCurveDerivativeActual P P s (deriv P s) (deriv P s) hd hd
    have he := actualNavigationAmbientMomentumEquation F A hA hNav hAtlas γ hγ s
    change deriv P s=(-roundLength (P s)) • γ s+ambientAct A (P s) at he
    rw [he,dotAddLeft,dotAddRight,dotSmulLeft,dotSmulRight,
      show dot (γ s) (P s)=0 from hp,dotComm (P s) (γ s),
      show dot (γ s) (P s)=0 from hp,
      navigationWindSkewPairing A hA (P s) (P s)] at h
    convert h using 1; ring
  unfold roundLength
  rw [zeroDerivativeGlobal _ hD t 0]

theorem actualNavigationLinearHamiltonian
    (F : SphereMetric (Fin m)) (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : Skew A) (hNav : NavigationSupport F.F A)
    (hAtlas : HasAtlas (ι:=Fin m) d)
    (γ : ℝ→Vec (Fin m)) (hγ : UnitGeodesic d F γ) :
    let N := fun s=>deriv γ s-ambientAct A (γ s)
    ∀ t, HasDerivAt γ (N t+ambientAct A (γ t)) t ∧
      HasDerivAt N (-γ t+ambientAct A (N t)) t := by
  let P := fun s=>primalMomentum F (γ s) (deriv γ s)
  let N := fun s=>deriv γ s-ambientAct A (γ s)
  let r := roundLength (P 0)
  obtain ⟨hx,hy,hu⟩ := hγ.2.1 0
  have hr : 0<r := roundLengthPositive _ (actualUnitMomentumNonzero F _ _ hx hy hu)
  have hPN : ∀ t,P t=r • N t := by
    intro t
    obtain ⟨hx',hy',hu'⟩ := hγ.2.1 t
    have hs := actualNavigationMomentumDirection F A hA hNav _ _ hx' hy' hu'
    have hEq : P t=roundLength (P t) • N t := hs.2.2.1
    rw [actualNavigationMomentumLengthConstant F A hA hNav hAtlas γ hγ t] at hEq
    exact hEq
  have hN : N=fun s=>r⁻¹ • P s := by
    funext s
    rw [hPN,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  change ∀ t, HasDerivAt γ (N t+ambientAct A (γ t)) t ∧ HasDerivAt N (-γ t+ambientAct A (N t)) t
  intro t
  constructor
  · have h := (hγ.1.differentiable (by simp) t).hasDerivAt
    simpa only [N,sub_add_cancel] using h
  · have h := ((actualPrimalMomentumAlongGeodesic F γ hγ).differentiable (by simp) t).hasDerivAt.const_smul r⁻¹
    have he := actualNavigationAmbientMomentumEquation F A hA hNav hAtlas γ hγ t
    change deriv P t=(-roundLength (P t)) • γ t+ambientAct A (P t) at he
    rw [actualNavigationMomentumLengthConstant F A hA hNav hAtlas γ hγ t,hPN] at he
    have hAmap : ambientAct A (r • N t)=r • ambientAct A (N t) :=
      (navigationWindLinear A).map_smul _ _
    rw [hAmap] at he
    conv => arg 1; rw [hN]
    convert h using 1
    rw [he,smul_add,smul_smul,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
    have hcoef : r⁻¹*(-r)=-1 := by field_simp [hr.ne']
    rw [hcoef,neg_one_smul]

/-- The original unit geodesic is the actual rotation of a
round great circle; uniqueness follows from a constant squared
distance for the skew linear pair, without a new ODE hypothesis. -/
theorem actualNavigationGeodesicFormula
    (F : SphereMetric (Fin m)) (A : Matrix (Fin m) (Fin m) ℝ) (b : ℝ)
    (hA : Skew A) (hb : ConstantLength A b) (hNav : NavigationSupport F.F A)
    (hAtlas : HasAtlas (ι:=Fin m) d)
    (γ : ℝ→Vec (Fin m)) (hγ : UnitGeodesic d F γ) :
    let x := γ 0
    let n := deriv γ 0-ambientAct A x
    ∀ t,γ t=actualNavigationRotation A b t (Real.cos t • x+Real.sin t • n) := by
  let x := γ 0
  let n := deriv γ 0-ambientAct A x
  let N := fun t=>deriv γ t-ambientAct A (γ t)
  let R := actualNavigationRotation A b
  let δ := fun t=>Real.cos t • R t x+Real.sin t • R t n
  let M := fun t=>(-Real.sin t) • R t x+Real.cos t • R t n
  let W := navigationWindLinear A
  have hδ (t : ℝ) : HasDerivAt δ (M t+ambientAct A (δ t)) t := by
    have h := ((Real.hasDerivAt_cos t).smul (actualNavigationRotationDerivative A b hA hb x t)).add
      ((Real.hasDerivAt_sin t).smul (actualNavigationRotationDerivative A b hA hb n t))
    convert h using 1
    change M t+W (δ t)=_
    rw [show δ t=Real.cos t • R t x+Real.sin t • R t n from rfl,map_add,map_smul,map_smul]
    dsimp only [M]
    change _ = Real.cos t • W (R t x)+(-Real.sin t) • R t x+
      (Real.sin t • W (R t n)+Real.cos t • R t n)
    abel
  have hM (t : ℝ) : HasDerivAt M (-δ t+ambientAct A (M t)) t := by
    have h := ((Real.hasDerivAt_sin t).neg.smul (actualNavigationRotationDerivative A b hA hb x t)).add
      ((Real.hasDerivAt_cos t).smul (actualNavigationRotationDerivative A b hA hb n t))
    convert h using 1
    change -δ t+W (M t)=_
    rw [show M t=(-Real.sin t) • R t x+Real.cos t • R t n from rfl,map_add,map_smul,map_smul]
    dsimp only [δ]
    change _ = (-Real.sin t) • W (R t x)+(-Real.cos t) • R t x+
      (Real.cos t • W (R t n)+(-Real.sin t) • R t n)
    module
  let e := fun t=>γ t-δ t
  let f := fun t=>N t-M t
  have hF (t : ℝ) : HasDerivAt (fun s=>dot (e s) (e s)+dot (f s) (f s)) 0 t := by
    obtain ⟨he,hf⟩ := actualNavigationLinearHamiltonian F A hA hNav hAtlas γ hγ t
    have hed : HasDerivAt e (f t+W (e t)) t := by
      have h := he.sub (hδ t)
      convert h using 1
      change N t-M t+W (γ t-δ t)=_
      rw [map_sub]
      abel
    have hfd : HasDerivAt f (-e t+W (f t)) t := by
      have h := hf.sub (hM t)
      convert h using 1
      change -(γ t-δ t)+W (N t-M t)=_
      rw [map_sub]
      abel
    have h1 := dotCurveDerivativeActual e e t _ _ hed hed
    have h2 := dotCurveDerivativeActual f f t _ _ hfd hfd
    convert h1.add h2 using 1
    rw [dotAddLeft,dotAddRight,dotAddLeft,dotAddRight,
      show W (e t)=ambientAct A (e t) from rfl,
      show W (f t)=ambientAct A (f t) from rfl,
      navigationWindSkewPairing A hA (e t) (e t),
      navigationWindSkewPairing A hA (f t) (f t)]
    simp only [←neg_one_smul ℝ (e t),dotSmulLeft,dotSmulRight]
    rw [dotComm (f t) (e t)]
    ring
  have he0 : e 0=0 := by simp [e,δ,x,R,actualNavigationRotationZero]
  have hf0 : f 0=0 := by simp [f,M,N,n,x,R,actualNavigationRotationZero]
  intro _ _ t
  have hz := zeroDerivativeGlobal _ hF t 0
  rw [he0,hf0] at hz
  have hez : dot (e t) (e t)=0 := by
    have hz' : dot (e t) (e t)+dot (f t) (f t)=0 := by simpa [dot] using hz
    linarith [roundDotSelfNonneg (e t),roundDotSelfNonneg (f t)]
  have hδEq : γ t=δ t := sub_eq_zero.mp (roundDotSelfZero _ hez)
  rw [hδEq]
  change _=R t _
  rw [map_add,map_smul,map_smul]

end
end HomogeneousRanders
