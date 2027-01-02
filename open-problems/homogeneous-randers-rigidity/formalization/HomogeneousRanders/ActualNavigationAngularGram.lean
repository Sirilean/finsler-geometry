import HomogeneousRanders.ActualNavigationGeodesicFormula
import HomogeneousRanders.ActualNavigationNormalHessian
import HomogeneousRanders.ActualNavigationIsometryGeometry
import HomogeneousRanders.ActualAngularJacobiNormalField

/-! True angular variations of the original unit family are
the rotated great-circle sine variations. Their Gram coefficient
is the conserved reciprocal support of the actual momentum. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {m d : ℕ}

theorem actualNavigationGeodesicRoundVelocity
    (F : SphereMetric (Fin m)) (A : Matrix (Fin m) (Fin m) ℝ) (b : ℝ)
    (hA : Skew A) (hb : ConstantLength A b) (hNav : NavigationSupport F.F A)
    (hAtlas : HasAtlas (ι:=Fin m) d)
    (γ : ℝ→Vec (Fin m)) (hγ : UnitGeodesic d F γ) (t : ℝ) :
    let x := γ 0
    let n := deriv γ 0-ambientAct A x
    deriv γ t-ambientAct A (γ t)=
      actualNavigationRotation A b t ((-Real.sin t) • x+Real.cos t • n) := by
  let x := γ 0
  let n := deriv γ 0-ambientAct A x
  let R := actualNavigationRotation A b
  have h := actualNavigationGeodesicFormula F A b hA hb hNav hAtlas γ hγ
  have hEq : γ=(fun s=>Real.cos s • R s x+Real.sin s • R s n) := by
    funext s
    rw [h s,map_add,map_smul,map_smul]
  have hd := ((Real.hasDerivAt_cos t).smul (actualNavigationRotationDerivative A b hA hb x t)).add
      ((Real.hasDerivAt_sin t).smul (actualNavigationRotationDerivative A b hA hb n t))
  change deriv γ t-ambientAct A (γ t)=R t ((-Real.sin t) • x+Real.cos t • n)
  have hd1 : HasDerivAt (fun s=>Real.cos s • R s x+Real.sin s • R s n) _ t := hd
  rw [hEq,hd1.deriv]
  change _-navigationWindLinear A (Real.cos t • R t x+Real.sin t • R t n)=R t _
  rw [map_add (navigationWindLinear A),map_smul (navigationWindLinear A),map_smul (navigationWindLinear A),map_add (R t),map_smul (R t),map_smul (R t)]
  change (Real.cos t • navigationWindLinear A (R t x) + (-Real.sin t) • R t x +
    (Real.sin t • navigationWindLinear A (R t n) + Real.cos t • R t n)) -
    (Real.cos t • navigationWindLinear A (R t x) + Real.sin t • navigationWindLinear A (R t n)) = (-Real.sin t) • R t x+Real.cos t • R t n
  abel

theorem actualNavigationAngularVariationFormula
    (F : SphereMetric (Fin m)) (A : Matrix (Fin m) (Fin m) ℝ) (b : ℝ)
    (hA : Skew A) (hb : ConstantLength A b) (hNav : NavigationSupport F.F A)
    (hAtlas : HasAtlas (ι:=Fin m) d) (P : ActualUnitFlowFamily F hAtlas)
    (x y u : Vec (Fin m)) (hx : OnSphere x) (hy : Tangent x y)
    (hu : F.F x y=1) (hut : Tangent x u)
    (hun : dot (y-ambientAct A x) u=0) (t : ℝ) :
    (actualFamilyVariation P (x,y) (0,u) t).1=
      Real.sin t • actualNavigationRotation A b t u := by
  let w := ambientAct A x
  let n := y-w
  let c := fun s=> (x,actualNavigationTangentCurve n u s+w)
  have hs := actualNavigationMomentumDirection F A hA hNav x y hx hy hu
  have hn : OnSphere n := hs.1
  have hnt : Tangent x n := hs.2.1
  obtain ⟨hn0,hnd,hncurve⟩ := actualNavigationTangentCurveSpec n u hn hun
  have hc0 : c 0=(x,y) := by dsimp [c];rw [hn0];simp [n]
  have hcd : HasDerivAt c ((0:Vec (Fin m)),u) 0 :=
    (hasDerivAt_const (0:ℝ) x).prodMk (hnd.add_const w)
  have hcK : ∀ s,c s∈finslerUnitTangentLocus F := by
    intro s
    have ht : Tangent x (actualNavigationTangentCurve n u s) := by
      unfold actualNavigationTangentCurve Tangent
      rw [dotSmulRight,dotAddRight,dotSmulRight,show dot x n=0 from hnt,
        show dot x u=0 from hut,mul_zero,add_zero,mul_zero]
    have hs' := actualNavigationRoundDirectionUnit F A hA hNav x
      (actualNavigationTangentCurve n u s) hx ht (hncurve s)
    exact ⟨hx,hs'.1,hs'.2.1⟩
  have hD := (ContinuousLinearMap.fst ℝ (Vec (Fin m)) (Vec (Fin m))).hasFDerivAt.comp_hasDerivAt
    0 (actualFamilyVariationFromCurve P (x,y) (0,u) c hc0 hcd t)
  have he : (fun s=>(P.flow (c s) t).1)=
      (fun s=>actualNavigationRotation A b t (Real.cos t • x+
        Real.sin t • actualNavigationTangentCurve n u s)) := by
    funext s
    let γ := fun r=>(P.flow (c s) r).1
    have hγ := (P.geodesic (c s) (hcK s)).1
    have hs' := actualNavigationGeodesicFormula F A b hA hb hNav hAtlas γ hγ t
    have hinit : γ 0=x := congrArg Prod.fst (P.initial (c s))
    have hvel : deriv γ 0=(c s).2 := by
      rw [(P.geodesic (c s) (hcK s)).2 0,P.initial]
    rw [hinit,hvel] at hs'
    simpa [γ,c,w] using hs'
  let R := (actualNavigationRotation A b t).toContinuousLinearMap
  have h := R.hasFDerivAt.comp_hasDerivAt 0 ((hnd.const_smul (Real.sin t)).const_add (Real.cos t • x))
  change HasDerivAt (fun s=>(P.flow (c s) t).1) (actualFamilyVariation P (x,y) (0,u) t).1 0 at hD
  rw [he] at hD
  have hEq := hD.unique h
  simpa [R,map_smul] using hEq

theorem actualNavigationAngularGram
    (F : SphereMetric (Fin m)) (A : Matrix (Fin m) (Fin m) ℝ) (b : ℝ)
    (hA : Skew A) (hb : ConstantLength A b) (hNav : NavigationSupport F.F A)
    (hAtlas : HasAtlas (ι:=Fin m) d) (P : ActualUnitFlowFamily F hAtlas)
    (x y u v : Vec (Fin m)) (hx : OnSphere x) (hy : Tangent x y)
    (hu : F.F x y=1) (hut : Tangent x u) (hvt : Tangent x v)
    (hun : dot (y-ambientAct A x) u=0)
    (hvn : dot (y-ambientAct A x) v=0) (t : ℝ) :
    let γ := fun s=>(P.flow (x,y) s).1
    let J := fun s=>(actualFamilyVariation P (x,y) (0,u) s).1
    let K := fun s=>(actualFamilyVariation P (x,y) (0,v) s).1
    fibreHessian F.F (γ t) (deriv γ t) (J t) (K t)=
      roundLength (primalMomentum F x y)*(Real.sin t)^2*dot u v := by
  let γ := fun s=>(P.flow (x,y) s).1
  let J := fun s=>(actualFamilyVariation P (x,y) (0,u) s).1
  let K := fun s=>(actualFamilyVariation P (x,y) (0,v) s).1
  let R := actualNavigationRotation A b t
  let n := y-ambientAct A x
  have hz : (x,y)∈finslerUnitTangentLocus F := ⟨hx,hy,hu⟩
  have hγ := (P.geodesic (x,y) hz).1
  have hinit : γ 0=x := congrArg Prod.fst (P.initial (x,y))
  have hvel : deriv γ 0=y := by rw [(P.geodesic (x,y) hz).2 0,P.initial]
  have hpos := actualNavigationGeodesicFormula F A b hA hb hNav hAtlas γ hγ t
  have hvelN := actualNavigationGeodesicRoundVelocity F A b hA hb hNav hAtlas γ hγ t
  dsimp only at hpos hvelN
  rw [hinit,hvel] at hpos hvelN
  have hJ := actualNavigationAngularVariationFormula F A b hA hb hNav hAtlas P
    x y u hx hy hu hut hun t
  have hK := actualNavigationAngularVariationFormula F A b hA hb hNav hAtlas P
    x y v hx hy hu hvt hvn t
  have hR := actualNavigationRotationDot A b hA hb t
  have horth (z : Vec (Fin m)) (hzt : Tangent x z) (hzn : dot n z=0) :
      Tangent (γ t) (Real.sin t • R z) ∧
      dot (deriv γ t-ambientAct A (γ t)) (Real.sin t • R z)=0 := by
    constructor
    · change dot (γ t) (Real.sin t • R z)=0
      rw [hpos,dotSmulRight,hR,dotAddLeft,dotSmulLeft,dotSmulLeft,
        show dot x z=0 from hzt,show dot (y-ambientAct A x) z=0 from hzn]
      ring
    · rw [hvelN,dotSmulRight,hR,dotAddLeft,dotSmulLeft,dotSmulLeft,
        show dot x z=0 from hzt,show dot (y-ambientAct A x) z=0 from hzn]
      ring
  obtain ⟨hxt,hyt,hut'⟩ := hγ.2.1 t
  have hju := horth u hut hun
  have hkv := horth v hvt hvn
  have hg := actualNavigationNormalPrimalHessian F A hA hNav (γ t) (deriv γ t)
    _ _ hxt hyt hut' hju.1 hkv.1 hju.2 hkv.2
  have hm := actualNavigationMomentumDirection F A hA hNav (γ t) (deriv γ t) hxt hyt hut'
  have hr := actualNavigationMomentumLengthConstant F A hA hNav hAtlas γ hγ t
  rw [hinit,hvel] at hr
  have hcoef : 1/(1+dot (deriv γ t-ambientAct A (γ t)) (ambientAct A (γ t)))=
      roundLength (primalMomentum F x y) := by
    have he := hm.2.2.2.2
    rw [hr] at he
    have hne : 1+dot (deriv γ t-ambientAct A (γ t)) (ambientAct A (γ t))≠0 := by
      intro hh;rw [hh,mul_zero] at he;norm_num at he
    exact (div_eq_iff hne).2 he.symm
  change fibreHessian F.F (γ t) (deriv γ t)
    (actualFamilyVariation P (x,y) (0,u) t).1 (actualFamilyVariation P (x,y) (0,v) t).1=_
  rw [hJ,hK,hg,dotSmulLeft,dotSmulRight,hR,div_eq_mul_inv,←one_div,hcoef]
  ring

end
end HomogeneousRanders
