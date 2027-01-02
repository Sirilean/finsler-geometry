import HomogeneousRanders.ActualNavigationAngularGram
import HomogeneousRanders.ActualNavigationJacobiWronskian
import HomogeneousRanders.ActualAmbientCovariantNormal

/-! The actual angular Jacobi fields span the original normal
space away from multiples of pi. Metric compatibility and the
canonical conserved Wronskian give their covariant derivative
cot(t)J, without assuming any flag curvature. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology Set
variable {m d : ℕ}

theorem actualNavigationNormalIff
    (F : SphereMetric (Fin m)) (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : Skew A) (hNav : NavigationSupport F.F A)
    (x y u : Vec (Fin m)) (hx : OnSphere x) (hy : Tangent x y)
    (hu : F.F x y=1) (hut : Tangent x u) :
    fibreHessian F.F x y y u=0 ↔ dot (y-ambientAct A x) u=0 := by
  have hyn : y≠0 := by intro h;rw [h,F.zero _ hx] at hu;norm_num at hu
  have h := actualNavigationMomentumDirection F A hA hNav x y hx hy hu
  rw [energyHessianEulerActual F x y u hx hy hut hyn,←primalMomentumPairing F x y u hx hut,
    h.2.2.1,dotSmulLeft]
  exact ⟨fun e=>(mul_eq_zero.mp e).resolve_left (ne_of_gt h.2.2.2.1),
    fun e=>by rw [e,mul_zero]⟩

theorem actualNavigationAngularSpan
    (F : SphereMetric (Fin m)) (A : Matrix (Fin m) (Fin m) ℝ) (b : ℝ)
    (hA : Skew A) (hb : ConstantLength A b) (hNav : NavigationSupport F.F A)
    (hAtlas : HasAtlas (ι:=Fin m) d) (P : ActualUnitFlowFamily F hAtlas)
    (x y : Vec (Fin m)) (hx : OnSphere x) (hy : Tangent x y)
    (hu : F.F x y=1) (t : ℝ) (ht : Real.sin t≠0)
    (Z : Vec (Fin m))
    (hZ : let γ := fun s=>(P.flow (x,y) s).1
      Tangent (γ t) Z ∧ dot (deriv γ t-ambientAct A (γ t)) Z=0) :
    ∃ v,Tangent x v ∧ dot (y-ambientAct A x) v=0 ∧
      (actualFamilyVariation P (x,y) (0,v) t).1=Z := by
  let γ := fun s=>(P.flow (x,y) s).1
  let n := y-ambientAct A x
  let R := actualNavigationRotation A b t
  have hz : (x,y)∈finslerUnitTangentLocus F := ⟨hx,hy,hu⟩
  have hγ := (P.geodesic (x,y) hz).1
  have hinit : γ 0=x := congrArg Prod.fst (P.initial (x,y))
  have hvel : deriv γ 0=y := by rw [(P.geodesic (x,y) hz).2 0,P.initial]
  have hpos := actualNavigationGeodesicFormula F A b hA hb hNav hAtlas γ hγ t
  have hnv := actualNavigationGeodesicRoundVelocity F A b hA hb hNav hAtlas γ hγ t
  dsimp only at hpos hnv
  rw [hinit,hvel] at hpos hnv
  have hR := actualNavigationRotationDot A b hA hb t
  have hRsur : Function.Surjective R :=
    (LinearMap.injective_iff_surjective).mp (navigationLinearDotInjective R hR)
  obtain ⟨v,hv⟩ := hRsur ((Real.sin t)⁻¹ • Z)
  have he1 : Real.cos t*dot x v+Real.sin t*dot n v=0 := by
    have h := hZ.1
    change dot (γ t) Z=0 at h
    have h' : dot (γ t) (R v)=0 := by rw [hv,dotSmulRight,h,mul_zero]
    rw [hpos,hR,dotAddLeft,dotSmulLeft,dotSmulLeft] at h'
    exact h'
  have he2 : -Real.sin t*dot x v+Real.cos t*dot n v=0 := by
    have h := hZ.2
    have h' : dot (deriv γ t-ambientAct A (γ t)) (R v)=0 := by
      rw [hv,dotSmulRight,h,mul_zero]
    rw [hnv,hR,dotAddLeft,dotSmulLeft,dotSmulLeft] at h'
    exact h'
  have htr := Real.cos_sq_add_sin_sq t
  have h1 : Tangent x v := by
    change dot x v=0
    nlinarith [congrArg (fun z=>Real.cos t*z) he1,
      congrArg (fun z=>Real.sin t*z) he2,congrArg (fun z=>z*dot x v) htr]
  have h2 : dot n v=0 := by
    nlinarith [congrArg (fun z=>Real.sin t*z) he1,
      congrArg (fun z=>Real.cos t*z) he2,congrArg (fun z=>z*dot n v) htr]
  refine ⟨v,h1,h2,?_⟩
  rw [actualNavigationAngularVariationFormula F A b hA hb hNav hAtlas P x y v hx hy hu h1 h2 t,hv,
    smul_smul,mul_inv_cancel₀ ht,one_smul]

theorem actualNavigationAngularJacobiCovariance
    (F : SphereMetric (Fin m)) (A : Matrix (Fin m) (Fin m) ℝ) (b : ℝ)
    (hA : Skew A) (hb : ConstantLength A b) (hNav : NavigationSupport F.F A)
    (hAtlas : HasAtlas (ι:=Fin m) d) (P : ActualUnitFlowFamily F hAtlas)
    (x y u : Vec (Fin m)) (hx : OnSphere x) (hy : Tangent x y)
    (hu : F.F x y=1) (hut : Tangent x u)
    (hun : dot (y-ambientAct A x) u=0) (t : ℝ) (ht : Real.sin t≠0) :
    let γ := fun s=>(P.flow (x,y) s).1
    let J := fun s=>(actualFamilyVariation P (x,y) (0,u) s).1
    let hγ := (P.geodesic (x,y) ⟨hx,hy,hu⟩).1
    actualAmbientCovariant F γ J hγ hAtlas t=(Real.cos t/Real.sin t) • J t := by
  let γ := fun s=>(P.flow (x,y) s).1
  let J := fun s=>(actualFamilyVariation P (x,y) (0,u) s).1
  have hz : (x,y)∈finslerUnitTangentLocus F := ⟨hx,hy,hu⟩
  have hγ := (P.geodesic (x,y) hz).1
  have horth := (actualNavigationNormalIff F A hA hNav x y u hx hy hu hut).2 hun
  obtain ⟨hJ,hJ0,-⟩ := actualNormalAngularJacobi P x y u hx hy hut hu horth
  let D := actualAmbientCovariant F γ J hγ hAtlas
  let k := Real.cos t/Real.sin t
  have hpair (v : Vec (Fin m)) (hvt : Tangent x v)
      (hvn : dot (y-ambientAct A x) v=0) :
      let K := fun s=>(actualFamilyVariation P (x,y) (0,v) s).1
      fibreHessian F.F (γ t) (deriv γ t) (D t) (K t)=
        k*fibreHessian F.F (γ t) (deriv γ t) (J t) (K t) := by
    let K := fun s=>(actualFamilyVariation P (x,y) (0,v) s).1
    have hvorth := (actualNavigationNormalIff F A hA hNav x y v hx hy hu hvt).2 hvn
    obtain ⟨hK,hK0,-⟩ := actualNormalAngularJacobi P x y v hx hy hvt hu hvorth
    let E := actualAmbientCovariant F γ K hγ hAtlas
    let M := actualJacobiMetricPair F γ J K
    let a := actualJacobiMetricPair F γ D K
    let b' := actualJacobiMetricPair F γ J E
    have hrs := actualGlobalJacobiWronskianRates F γ J K hγ hJ hK hAtlas
    have hW := zeroDerivativeGlobal (fun s=>a s-b' s) (fun s=>(hrs s).2) t 0
    have hW0 : a 0-b' 0=0 := by change J 0=0 at hJ0; change K 0=0 at hK0; simp [a,b',actualJacobiMetricPair,hJ0,hK0,fibreHessian]
    rw [hW0] at hW
    have hg : M=(fun s=>roundLength (primalMomentum F x y)*(Real.sin s)^2*dot u v) := by
      funext s
      exact actualNavigationAngularGram F A b hA hb hNav hAtlas P x y u v hx hy hu hut hvt hun hvn s
    have hDg := (((Real.hasDerivAt_sin t).pow 2).const_mul
      (roundLength (primalMomentum F x y))).mul_const (dot u v)
    have hm := (hrs t).1
    change HasDerivAt M (a t+b' t) t at hm
    rw [hg] at hm
    have hEq := hm.unique hDg
    change a t=k*M t
    rw [hg]
    dsimp only [k]
    field_simp [ht]
    norm_num at hEq
    linarith only [hEq,hW]
  let Z := D t-k • J t
  obtain ⟨hxt,hyt,hut'⟩ := hγ.2.1 t
  have hDt := actualAmbientCovariantTangent F γ J hγ hJ hAtlas t
  have hDn := actualAmbientCovariantNormal F γ J hγ hJ hAtlas t
  have hZt : Tangent (γ t) Z := by
    change dot (γ t) (D t-k • J t)=0
    rw [dotSubRight,dotSmulRight,show dot (γ t) (D t)=0 from hDt,
      show dot (γ t) (J t)=0 from (hJ.2.1 t).1]
    ring
  have hZn : dot (deriv γ t-ambientAct A (γ t)) Z=0 := by
    apply (actualNavigationNormalIff F A hA hNav (γ t) (deriv γ t) Z hxt hyt hut' hZt).1
    change fibreHessian F.F (γ t) (deriv γ t) (deriv γ t) (D t-k • J t)=0
    change fibreHessian F.F (γ t) (deriv γ t) (deriv γ t) (D t)=0 at hDn
    unfold fibreHessian at hDn ⊢
    rw [map_sub,map_smul,smul_eq_mul,hDn]
    have hj := (hJ.2.1 t).2
    unfold fibreHessian at hj
    rw [hj,mul_zero,sub_zero]
  obtain ⟨v,hvt,hvn,hv⟩ := actualNavigationAngularSpan F A b hA hb hNav hAtlas P x y hx hy hu t ht Z
    ⟨hZt,hZn⟩
  have hp := hpair v hvt hvn
  dsimp only at hp
  rw [hv] at hp
  have hself : fibreHessian F.F (γ t) (deriv γ t) Z Z=0 := by
    change fibreHessian F.F (γ t) (deriv γ t) (D t-k • J t) Z=0
    unfold fibreHessian at hp ⊢
    rw [map_sub (fderiv ℝ (fderiv ℝ (energy F.F (γ t))) (deriv γ t)) (D t) (k • J t),ContinuousLinearMap.sub_apply,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,hp,sub_self]
  have hZ0 : Z=0 := by
    by_contra hne
    have hyn : deriv γ t≠0 := by intro h;rw [h,F.zero _ hxt] at hut';norm_num at hut'
    have hp' := F.strongConvex (γ t) (deriv γ t) Z hxt hyt hyn hZt hne
    rw [hself] at hp'
    exact (lt_irrefl _ hp')
  exact sub_eq_zero.mp hZ0

end
end HomogeneousRanders
