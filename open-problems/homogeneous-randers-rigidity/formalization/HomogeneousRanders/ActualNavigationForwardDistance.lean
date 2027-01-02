import HomogeneousRanders.ActualNavigationDistanceRoot

/-! The actual navigation forward distance is the unique root
of the principal backward-wind angle equation. Every admissible
path has at least that length by the cumulative clock and
strict monotonicity. The true geodesic formula supplies a
single smooth constant-speed path attaining the root. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Set Filter Topology MeasureTheory
variable {n : ℕ}

theorem actualRoundPrincipalPolar (hn : 1≤n) (x y : Vec (Fin (n+1)))
    (hx : OnSphere x) (hy : OnSphere y) :
    ∃ v,Tangent x v ∧ dot v v=1 ∧
      y=Real.cos (Real.arccos (dot x y)) • x+Real.sin (Real.arccos (dot x y)) • v := by
  obtain ⟨t,u,hut,hu,hyu,hcos⟩ := actualRoundUnitPairPolar hn x y hx hy
  let a := dot x y
  let T := Real.arccos a
  let w := y-a • x
  have hw : Tangent x w := by
    change dot x (y-a • x)=0
    rw [dotSubRight,dotSmulRight,show dot x x=1 from hx,mul_one];exact sub_self a
  have hww : dot w w=1-a^2 := by
    unfold w
    rw [dotSubLeft,dotSubRight,dotSubRight,dotSmulRight,dotSmulLeft,
      dotSmulLeft,dotSmulRight,show dot x x=1 from hx,show dot y y=1 from hy,dotComm y x]
    dsimp [a];ring
  have ha := actualRoundUnitDotBounds x y hx hy
  have hcosT : Real.cos T=a := Real.cos_arccos ha.1 ha.2
  have hsinT : Real.sin T=roundLength w := by rw [Real.sin_arccos];unfold roundLength;rw [hww]
  let v := if h : w=0 then u else (roundLength w)⁻¹ • w
  have hvt : Tangent x v := by
    by_cases h : w=0
    · simpa [v,h] using hut
    · simpa [v,h] using tangentScaled x w ((roundLength w)⁻¹) hw
  have hv1 : dot v v=1 := by
    by_cases h : w=0
    · simpa [v,h] using hu
    · simpa [v,h] using normalizedRoundDirection w h
  refine ⟨v,hvt,hv1,?_⟩
  change y=Real.cos T • x+Real.sin T • v
  rw [hcosT,hsinT]
  by_cases h : w=0
  · rw [h,show roundLength (0:Vec (Fin (n+1)))=0 by simp [roundLength,dot],zero_smul,add_zero]
    exact sub_eq_zero.mp h
  · rw [show v=(roundLength w)⁻¹ • w by simp [v,h],smul_smul,
      mul_inv_cancel₀ (ne_of_gt (roundLengthPositive w h)),one_smul]
    unfold w;abel

theorem actualNavigationRootRealized (hn : 1≤n)
    (F : SphereMetric (Fin (n+1))) (A : CWMatrix n) (b : ℝ)
    (hA : Skew A) (hb : ConstantLength A b) (hNav : NavigationSupport F.F A)
    (x y : Vec (Fin (n+1))) (hx : OnSphere x) (hy : OnSphere y)
    (T : ℝ) (hT : 0≤T) (hroot : actualNavigationAngle A b x y T=T) :
    ∃ p : PiecewiseCurve x y,curveLength F p=T := by
  let z := actualNavigationRotation A b (-T) y
  have hz : OnSphere z := (actualNavigationRotationDot A b hA hb (-T) y y).trans hy
  obtain ⟨v,hvt,hv1,hpolar⟩ := actualRoundPrincipalPolar hn x z hx hz
  change Real.arccos (dot x z)=T at hroot
  rw [hroot] at hpolar
  let w := v+ambientAct A x
  have hw := actualNavigationRoundDirectionUnit F A hA hNav x v hx hvt hv1
  let hAtlas := actualRoundSphereAtlas n
  let P := actualUnitFlowFamily F hAtlas
  let γ := fun t=>(P.flow (x,w) t).1
  have hstate : (x,w)∈finslerUnitTangentLocus F := ⟨hx,hw.1,hw.2.1⟩
  have hγ := (P.geodesic (x,w) hstate).1
  have hγ0 : γ 0=x := congrArg Prod.fst (P.initial (x,w))
  have hd0 : deriv γ 0=w := by rw [(P.geodesic (x,w) hstate).2 0,P.initial]
  have hFormula := actualNavigationGeodesicFormula F A b hA hb hNav hAtlas γ hγ T
  rw [hγ0,hd0,show w-ambientAct A x=v by simp [w],←hpolar] at hFormula
  have hγT : γ T=y := by
    rw [hFormula]
    change actualNavigationRotation A b T (actualNavigationRotation A b (-T) y)=y
    have h := actualNavigationRotationInverse A b (-T) hA hb y
    rw [neg_neg] at h;exact h
  let δ := fun s=>γ (T*s)
  have hδC : ContDiff ℝ ∞ δ := hγ.1.comp (by fun_prop : ContDiff ℝ ∞ (fun s : ℝ => T*s))
  let p : PiecewiseCurve x y :=
    { γ:=δ,start:=by simp [δ,hγ0],finish:=by simp [δ,hγT],
      staysOnSphere:=fun s _=>(hγ.2.1 (T*s)).1,continuous:=hδC.continuous.continuousOn,
      partitionCount:=0,partition:=fun i : Fin 2=>i.val,
      partitionStart:=by norm_num,partitionEnd:=by norm_num,
      partitionStrict:=by intro i j h;change (i.val : ℝ) < (j.val : ℝ); exact_mod_cast (show i.val < j.val from h),
      differentiablePieces:=fun i=>(hδC.of_le (by simp : (1:WithTop ℕ∞)≤∞)).contDiffOn }
  refine ⟨p,?_⟩
  have hspeed (s : ℝ) : F.F (δ s) (deriv δ s)=T := by
    have hd := ((hγ.1.differentiable (by simp) (T*s)).hasDerivAt).scomp s ((hasDerivAt_id s).const_mul T)
    have he : deriv δ s=T • deriv γ (T*s) := by simpa [δ] using hd.deriv
    rw [he]
    obtain ⟨hxs,hys,hus⟩ := hγ.2.1 (T*s)
    change F.F (γ (T*s)) (T • deriv γ (T*s))=T
    by_cases hT0 : T=0
    · rw [show T • deriv γ (T*s) = 0 by exact (congrArg (fun r : ℝ => r • deriv γ (T*s)) hT0).trans (zero_smul ℝ _), F.zero _ hxs]; exact hT0.symm
    · rw [F.posHomogeneous _ _ _ hxs hys (lt_of_le_of_ne hT (Ne.symm hT0)),hus,mul_one]
  change (∫ s in (0:ℝ)..1,F.F (δ s) (deriv δ s))=T
  rw [show (fun s=>F.F (δ s) (deriv δ s))=(fun _=>T) from funext hspeed]
  simp

theorem actualNavigationForwardDistance (hn : 1≤n)
    (F : SphereMetric (Fin (n+1))) (A : CWMatrix n) (b : ℝ)
    (hA : Skew A) (hb : ConstantLength A b) (hb0 : 0≤b) (hb1 : b<1)
    (hNav : NavigationSupport F.F A)
    (x y : Vec (Fin (n+1))) (hx : OnSphere x) (hy : OnSphere y) :
    ∃! T : ℝ, T∈Icc (0:ℝ) Real.pi ∧
      actualNavigationAngle A b x y T=T ∧ forwardDistance F x y=T := by
  obtain ⟨T,hT,hroot⟩ := actualNavigationRootExists A b x y
  obtain ⟨p,hp⟩ := actualNavigationRootRealized hn F A b hA hb hNav x y hx hy T hT.1 hroot
  have hstrict := actualNavigationRootStrict A b hA hb hb0 hb1 x y hx hy
  have hmin : ∀ s∈{z : ℝ | ∃ p : PiecewiseCurve x y,z=curveLength F p},T≤s := by
    rintro s ⟨q,rfl⟩
    have h := actualNavigationPathLower F A b hA hb hb0 hb1 hNav q
    change actualNavigationAngle A b x y (curveLength F q)≤curveLength F q at h
    by_contra! hlt
    have hh := hstrict hlt
    change curveLength F q-actualNavigationAngle A b x y (curveLength F q)<
      T-actualNavigationAngle A b x y T at hh
    rw [hroot,sub_self] at hh
    linarith
  have hdist : forwardDistance F x y=T := by
    unfold forwardDistance
    apply le_antisymm
    · exact csInf_le ⟨_,hmin⟩ ⟨p,hp.symm⟩
    · exact le_csInf ⟨_,⟨p,hp.symm⟩⟩ hmin
  refine ⟨T,⟨hT,hroot,hdist⟩,?_⟩
  intro s hs
  exact hs.2.2.symm.trans hdist

end
end HomogeneousRanders
