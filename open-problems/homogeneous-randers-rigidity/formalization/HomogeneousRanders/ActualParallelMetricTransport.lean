import HomogeneousRanders.ActualParallelAmbientFlow

/-! The ambient vertical acceleration derivative is exactly
the connection coefficient in a true chart. Differentiating
the sphere tangent identity proves that the ambient linear ODE
preserves the tangent bundle. The coordinate covariant
derivative of an actual solution then vanishes. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set
open scoped BigOperators ContDiff

theorem actualParallelCoefficientChartFormula {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q v j : Vec (Fin n))
    (hq : q∈C.U) (hv : v≠0)
    (hunit : F.F (C.X q) (fderiv ℝ C.X q v)=1) :
    chartParallelAmbientCoefficient F C (C.X q) (fderiv ℝ C.X q v)
      (fderiv ℝ C.X q j)=
      ((fderiv ℝ (fderiv ℝ C.X) q) v) j-
      fderiv ℝ C.X q (matrixAct (sprayVerticalMatrix (chartEnergy F C) q v) j) := by
  let x := C.X q
  let X := fderiv ℝ C.X q
  let H := fderiv ℝ (fderiv ℝ C.X) q
  let y := X v
  let w := X j
  let L := chartEnergy F C
  have hx : OnSphere x := C.sphereImage q hq
  have hy : Tangent x y := C.tangentImage q hq v
  have hw : Tangent x w := C.tangentImage q hq j
  have hproj : tangentProjection x w=w := by unfold Tangent at hw;rw [normalProjectionFormula _ _ hx,hw,zero_smul,sub_zero]
  have hC : x∈C.X '' C.U := ⟨q,hq,rfl⟩
  have hs := (chartAmbientSprayExtensionSmooth F C (x,y) ⟨hx,hy,hunit⟩ hC).snd.comp y
    (show ContDiffAt ℝ ∞ (fun u : Vec ι=>(x,u)) y by fun_prop)
  let l := fun t : ℝ=>y+t • w
  let k := fun t : ℝ=>v+t • j
  have hl : HasDerivAt l w 0 := by simpa [l] using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add y
  have hk : HasDerivAt k j 0 := by simpa [k] using ((hasDerivAt_id (0:ℝ)).smul_const j).const_add v
  have hl0 : l 0=y := by simp [l]
  have hk0 : k 0=v := by simp [k]
  have hfun : (fun t=>chartAmbientVelocityAcceleration F C x (l t))=
      (fun t=>H (k t) (k t)+X ((-2:ℝ) • spray L q (k t))) := by
    funext t
    unfold chartAmbientVelocityAcceleration chartAmbientAcceleration l k x y w
    rw [C.leftInverse q hq,map_add,map_smul,chartDifferentialLeftInverse C q v hq,chartDifferentialLeftInverse C q j hq]
  have hleft := (hs.differentiableAt (by simp)).hasFDerivAt
  change HasFDerivAt (chartAmbientVelocityAcceleration F C x)
      (fderiv ℝ (chartAmbientVelocityAcceleration F C x) y) y at hleft
  rw [←hl0] at hleft
  have hleft := hleft.comp_hasDerivAt 0 hl
  have hH := (H.hasFDerivAt.comp_hasDerivAt 0 hk).clm_apply hk
  have hS := ((actualCanonicalSpraySmooth F C q v hq hv).comp v
    (show ContDiffAt ℝ ∞ (fun z : Vec (Fin n)=>(q,z)) v by fun_prop)).differentiableAt (by simp)
  change DifferentiableAt ℝ (spray L q) v at hS
  have hS' := hS.hasFDerivAt
  rw [←hk0] at hS'
  have hSd := hS'.comp_hasDerivAt 0 hk
  have hSN : fderiv ℝ (spray L q) v j=matrixAct (sprayVerticalMatrix L q v) j := by
    exact (actualSprayVerticalMatrixAction F C q v j hq hv).symm
  rw [hk0,hSN] at hSd
  have hright := hH.add (X.hasFDerivAt.comp_hasDerivAt 0 (hSd.const_smul (-2:ℝ)))
  rw [hk0] at hright
  have hh := hleft.unique (hright.congr_of_eventuallyEq (Filter.Eventually.of_forall (funext_iff.mp hfun)))
  have hSym := ((C.smoothX.contDiffAt (C.openU.mem_nhds hq)).of_le
    (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))).isSymmSndFDerivAt (by simp) v j
  change H v j=H j v at hSym
  unfold chartParallelAmbientCoefficient
  simp only [hl0, Function.comp_apply, hk0] at hh
  change (1/2:ℝ) • fderiv ℝ (chartAmbientVelocityAcceleration F C x) y (tangentProjection x w)= H v j-X (matrixAct (sprayVerticalMatrix L q v) j)
  rw [hproj,hh,←hSym,map_smul]
  funext i
  simp [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
  ring

theorem actualChartSecondTangentIdentity {ι : Type*} [Fintype ι] {n : ℕ}
    (C : SphereChart ι n) (q v j : Vec (Fin n)) (hq : q∈C.U) :
    dot (C.X q) (((fderiv ℝ (fderiv ℝ C.X) q) v) j)=
      -dot (fderiv ℝ C.X q v) (fderiv ℝ C.X q j) := by
  let k := fun t : ℝ=>q+t • v
  have hk : HasDerivAt k v 0 := by simpa [k] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add q
  have hk0 : k 0=q := by simp [k]
  have hnear : ∀ᶠ t in nhds (0:ℝ),k t∈C.U :=
    hk.continuousAt.eventually (C.openU.mem_nhds (by rwa [hk0]))
  have hs := C.smoothX.contDiffAt (C.openU.mem_nhds hq)
  have h1 := (hs.differentiableAt (by simp)).hasFDerivAt
  have h2 := ((hs.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  rw [←hk0] at h1 h2
  have hd := dotCurveDerivativeActual (fun t=>C.X (k t)) (fun t=>fderiv ℝ C.X (k t) j) 0 _ _
    (h1.comp_hasDerivAt 0 hk) ((h2.comp_hasDerivAt 0 hk).clm_apply (hasDerivAt_const (0:ℝ) j))
  have he : (fun t=>dot (C.X (k t)) (fderiv ℝ C.X (k t) j))=ᶠ[nhds (0:ℝ)] (fun _=>0) := by
    filter_upwards [hnear] with t ht
    exact C.tangentImage _ ht j
  have hh := hd.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq he)
  simp only [hk0,Function.comp_apply,map_zero,add_zero] at hh
  linarith

theorem actualParallelCoefficientTangencyRate {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (γ : ℝ→Vec (Fin (n+1)))
    (hγ : UnitGeodesic n F γ) (hAtlas : HasAtlas (ι:=Fin (n+1)) n)
    (t : ℝ) (u : Vec (Fin (n+1))) :
    dot (γ t) (actualParallelCoefficientAlong F γ hγ hAtlas t u)= -dot (deriv γ t) u := by
  let C := actualCurveChosenChart hAtlas γ (fun r=>(hγ.2.1 r).1) t
  have ht := actualCurveChosenChartMember hAtlas γ (fun r=>(hγ.2.1 r).1) t
  let q := C.Y (γ t)
  let v := deriv (fun r=>C.Y (γ r)) t
  let w := tangentProjection (γ t) u
  obtain ⟨hq,_,hv,hvn⟩ := geodesicChartVelocity F C γ hγ t ht
  have hX : C.X q=γ t := C.rightInverse _ ht
  have hw : Tangent (γ t) w := normalProjectionNormal _ _ (hγ.2.1 t).1
  obtain ⟨j,hj,_⟩ := C.tangentBijective q hq w (by rwa [hX])
  have hunit : F.F (C.X q) (fderiv ℝ C.X q v)=1 := by rw [hX,hv];exact (hγ.2.1 t).2.2
  have hform := actualParallelCoefficientChartFormula F C q v j hq hvn hunit
  rw [hX,hv,hj] at hform
  have he : chartParallelAmbientCoefficient F C (γ t) (deriv γ t) u=
      chartParallelAmbientCoefficient F C (γ t) (deriv γ t) w := by
    unfold chartParallelAmbientCoefficient
    have hh : tangentProjection (γ t) w=w := by rw [normalProjectionFormula _ _ (hγ.2.1 t).1,hw,zero_smul,sub_zero]
    rw [hh]
  rw [actualParallelCoefficientRegistration F γ hγ hAtlas C t u ht,he,hform,dotSubRight]
  rw [←hX,actualChartSecondTangentIdentity C q v j hq,
    show dot (C.X q) (fderiv ℝ C.X q (matrixAct (sprayVerticalMatrix (chartEnergy F C) q v) j))=0 from C.tangentImage q hq _,
    sub_zero,hv,hj]
  rw [dotSwapActual (deriv γ t) w,normalProjectionPairing _ _ _ (hγ.2.1 t).1 (hγ.2.1 t).2.1,
    dotSwapActual u (deriv γ t)]

theorem actualParallelAmbientSolutionTangent {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (γ : ℝ→Vec (Fin (n+1)))
    (hγ : UnitGeodesic n F γ) (hAtlas : HasAtlas (ι:=Fin (n+1)) n)
    (T : ℝ) (hT : 0≤T) (u : Vec (Fin (n+1))) (hu : Tangent (γ 0) u) :
    ∃ W : ℝ→Vec (Fin (n+1)),W 0=u ∧
      (∀ t∈Icc 0 T,HasDerivAt W (actualParallelCoefficientAlong F γ hγ hAtlas t (W t)) t) ∧
      (∀ t∈Icc 0 T,Tangent (γ t) (W t)) := by
  obtain ⟨W,hW0,hWd⟩ := actualParallelAmbientSolution F γ hγ hAtlas T hT u
  refine ⟨W,hW0,hWd,?_⟩
  intro t ht
  have hh := zeroDerivativeOnInterval (fun r=>dot (γ r) (W r)) 0 t ht.1 (fun r hr=>by
    have h := dotCurveDerivativeActual γ W r _ _ (hγ.1.differentiable (by simp) r).hasDerivAt
      (hWd r ⟨hr.1,hr.2.trans ht.2⟩)
    rw [actualParallelCoefficientTangencyRate F γ hγ hAtlas r (W r),add_neg_cancel] at h
    exact h)
  change dot (γ t) (W t)=0
  dsimp only at hh
  rw [←hh,hW0]
  exact hu

end
end HomogeneousRanders
