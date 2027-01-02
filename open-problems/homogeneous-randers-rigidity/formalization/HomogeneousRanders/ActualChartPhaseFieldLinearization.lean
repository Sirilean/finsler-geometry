import HomogeneousRanders.ActualUnitFlowGeodesicRegistration

/-! Exact derivative of the true first-order chart spray field.
Its first component is the velocity variation; the second
component is precisely the two original spray partials. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff

theorem actualChartPhaseFieldDifferentiable {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q v : Vec (Fin n))
    (hq : q∈C.U) (hv : v≠0) :
    DifferentiableAt ℝ (actualChartPhaseField (chartEnergy F C)) (q,v) := by
  have hG := (actualCanonicalSpraySmooth F C q v hq hv).differentiableAt (by simp)
  exact differentiableAt_snd.prodMk (hG.const_smul (-2:ℝ))

theorem actualChartPhaseFieldDerivative {n : ℕ} (L : LocalL n)
    (q v j w : Vec (Fin n))
    (hs : DifferentiableAt ℝ (Function.uncurry (spray L)) (q,v)) :
    fderiv ℝ (actualChartPhaseField L) (q,v) (j,w)=
      (w,(-2:ℝ) • (fderiv ℝ (fun p=>spray L p v) q j+
        fderiv ℝ (spray L q) v w)) := by
  let G := Function.uncurry (spray L)
  have h1 := hasFDerivAt_snd (𝕜:=ℝ) (p:=(q,v))
  have h2 := hs.hasFDerivAt.const_smul (-2:ℝ)
  have hB := h1.prodMk h2
  have hB' : HasFDerivAt (actualChartPhaseField L)
    ((ContinuousLinearMap.snd ℝ _ _).prod ((-2:ℝ) • fderiv ℝ G (q,v))) (q,v) := hB
  rw [hB'.fderiv]
  have hqmap : HasFDerivAt (fun p : Vec (Fin n) => (p,v))
    ((ContinuousLinearMap.id ℝ _).prod (0 : Vec (Fin n) →L[ℝ] Vec (Fin n))) q := by
    simpa using (hasFDerivAt_id q).prodMk (hasFDerivAt_const v q)
  have hvmap : HasFDerivAt (fun p : Vec (Fin n) => (q,p))
    ((0 : Vec (Fin n) →L[ℝ] Vec (Fin n)).prod (ContinuousLinearMap.id ℝ _)) v := by
    simpa using (hasFDerivAt_const q v).prodMk (hasFDerivAt_id v)
  have hq := congrArg (fun D : Vec (Fin n)→L[ℝ]Vec (Fin n)=>D j)
    (hs.hasFDerivAt.comp q hqmap).fderiv
  have hv := congrArg (fun D : Vec (Fin n)→L[ℝ]Vec (Fin n)=>D w)
    (hs.hasFDerivAt.comp v hvmap).fderiv
  change fderiv ℝ (fun p=>spray L p v) q j=fderiv ℝ G (q,v) (j,0) at hq
  change fderiv ℝ (spray L q) v w=fderiv ℝ G (q,v) (0,w) at hv
  rw [hq,hv]
  change (w,(-2:ℝ) • fderiv ℝ G (q,v) (j,w))=
    (w,(-2:ℝ) • (fderiv ℝ G (q,v) (j,0)+fderiv ℝ G (q,v) (0,w)))
  rw [←map_add]
  rw [show (j,(0 : Vec (Fin n)))+((0 : Vec (Fin n)),w)=(j,w) by simp]

theorem actualChartPhaseReadFirstDerivative {ι : Type*} [Fintype ι] {n : ℕ}
    (C : SphereChart ι n) (z U : Vec ι×Vec ι) (hz : z.1∈C.X '' C.U) :
    (fderiv ℝ (actualChartPhaseRead C) z U).1=fderiv ℝ C.Y z.1 U.1 := by
  have hψ := (actualChartPhaseReadSmooth C z hz).differentiableAt (by simp)
  have hfst := (ContinuousLinearMap.fst ℝ (Vec (Fin n)) (Vec (Fin n))).hasFDerivAt.comp z hψ.hasFDerivAt
  have hY := (C.smoothY.contDiffAt (C.YdomainOpen.mem_nhds (C.imageInYdomain hz))).differentiableAt (by simp)
  have hY' := hY.hasFDerivAt.comp z (ContinuousLinearMap.fst ℝ (Vec ι) (Vec ι)).hasFDerivAt
  have he := hfst.unique hY'
  exact congrArg (fun A : (Vec ι×Vec ι)→L[ℝ]Vec (Fin n)=>A U) he

end
end HomogeneousRanders
