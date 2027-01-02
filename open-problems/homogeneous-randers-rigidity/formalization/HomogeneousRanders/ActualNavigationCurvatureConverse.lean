import HomogeneousRanders.ActualNavigationUnitFlag
import HomogeneousRanders.CanonicalSprayHomogeneity

/-! Positive degree-two homogeneity of the original canonical
curvature follows by differentiating the already established
actual spray scaling. This transfers the unit-flag calculation
to every nonzero flagpole of the original Finsler metric. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology
variable {m d : ℕ}

theorem actualNavigationBasePartialScale
    (C : SphereChart (Fin m) d) (f : LocalL d) (q v : Vec (Fin d))
    (hq : q∈C.U) (a c : ℝ) (j : Fin d)
    (hs : ∀ p∈C.U,f p (a • v)=c*f p v)
    (h1 : DifferentiableAt ℝ (fun p=>f p (a • v)) q)
    (h2 : DifferentiableAt ℝ (fun p=>f p v) q) :
    dX f q (a • v) j=c*dX f q v j := by
  have he : (fun p=>c*f p v)=ᶠ[nhds q](fun p=>f p (a • v)) := by
    filter_upwards [C.openU.mem_nhds hq] with p hp
    exact (hs p hp).symm
  have hh := (h2.hasFDerivAt.const_mul c).congr_of_eventuallyEq he.symm
  exact congrArg (fun B : Vec (Fin d)→L[ℝ]ℝ=>B (localBasis j)) (h1.hasFDerivAt.unique hh)

theorem actualNavigationVerticalPartialScale
    (f : LocalL d) (q v : Vec (Fin d))
    (hv : v≠0) (a c : ℝ) (ha : 0<a) (j : Fin d)
    (hs : ∀ w≠0,f q (a • w)=c*f q w)
    (h1 : DifferentiableAt ℝ (f q) (a • v))
    (h2 : DifferentiableAt ℝ (f q) v) :
    a*dY f q (a • v) j=c*dY f q v j := by
  let w := fun s : ℝ=>v+s • localBasis j
  have hw := affineHasDerivAt v (localBasis j) 0
  have hw1 := hw.const_smul a
  have h1z : DifferentiableAt ℝ (f q) (a • w 0) := by simpa [w] using h1
  have h2z : DifferentiableAt ℝ (f q) (w 0) := by simpa [w] using h2
  have h1d := h1z.hasFDerivAt.comp_hasDerivAt 0 hw1
  have h2d := (h2z.hasFDerivAt.comp_hasDerivAt 0 hw).const_mul c
  have hnear : ∀ᶠ s in nhds (0:ℝ),a • w s≠0 :=
    hw1.continuousAt.eventually (isOpen_compl_singleton.mem_nhds (by simpa [w] using smul_ne_zero ha.ne' hv))
  have he : (fun s=>c*f q (w s))=ᶠ[nhds (0:ℝ)](fun s=>f q (a • w s)) := by
    filter_upwards [hnear] with s hs'
    exact (hs (w s) (fun heq => hs' (by rw [heq, smul_zero]))).symm
  have h := h1d.unique (h2d.congr_of_eventuallyEq he.symm)
  simpa [w,dY,map_smul,smul_eq_mul] using h

theorem actualNavigationSprayBaseScale
    (F : SphereMetric (Fin m)) (C : SphereChart (Fin m) d)
    (q v : Vec (Fin d)) (hq : q∈C.U) (hv : v≠0) (a : ℝ) (ha : 0<a)
    (i j : Fin d) :
    dX (sprayComp (chartEnergy F C) i) q (a • v) j=
      a^2*dX (sprayComp (chartEnergy F C) i) q v j := by
  let f := sprayComp (chartEnergy F C) i
  have h1 := (contDiffAt_pi.1 (actualCanonicalSpraySmooth F C q (a • v) hq (smul_ne_zero ha.ne' hv))) i
  have h2 := (contDiffAt_pi.1 (actualCanonicalSpraySmooth F C q v hq hv)) i
  exact actualNavigationBasePartialScale C f q v hq a (a^2) j
    (fun p hp=>congrFun (actualCanonicalSprayScale F C p v hp hv a ha) i)
    ((h1.comp (g := fun z : Vec (Fin d) × Vec (Fin d) => f z.1 z.2) q (by fun_prop : ContDiffAt ℝ ∞ (fun p : Vec (Fin d)=>(p,a • v)) q)).differentiableAt (by simp))
    ((h2.comp (g := fun z : Vec (Fin d) × Vec (Fin d) => f z.1 z.2) q (by fun_prop : ContDiffAt ℝ ∞ (fun p : Vec (Fin d)=>(p,v)) q)).differentiableAt (by simp))

theorem actualNavigationSprayVerticalScale
    (F : SphereMetric (Fin m)) (C : SphereChart (Fin m) d)
    (q v : Vec (Fin d)) (hq : q∈C.U) (hv : v≠0) (a : ℝ) (ha : 0<a)
    (i j : Fin d) :
    dY (sprayComp (chartEnergy F C) i) q (a • v) j=
      a*dY (sprayComp (chartEnergy F C) i) q v j := by
  let f := sprayComp (chartEnergy F C) i
  have h1 := (contDiffAt_pi.1 (actualCanonicalSpraySmooth F C q (a • v) hq (smul_ne_zero ha.ne' hv))) i
  have h2 := (contDiffAt_pi.1 (actualCanonicalSpraySmooth F C q v hq hv)) i
  have h := actualNavigationVerticalPartialScale f q v hv a (a^2) ha j
    (fun w hw=>congrFun (actualCanonicalSprayScale F C q w hq hw a ha) i)
    ((h1.comp (a • v) (by fun_prop : ContDiffAt ℝ ∞ (fun w : Vec (Fin d)=>(q,w)) (a • v))).differentiableAt (by simp))
    ((h2.comp v (by fun_prop : ContDiffAt ℝ ∞ (fun w : Vec (Fin d)=>(q,w)) v)).differentiableAt (by simp))
  apply (mul_left_cancel₀ ha.ne')
  rw [h]
  ring

theorem actualNavigationSprayMixedScale
    (F : SphereMetric (Fin m)) (C : SphereChart (Fin m) d)
    (q v : Vec (Fin d)) (hq : q∈C.U) (hv : v≠0) (a : ℝ) (ha : 0<a)
    (i j k : Fin d) :
    dX (fun p w=>dY (sprayComp (chartEnergy F C) i) p w j) q (a • v) k=
      a*dX (fun p w=>dY (sprayComp (chartEnergy F C) i) p w j) q v k := by
  let f := sprayComp (chartEnergy F C) i
  let g := fun p w=>dY f p w j
  have h1 := (contDiffAt_pi.1 (actualCanonicalSpraySmooth F C q (a • v) hq (smul_ne_zero ha.ne' hv))) i
  have h2 := (contDiffAt_pi.1 (actualCanonicalSpraySmooth F C q v hq hv)) i
  have h1' := localSmoothPartialY f q (a • v) h1 j
  have h2' := localSmoothPartialY f q v h2 j
  exact actualNavigationBasePartialScale C g q v hq a a k
    (fun p hp=>actualNavigationSprayVerticalScale F C p v hp hv a ha i j)
    ((h1'.comp (g := fun z : Vec (Fin d) × Vec (Fin d) => g z.1 z.2) q (by fun_prop : ContDiffAt ℝ ∞ (fun p : Vec (Fin d)=>(p,a • v)) q)).differentiableAt (by simp))
    ((h2'.comp (g := fun z : Vec (Fin d) × Vec (Fin d) => g z.1 z.2) q (by fun_prop : ContDiffAt ℝ ∞ (fun p : Vec (Fin d)=>(p,v)) q)).differentiableAt (by simp))

theorem actualNavigationSpraySecondVerticalScale
    (F : SphereMetric (Fin m)) (C : SphereChart (Fin m) d)
    (q v : Vec (Fin d)) (hq : q∈C.U) (hv : v≠0) (a : ℝ) (ha : 0<a)
    (i j k : Fin d) :
    dY (fun p w=>dY (sprayComp (chartEnergy F C) i) p w j) q (a • v) k=
      dY (fun p w=>dY (sprayComp (chartEnergy F C) i) p w j) q v k := by
  let f := sprayComp (chartEnergy F C) i
  let g := fun p w=>dY f p w j
  have h1 := (contDiffAt_pi.1 (actualCanonicalSpraySmooth F C q (a • v) hq (smul_ne_zero ha.ne' hv))) i
  have h2 := (contDiffAt_pi.1 (actualCanonicalSpraySmooth F C q v hq hv)) i
  have h1' := localSmoothPartialY f q (a • v) h1 j
  have h2' := localSmoothPartialY f q v h2 j
  have h := actualNavigationVerticalPartialScale g q v hv a a ha k
    (fun w hw=>actualNavigationSprayVerticalScale F C q w hq hw a ha i j)
    ((h1'.comp (a • v) (by fun_prop : ContDiffAt ℝ ∞ (fun w : Vec (Fin d)=>(q,w)) (a • v))).differentiableAt (by simp))
    ((h2'.comp v (by fun_prop : ContDiffAt ℝ ∞ (fun w : Vec (Fin d)=>(q,w)) v)).differentiableAt (by simp))
  exact mul_left_cancel₀ ha.ne' h

theorem actualNavigationCurvatureVelocityScale
    (F : SphereMetric (Fin m)) (C : SphereChart (Fin m) d)
    (q v : Vec (Fin d)) (hq : q∈C.U) (hv : v≠0) (a : ℝ) (ha : 0<a) :
    curvatureMatrix (chartEnergy F C) q (a • v)=a^2 • curvatureMatrix (chartEnergy F C) q v := by
  ext i j
  unfold curvatureMatrix
  simp only [Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,actualNavigationSprayBaseScale F C q v hq hv a ha,
    actualNavigationSprayMixedScale F C q v hq hv a ha,
    actualNavigationSpraySecondVerticalScale F C q v hq hv a ha,
    actualNavigationSprayVerticalScale F C q v hq hv a ha,
    actualCanonicalSprayScale F C q v hq hv a ha]
  let L := chartEnergy F C
  have h1 : (∑ k : Fin d,a*v k*(a*dX (fun p w=>dY (sprayComp L i) p w j) q v k))=
      a^2*∑ k : Fin d,v k*dX (fun p w=>dY (sprayComp L i) p w j) q v k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro k _;ring
  have h2 : (∑ k : Fin d,2*(a^2*spray L q v k)*dY (fun p w=>dY (sprayComp L i) p w j) q v k)=
      a^2*∑ k : Fin d,2*spray L q v k*dY (fun p w=>dY (sprayComp L i) p w j) q v k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro k _;ring
  have h3 : (∑ k : Fin d,(a*dY (sprayComp L i) q v k)*(a*dY (sprayComp L k) q v j))=
      a^2*∑ k : Fin d,dY (sprayComp L i) q v k*dY (sprayComp L k) q v j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro k _;ring
  rw [h1,h2,h3]
  unfold L
  ring

theorem actualNavigationConverseConstantFlag
    (F : SphereMetric (Fin m)) (A : Matrix (Fin m) (Fin m) ℝ) (b : ℝ)
    (hA : Skew A) (hb : ConstantLength A b) (hNav : NavigationSupport F.F A)
    (hAtlas : HasAtlas (ι:=Fin m) d) :
    ConstantFlag d F 1 := by
  refine ⟨hAtlas,?_⟩
  intro C q v hq hv
  let y := fderiv ℝ C.X q v
  let r := F.F (C.X q) y
  have hy := C.tangentImage q hq v
  have hr : 0<r := F.positive _ _ (C.sphereImage q hq) hy (chartTangentNonzero C q v hq hv)
  let w := r⁻¹ • v
  have hw : w≠0 := smul_ne_zero (inv_ne_zero hr.ne') hv
  have huv : F.F (C.X q) (fderiv ℝ C.X q w)=1 := by
    dsimp [w,y,r]
    rw [map_smul,F.posHomogeneous _ _ _ (C.sphereImage q hq) hy (inv_pos.mpr hr),inv_mul_cancel₀ hr.ne']
  have hvw : r • w=v := by dsimp [w];rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  have hUnit := actualNavigationUnitFlagEquation F A b hA hb hNav hAtlas C q w hq huv
  have hG := chartGScale F C q w hq hw r hr
  have hR := actualNavigationCurvatureVelocityScale F C q w hq hw r hr
  have hE := chartEnergyScale F C q w hq r hr
  rw [hvw] at hG hR hE
  intro u hnormal
  rw [hG,←hvw,bilinearSmulFirst] at hnormal
  have hn : bilinear (gMatrix (chartEnergy F C) q w) w u=0 :=
    (mul_eq_zero.mp hnormal).resolve_left hr.ne'
  have h := hUnit u hn
  rw [hG,hR,hE,matrixActSmulActual,bilinearSmulFirst,h]
  ring

end
end HomogeneousRanders
