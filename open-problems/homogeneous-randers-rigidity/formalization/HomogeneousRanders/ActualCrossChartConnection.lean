import HomogeneousRanders.ActualCrossChartSpray
import HomogeneousRanders.LocalODE

/-! Derive the genuine canonical connection change under
overlapping sphere charts from the true spray transformation.
First differentiate in velocity; symmetry of the transition
map Hessian gives the exact connection law. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

theorem actualCrossChartSprayPointwise {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C D : SphereChart ι n)
    (q v : Vec (Fin n)) (hq : q∈C.U) (hv : v≠0)
    (ht : C.X q∈D.X '' D.U) :
    let a := sphereChartTransition C D
    (-2:ℝ) • spray (chartEnergy F D) (a q) (fderiv ℝ a q v)=
      ((fderiv ℝ (fderiv ℝ a) q) v) v+
        fderiv ℝ a q ((-2:ℝ) • spray (chartEnergy F C) q v) := by
  let a := sphereChartTransition C D
  obtain ⟨Q,V,hQ0,hV0,ε,hε,hsol⟩ := actualLocalCanonicalGeodesicSolution F C q v hq hv
  have h0 : (0:ℝ)∈Set.Ioo (-ε) ε := ⟨by linarith,hε⟩
  obtain ⟨hQ,hV⟩ := hsol 0 h0
  have h := (actualCrossChartPreservesSpray F C D Q V 0
    (by rwa [hQ0]) (by rwa [hV0]) (by rwa [hQ0]) hQ hV).2
  have ha := actualChartTransitionSmooth C D q hq ht
  have ha' : DifferentiableAt ℝ (fderiv ℝ a) (Q 0) := by
    rw [hQ0]
    exact ha.fderiv_right (m := ∞) (by simp) |>.differentiableAt (by simp)
  have hd := (ha'.hasFDerivAt.comp_hasDerivAt (0:ℝ) hQ).clm_apply hV
  have he := h.unique hd
  simpa [a,hQ0,hV0] using he

theorem actualCrossChartConnectionPointwise {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C D : SphereChart ι n)
    (q v w : Vec (Fin n)) (hq : q∈C.U) (hv : v≠0)
    (ht : C.X q∈D.X '' D.U) :
    let a := sphereChartTransition C D
    fderiv ℝ (spray (chartEnergy F D) (a q)) (fderiv ℝ a q v) (fderiv ℝ a q w)+
      ((fderiv ℝ (fderiv ℝ a) q) v) w=
      fderiv ℝ a q (fderiv ℝ (spray (chartEnergy F C) q) v w) := by
  let a := sphereChartTransition C D
  let A := fderiv ℝ a q
  let H := fderiv ℝ (fderiv ℝ a) q
  let L := chartEnergy F C
  let M := chartEnergy F D
  have hA := actualChartTransitionSmooth C D q hq ht
  have hsym := (hA.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))).isSymmSndFDerivAt (by simp) v w
  have hvA : A v≠0 := fun h => hv (actualChartTransitionDerivativeInjective C D q hq ht (by simpa [A,a] using h))
  have hqD : a q∈D.U := chartInverseInDomain D _ ht
  have hC := (actualCanonicalSpraySmooth F C q v hq hv).differentiableAt (by simp)
  have hD := (actualCanonicalSpraySmooth F D (a q) (A v) hqD hvA).differentiableAt (by simp)
  have hmapC : HasFDerivAt (fun x : Vec (Fin n) => (q,x))
      ((0 : Vec (Fin n) →L[ℝ] Vec (Fin n)).prod (ContinuousLinearMap.id ℝ _)) v := by
    simpa using (hasFDerivAt_const q v).prodMk (hasFDerivAt_id v)
  have hmapD : HasFDerivAt (fun x : Vec (Fin n) => (a q,x))
      ((0 : Vec (Fin n) →L[ℝ] Vec (Fin n)).prod (ContinuousLinearMap.id ℝ _)) (A v) := by
    simpa using (hasFDerivAt_const (a q) (A v)).prodMk (hasFDerivAt_id (A v))
  have hC' : DifferentiableAt ℝ (spray L q) v :=
    (hC.hasFDerivAt.comp v hmapC).differentiableAt
  have hD' : DifferentiableAt ℝ (spray M (a q)) (A v) :=
    (hD.hasFDerivAt.comp (A v) hmapD).differentiableAt
  let z := fun s : ℝ => v+s • w
  have hz := affineHasDerivAt v w 0
  have hAz := A.hasFDerivAt.comp_hasDerivAt (0:ℝ) hz
  have hleft := (hD'.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ)
    (show HasDerivAt (fun s => A (z s)) (A w) 0 from hAz) (by simp [z])).const_smul (-2:ℝ)
  have hHv := H.hasFDerivAt.comp_hasDerivAt (0:ℝ) hz
  have hH2 := hHv.clm_apply hz
  have hCz := (hC'.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hz (by simp)).const_smul (-2:ℝ)
  have hright := hH2.add (A.hasFDerivAt.comp_hasDerivAt (0:ℝ) hCz)
  have hnear : ∀ᶠ s in nhds 0, z s≠0 := hz.continuousAt.eventually_ne (by simpa [z] using hv)
  have he : (fun s => H (z s) (z s)+A ((-2:ℝ) • spray L q (z s)))=ᶠ[nhds 0]
      (fun s => (-2:ℝ) • spray M (a q) (A (z s))) := by
    filter_upwards [hnear] with s hs
    exact (actualCrossChartSprayPointwise F C D q (z s) hq hs ht).symm
  have he' := hleft.unique (hright.congr_of_eventuallyEq he.symm)
  simp only [Function.comp_apply,zero_smul,add_zero,map_smul] at he'
  funext i
  have hi := congrFun he' i
  simp only [H,A,a,L,M,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hsym] at hi ⊢
  linarith

end
end HomogeneousRanders
