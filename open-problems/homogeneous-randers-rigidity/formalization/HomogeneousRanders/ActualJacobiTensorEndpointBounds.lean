import HomogeneousRanders.ActualJacobiTensorRiccati
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Endpoint estimates for the actual normal Jacobi tensor. Even
though B=VY⁻¹ may blow up at the common endpoint, the actual
sine test field cancels its simple pole. The square completion
and boundary flux are genuinely integrable. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set MeasureTheory
open scoped BigOperators Interval

theorem actualMatrixInverseEntryContinuousAt {k : ℕ}
    (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.det≠0)
    (i j : Fin k) : ContinuousAt (fun B : Matrix (Fin k) (Fin k) ℝ=>B⁻¹ i j) A := by
  have hD : Continuous (fun B : Matrix (Fin k) (Fin k) ℝ=>B.det) := continuous_id.matrix_det
  have hAdj : Continuous (fun B : Matrix (Fin k) (Fin k) ℝ=>B.adjugate i j) := by
    exact (continuous_apply j).comp ((continuous_apply i).comp continuous_id.matrix_adjugate)
  simpa [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul] using (hD.continuousAt.inv₀ hA).mul hAdj.continuousAt

theorem actualJacobiTensorEndpointScaledInverse {k : ℕ}
    (Y V : ℝ→Matrix (Fin k) (Fin k) ℝ) (a : ℝ) (s : Set ℝ)
    (hs : a∉s) (hY0 : Y a=0) (hdet : (V a).det≠0)
    (hY : ∀ i j,HasDerivAt (fun r=>Y r i j) (V a i j) a)
    (hV : ∀ i j,Tendsto (fun r=>V r i j) (nhdsWithin a s) (nhds (V a i j)))
    (hYdet : ∀ᶠ r in nhdsWithin a s,(Y r).det≠0) :
    Tendsto (fun r=>(r-a) • (V r*(Y r)⁻¹)) (nhdsWithin a s)
      (nhds (1:Matrix (Fin k) (Fin k) ℝ)) := by
  let Z := fun r=>(r-a)⁻¹ • Y r
  let l := nhdsWithin a s
  have hZ : Tendsto Z l (nhds (V a)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have hh := (hasDerivAt_iff_tendsto_slope.mp (hY i j)).mono_left (nhdsWithin_mono a (s := s) (by
      intro r hr;change r≠a;intro he;exact hs (he ▸ hr)))
    rw [show slope (fun r => Y r i j) a = (fun r => (r-a)⁻¹ * Y r i j) by funext r; simp [slope_def_module,hY0] ] at hh
    exact hh
  have hVi : Tendsto V l (nhds (V a)) := tendsto_pi_nhds.mpr
    (fun i=>tendsto_pi_nhds.mpr (fun j=>hV i j))
  have hI : Tendsto (fun r=>(Z r)⁻¹) l (nhds ((V a)⁻¹)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact (actualMatrixInverseEntryContinuousAt (V a) hdet i j).tendsto.comp hZ
  have hPair : Tendsto (fun r=>V r*(Z r)⁻¹) l (nhds (V a*(V a)⁻¹)) := by
    exact hVi.mul hI
  rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)] at hPair
  have he : (fun r=>V r*(Z r)⁻¹)=ᶠ[l](fun r=>(r-a) • (V r*(Y r)⁻¹)) := by
    filter_upwards [hYdet,self_mem_nhdsWithin] with r hd hr
    have hn : r-a≠0 := sub_ne_zero.mpr (fun he=>hs (he ▸ hr))
    let k₀ : ℝˣ := Units.mk0 ((r-a)⁻¹) (inv_ne_zero hn)
    have h := (Y r).inv_smul' k₀ (isUnit_iff_ne_zero.mpr hd)
    have h' : (Z r)⁻¹=(r-a) • (Y r)⁻¹ := by
      simpa [Z,k₀,Units.smul_def] using h
    rw [h',Matrix.mul_smul]
  exact hPair.congr' he

theorem actualJacobiSineEndpoint {k : ℕ}
    (Y V : ℝ→Matrix (Fin k) (Fin k) ℝ) (a : ℝ) (s : Set ℝ)
    (hs : a∉s) (hY0 : Y a=0) (hdet : (V a).det≠0)
    (hY : ∀ i j,HasDerivAt (fun r=>Y r i j) (V a i j) a)
    (hV : ∀ i j,Tendsto (fun r=>V r i j) (nhdsWithin a s) (nhds (V a i j)))
    (hYdet : ∀ᶠ r in nhdsWithin a s,(Y r).det≠0)
    (ha : Real.sin a=0) (e : Vec (Fin k)) :
    Tendsto (fun r=>matrixAct (V r*(Y r)⁻¹) (Real.sin r • e)) (nhdsWithin a s)
      (nhds (Real.cos a • e)) := by
  let l := nhdsWithin a s
  have hB := actualJacobiTensorEndpointScaledInverse Y V a s hs hY0 hdet hY hV hYdet
  have hsin := (hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_sin a)).mono_left (nhdsWithin_mono a (s := s) (by
    intro r hr;change r≠a;intro he;exact hs (he ▸ hr)))
  have hsin' : Tendsto (fun r=>Real.sin r/(r-a)) l (nhds (Real.cos a)) := by
    rw [show slope Real.sin a = (fun r => Real.sin r / (r-a)) by funext r; simp [slope_def_field,ha] ] at hsin
    exact hsin
  have hM : Continuous (fun B : Matrix (Fin k) (Fin k) ℝ=>matrixAct B e) := by unfold matrixAct;fun_prop
  have hM' := hM.continuousAt.tendsto.comp hB
  rw [matrixActOne] at hM'
  have hlim := hsin'.smul hM'
  have he : (fun r=>(Real.sin r/(r-a)) • matrixAct ((r-a) • (V r*(Y r)⁻¹)) e)=ᶠ[l]
      (fun r=>matrixAct (V r*(Y r)⁻¹) (Real.sin r • e)) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hn : r-a≠0 := sub_ne_zero.mpr (fun he=>hs (he ▸ hr))
    rw [matrixActSmulActual,matrixActSmulVector,smul_smul,div_mul_cancel₀ _ hn]
  exact hlim.congr' he

theorem actualSineBoundaryFlux {k : ℕ}
    (Y V : ℝ→Matrix (Fin k) (Fin k) ℝ) (a : ℝ) (s : Set ℝ)
    (hs : a∉s) (hY0 : Y a=0) (hdet : (V a).det≠0)
    (hY : ∀ i j,HasDerivAt (fun r=>Y r i j) (V a i j) a)
    (hV : ∀ i j,Tendsto (fun r=>V r i j) (nhdsWithin a s) (nhds (V a i j)))
    (hYdet : ∀ᶠ r in nhdsWithin a s,(Y r).det≠0) (ha : Real.sin a=0) (e : Vec (Fin k)) :
    Tendsto (fun r=>dot (matrixAct (V r*(Y r)⁻¹) (Real.sin r • e)) (Real.sin r • e))
      (nhdsWithin a s) (nhds 0) := by
  have h := actualJacobiSineEndpoint Y V a s hs hY0 hdet hY hV hYdet ha e
  have hf : Tendsto (fun r=>Real.sin r • e) (nhdsWithin a s) (nhds (0:Vec (Fin k))) := by
    have hh := (Real.continuous_sin.smul (continuous_const (y := e))).continuousAt.continuousWithinAt (x := a) (s := s)
    simpa [ha] using hh.tendsto
  have hc : Continuous (fun p : Vec (Fin k)×Vec (Fin k)=>dot p.1 p.2) := by unfold dot;fun_prop
  have hlim := hc.continuousAt.tendsto.comp (h.prodMk_nhds hf)
  simpa [Function.comp_def,dot] using hlim

end
end HomogeneousRanders
