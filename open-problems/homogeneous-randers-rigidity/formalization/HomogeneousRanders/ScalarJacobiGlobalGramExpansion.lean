import HomogeneousRanders.ActualGlobalJacobiPairRates

/-! Reconstruct the exact global Jacobi Gram without stipulating
a global parallel frame. The four actual metric pairings admit
three constant combinations (the scalar inverse fundamental
matrix applied to the fields), proved directly by differentiation.
This gives the original f²,fg,g² Gram formula. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

theorem jacobiPairInvariantCombination (κ M A B C a ad b bd c cd d dd : ℝ → ℝ)
    (hM : ∀ t, HasDerivAt M (A t+B t) t)
    (hA : ∀ t, HasDerivAt A (C t-κ t*M t) t)
    (hB : ∀ t, HasDerivAt B (C t-κ t*M t) t)
    (hC : ∀ t, HasDerivAt C (-κ t*(A t+B t)) t)
    (ha : ∀ t, HasDerivAt a (ad t) t) (hb : ∀ t, HasDerivAt b (bd t) t)
    (hc : ∀ t, HasDerivAt c (cd t) t) (hd : ∀ t, HasDerivAt d (dd t) t)
    (had : ∀ t, ad t=κ t*b t) (hbd : ∀ t, bd t= -a t)
    (hcd : ∀ t, cd t=κ t*d t) (hdd : ∀ t, dd t= -c t) :
    ∀ t, a t*c t*M t+b t*c t*A t+a t*d t*B t+b t*d t*C t=
      a 0*c 0*M 0+b 0*c 0*A 0+a 0*d 0*B 0+b 0*d 0*C 0 := by
  let U := fun t => a t*c t*M t+b t*c t*A t+a t*d t*B t+b t*d t*C t
  have hU : ∀ t, HasDerivAt U 0 t := by
    intro t
    have h1 := ((ha t).mul (hc t)).mul (hM t)
    have h2 := ((hb t).mul (hc t)).mul (hA t)
    have h3 := ((ha t).mul (hd t)).mul (hB t)
    have h4 := ((hb t).mul (hd t)).mul (hC t)
    have h := ((h1.add h2).add h3).add h4
    rw [had t,hbd t,hcd t,hdd t] at h
    convert h using 1; simp only [Pi.mul_apply]; ring
  intro t
  exact is_const_of_deriv_eq_zero (fun r => (hU r).differentiableAt)
    (fun r => (hU r).deriv) t 0

theorem scalarJacobiGlobalGramFormula (κ M A B C f fp g gp : ℝ → ℝ)
    (hM : ∀ t, HasDerivAt M (A t+B t) t)
    (hA : ∀ t, HasDerivAt A (C t-κ t*M t) t)
    (hB : ∀ t, HasDerivAt B (C t-κ t*M t) t)
    (hC : ∀ t, HasDerivAt C (-κ t*(A t+B t)) t)
    (hf0 : f 0=1) (hfp0 : fp 0=0) (hg0 : g 0=0) (hgp0 : gp 0=1)
    (hf : ∀ t, HasDerivAt f (fp t) t)
    (hfp : ∀ t, HasDerivAt fp (-κ t*f t) t)
    (hg : ∀ t, HasDerivAt g (gp t) t)
    (hgp : ∀ t, HasDerivAt gp (-κ t*g t) t)
    (hW : ∀ t, f t*gp t-fp t*g t=1) :
    ∀ t, M t=f t^2*M 0+f t*g t*(A 0+B 0)+g t^2*C 0 := by
  let a := gp
  let b := fun t => -g t
  let c := fun t => -fp t
  let d := f
  have ha : ∀ t, HasDerivAt a (κ t*b t) t := fun t => by simpa [a,b] using hgp t
  have hb : ∀ t, HasDerivAt b (-a t) t := fun t => (hg t).neg
  have hc : ∀ t, HasDerivAt c (κ t*d t) t := fun t => by simpa [c,d] using (hfp t).neg
  have hd : ∀ t, HasDerivAt d (-c t) t := fun t => by simpa [c,d] using hf t
  have h00 := jacobiPairInvariantCombination κ M A B C a (fun t => κ t*b t) b (fun t => -a t)
    a (fun t => κ t*b t) b (fun t => -a t) hM hA hB hC ha hb ha hb
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have h01 := jacobiPairInvariantCombination κ M A B C a (fun t => κ t*b t) b (fun t => -a t)
    c (fun t => κ t*d t) d (fun t => -c t) hM hA hB hC ha hb hc hd
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have h10 := jacobiPairInvariantCombination κ M A B C c (fun t => κ t*d t) d (fun t => -c t)
    a (fun t => κ t*b t) b (fun t => -a t) hM hA hB hC hc hd ha hb
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have h11 := jacobiPairInvariantCombination κ M A B C c (fun t => κ t*d t) d (fun t => -c t)
    c (fun t => κ t*d t) d (fun t => -c t) hM hA hB hC hc hd hc hd
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  intro t
  have h₀₀ := h00 t
  have h₀₁ := h01 t
  have h₁₀ := h10 t
  have h₁₁ := h11 t
  simp [a,b,c,d,hf0,hfp0,hg0,hgp0] at h₀₀ h₀₁ h₁₀ h₁₁
  have he : (f t*gp t-fp t*g t)^2*M t=
      f t^2*(gp t*gp t*M t+(-g t)*gp t*A t+gp t*(-g t)*B t+(-g t)*(-g t)*C t)+
      f t*g t*(gp t*(-fp t)*M t+(-g t)*(-fp t)*A t+gp t*f t*B t+(-g t)*f t*C t)+
      f t*g t*((-fp t)*gp t*M t+f t*gp t*A t+(-fp t)*(-g t)*B t+f t*(-g t)*C t)+
      g t^2*((-fp t)*(-fp t)*M t+f t*(-fp t)*A t+(-fp t)*f t*B t+f t*f t*C t) := by ring
  rw [hW t] at he
  linear_combination he + (f t)^2*h₀₀ + f t*g t*h₀₁ + f t*g t*h₁₀ + (g t)^2*h₁₁

theorem actualGlobalJacobiGramExpansion {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (γ J K : ℝ → Vec ι)
    (hγ : UnitGeodesic n F γ) (hJ : NormalJacobi n F γ J) (hK : NormalJacobi n F γ K)
    (hAtlas : HasAtlas (ι:=ι) n) (κ f fp g gp : ℝ → ℝ)
    (hκ : ∀ C : SphereChart ι n, ∀ t, γ t∈C.X '' C.U →
       let q := fun r => C.Y (γ r)
       let v := deriv q
       let L := chartEnergy F C
       ∀ u, bilinear (gMatrix L (q t) (v t)) (v t) u=0 →
       matrixAct (curvatureMatrix L (q t) (v t)) u=κ t • u)
    (hf0 : f 0=1) (hfp0 : fp 0=0) (hg0 : g 0=0) (hgp0 : gp 0=1)
    (hf : ∀ t, HasDerivAt f (fp t) t)
    (hfp : ∀ t, HasDerivAt fp (-κ t*f t) t)
    (hg : ∀ t, HasDerivAt g (gp t) t)
    (hgp : ∀ t, HasDerivAt gp (-κ t*g t) t)
    (hW : ∀ t, f t*gp t-fp t*g t=1) :
    let D := actualAmbientCovariant F γ J hγ hAtlas
    let E := actualAmbientCovariant F γ K hγ hAtlas
    ∀ t, actualJacobiMetricPair F γ J K t=
      f t^2*actualJacobiMetricPair F γ J K 0+
      f t*g t*(actualJacobiMetricPair F γ D K 0+actualJacobiMetricPair F γ J E 0)+
      g t^2*actualJacobiMetricPair F γ D E 0 := by
  have h := actualGlobalJacobiPairRates F γ J K hγ hJ hK hAtlas κ hκ
  exact scalarJacobiGlobalGramFormula κ _ _ _ _ f fp g gp
    (fun t => (h t).1) (fun t => (h t).2.1) (fun t => (h t).2.2.1)
    (fun t => (h t).2.2.2) hf0 hfp0 hg0 hgp0 hf hfp hg hgp hW

end
end HomogeneousRanders
