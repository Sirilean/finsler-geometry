import HomogeneousRanders.RestrictedDualInverseProof

/-!
# Actual support derivative along fixed-base tangent covectors

The actual H=R phi(V/R) identity holds for every nonzero tangent
covector, so the extension's derivative is the original support's
derivative along those tangent lines.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology

theorem normalizedMomentCoordinates {k : ℕ} (x p : Vec (QIndex k)) :
    (roundLength p)⁻¹ • momentCoordinates x p =
      imagCoordinates (Q4.scale (roundLength p)⁻¹ (qHerm (fromReal x) (fromReal p))) := by
  rw [momentCoordinatesScale]
  rfl

theorem momentDirectionalRateFixedBase {k : ℕ} (x p w : Vec (QIndex k)) :
    momentDirectionalRate x p 0 w=momentCoordinates x w := by
  funext i
  unfold momentDirectionalRate momentCoordinates
  rw [←qMomentPairingActual,scalarMomentCoordinate]
  have h0 : rightAct (0 : Vec (QIndex k)) (imag3 (localBasis i))=0 := by
    funext ij
    rcases ij with ⟨j,l⟩
    fin_cases l <;> simp [rightAct,toReal,fromReal,Q4.mul]
  rw [h0]
  simp [dot]

/-- The true first derivative at a mixed momentum direction, paired
with a fixed tangent variation. -/
theorem actualMixedSupportFirstDerivative {k : ℕ}
    (hk : 2≤k) (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (x p w : Vec (QIndex k)) (hx : OnSphere x) (hp : Tangent x p)
    (hw : Tangent x w) (hpn : p≠0)
    (hinside : dot ((roundLength p)⁻¹ • momentCoordinates x p)
      ((roundLength p)⁻¹ • momentCoordinates x p)<1) :
    let v := (roundLength p)⁻¹ • momentCoordinates x p
    fderiv ℝ (support F.F x) p w =
      phiC hk F v*((roundLength p)⁻¹*dot p w)+
      fderiv ℝ (phiFromSupport hk F) v (momentCoordinates x w) := by
  let v := (roundLength p)⁻¹ • momentCoordinates x p
  have hφ := mixedProfileDifferentiableAt hk F v hinside
  have hd := mixedHamiltonianDirectionalDerivative hk F x p 0 w hpn hφ
  simp only [smul_zero,add_zero,momentDirectionalRateFixedBase] at hd
  have hds := (actualAmbientSupportSmooth F x p hx hp hpn).differentiableAt (by simp)
  have hline := affineHasDerivAt p w 0
  have h1 : HasDerivAt (fun t : ℝ => support F.F x (p+t • w))
      (fderiv ℝ (support F.F x) p w) 0 := by
    simpa using (show HasFDerivAt (support F.F x) (fderiv ℝ (support F.F x) p) (p+(0:ℝ) • w) by simpa using hds.hasFDerivAt).comp_hasDerivAt (0:ℝ) hline
  have hnear : ∀ᶠ t : ℝ in nhds 0, p+t • w≠0 := by
    have hc : Continuous (fun t : ℝ => p+t • w) := by fun_prop
    exact hc.continuousAt.eventually (isOpen_compl_singleton.mem_nhds (by simpa using hpn))
  have he : (fun t : ℝ => mixedHamiltonianExtension hk F x (p+t • w)) =ᶠ[nhds 0]
      (fun t => support F.F x (p+t • w)) := by
    filter_upwards [hnear] with t ht
    exact mixedHamiltonianExtensionActual hk F hF x (p+t • w) hx
      (tangentAffine x p w hp hw t) ht
  have hu := h1.unique (hd.congr_of_eventuallyEq he.symm)
  rw [←phiCActualDerivative] at hu
  exact hu

/-- At the unit covector and any normal direction, the first
derivative of the normalized moment is simply LZ. -/
theorem normalMomentDerivative {k : ℕ}
    (x p Z : Vec (QIndex k)) (hpp : dot p p=1) (hZ : dot p Z=0) :
    HasDerivAt (fun t : ℝ => (roundLength (p+t • Z))⁻¹ •
      momentCoordinates x (p+t • Z)) (momentCoordinates x Z) 0 := by
  have hpn : p≠0 := by intro h; rw [h] at hpp; simp [dot] at hpp
  have hR : roundLength p=1 := by rw [roundLength,hpp,Real.sqrt_one]
  have hd := normalizedMomentDirectionalDerivative x p 0 Z hpn
  simpa [hR,hZ,momentDirectionalRateFixedBase] using hd

end
end HomogeneousRanders
