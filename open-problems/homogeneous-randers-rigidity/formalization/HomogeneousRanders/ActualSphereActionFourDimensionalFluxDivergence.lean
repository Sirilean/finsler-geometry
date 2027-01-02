import HomogeneousRanders.ActualSphereActionFourDimensionalFluxDerivative

/-! The divergence of the genuine smooth four-dimensional flux
field vanishes for every map into the sphere. Each directional
derivative is obtained by the ordinary chain and determinant
product rules; the exact polynomial cancellation then applies. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff

def actualSphereFluxPartial (F:ActualV4→ActualV4) (x:ActualV4) (i:Fin 4):ℝ:=
  deriv (fun t:ℝ=>actualSphereFluxField F (x+t • localBasis i) i) 0

def actualSphereFluxDivergence (F:ActualV4→ActualV4) (x:ActualV4):ℝ:=
  ∑ i:Fin 4,actualSphereFluxPartial F x i

def actualSphereFluxDiagonalEntries (z:ActualV4) (D:Fin 4→ActualV4)
    (H:Fin 4→Fin 4→ActualV4):Vec (Fin 4):=
  ![actualDet4 (D 0) (D 1) (D 2) (D 3)+
    actualDet4 z (H 0 1) (D 2) (D 3)+actualDet4 z (D 1) (H 0 2) (D 3)+
    actualDet4 z (D 1) (D 2) (H 0 3),
  -(actualDet4 (D 1) (D 0) (D 2) (D 3)+
    actualDet4 z (H 1 0) (D 2) (D 3)+actualDet4 z (D 0) (H 1 2) (D 3)+
    actualDet4 z (D 0) (D 2) (H 1 3)),
  actualDet4 (D 2) (D 0) (D 1) (D 3)+
    actualDet4 z (H 2 0) (D 1) (D 3)+actualDet4 z (D 0) (H 2 1) (D 3)+
    actualDet4 z (D 0) (D 1) (H 2 3),
  -(actualDet4 (D 3) (D 0) (D 1) (D 2)+
    actualDet4 z (H 3 0) (D 1) (D 2)+actualDet4 z (D 0) (H 3 1) (D 2)+
    actualDet4 z (D 0) (D 1) (H 3 2))]

theorem actualSphereFluxPartial_eq (F:ActualV4→ActualV4) (hF:ContDiff ℝ 2 F)
    (x:ActualV4) (i:Fin 4):
    actualSphereFluxPartial F x i=actualSphereFluxDiagonalEntries (F x)
      (actualFluxD F x) (actualFluxDD F x) i:=by
  have hD:=actualSphereFlux_DLine F hF x i
  have hH:=actualSphereFlux_DDLine F hF x i
  fin_cases i
  · have h:=actualDet4_hasDerivAt _ _ _ _ _ _ _ _ 0 hD (hH 1) (hH 2) (hH 3)
    simpa [actualSphereFluxPartial,actualSphereFluxField,actualSphereFluxDiagonalEntries] using h.deriv
  · have h:=(actualDet4_hasDerivAt _ _ _ _ _ _ _ _ 0 hD (hH 0) (hH 2) (hH 3)).neg
    simpa [actualSphereFluxPartial,actualSphereFluxField,actualSphereFluxDiagonalEntries] using h.deriv
  · have h:=actualDet4_hasDerivAt _ _ _ _ _ _ _ _ 0 hD (hH 0) (hH 1) (hH 3)
    simpa [actualSphereFluxPartial,actualSphereFluxField,actualSphereFluxDiagonalEntries] using h.deriv
  · have h:=(actualDet4_hasDerivAt _ _ _ _ _ _ _ _ 0 hD (hH 0) (hH 1) (hH 2)).neg
    simpa [actualSphereFluxPartial,actualSphereFluxField,actualSphereFluxDiagonalEntries] using h.deriv

theorem actualSphereFluxDivergence_zero (F:ActualV4→ActualV4)
    (hF:ContDiff ℝ 2 F) (hU:∀ x,dot (F x) (F x)=1) (x:ActualV4):
    actualSphereFluxDivergence F x=0:=by
  have he:actualSphereFluxDivergence F x=actualFluxJacobianDiagonal (F x)
      (actualFluxD F x) (actualFluxDD F x):=by
    unfold actualSphereFluxDivergence
    simp only [actualSphereFluxPartial_eq F hF,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    simp [actualSphereFluxDiagonalEntries,actualFluxJacobianDiagonal]
    ring
  rw [he]
  exact actualFluxJacobianDiagonal_zero (F x) (actualFluxD F x) (actualFluxDD F x)
    (actualSphereFlux_DDsymm F hF x) (hU x) (actualSphereFlux_tangent F hF hU x)

end
end HomogeneousRanders
