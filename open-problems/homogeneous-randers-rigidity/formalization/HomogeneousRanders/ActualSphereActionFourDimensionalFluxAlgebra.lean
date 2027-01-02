import HomogeneousRanders.ActualSphereActionTwoQuaternionTopology

/-! Exact four-dimensional determinant-flux algebra for the
continuous no-retraction theorem. The normalized-map flux has
divergence four times the Jacobian determinant; all second-order
terms cancel pairwise by symmetry of the genuine Hessian.
Tangency to a unit sphere forces that determinant to vanish.
No topological degree axiom is used in these identities. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

abbrev ActualV4:=Vec (Fin 4)

def actualDet3Rows (a0 a1 a2 b0 b1 b2 c0 c1 c2:ℝ):ℝ:=
  a0*(b1*c2-b2*c1)-a1*(b0*c2-b2*c0)+a2*(b0*c1-b1*c0)

def actualDet4 (a b c d:ActualV4):ℝ:=
  a 0*actualDet3Rows (b 1) (c 1) (d 1) (b 2) (c 2) (d 2) (b 3) (c 3) (d 3)-
  a 1*actualDet3Rows (b 0) (c 0) (d 0) (b 2) (c 2) (d 2) (b 3) (c 3) (d 3)+
  a 2*actualDet3Rows (b 0) (c 0) (d 0) (b 1) (c 1) (d 1) (b 3) (c 3) (d 3)-
  a 3*actualDet3Rows (b 0) (c 0) (d 0) (b 1) (c 1) (d 1) (b 2) (c 2) (d 2)

theorem actualDet4_tangent_identity (z a b c d:ActualV4):
    dot z z*actualDet4 a b c d=
      dot z a*actualDet4 z b c d+dot z b*actualDet4 a z c d+
      dot z c*actualDet4 a b z d+dot z d*actualDet4 a b c z:=by
  simp [actualDet4,actualDet3Rows,dot,Fin.sum_univ_succ]
  ring

theorem actualDet4_four_tangent_zero (z a b c d:ActualV4)
    (hz:dot z z=1) (ha:dot z a=0) (hb:dot z b=0) (hc:dot z c=0) (hd:dot z d=0):
    actualDet4 a b c d=0:=by
  have h:=actualDet4_tangent_identity z a b c d
  simpa [hz,ha,hb,hc,hd] using h

def actualFluxJacobianDiagonal (z:ActualV4) (D:Fin 4→ActualV4)
    (H:Fin 4→Fin 4→ActualV4):ℝ:=
  (actualDet4 (D 0) (D 1) (D 2) (D 3)+
    actualDet4 z (H 0 1) (D 2) (D 3)+actualDet4 z (D 1) (H 0 2) (D 3)+
    actualDet4 z (D 1) (D 2) (H 0 3))-
  (actualDet4 (D 1) (D 0) (D 2) (D 3)+
    actualDet4 z (H 1 0) (D 2) (D 3)+actualDet4 z (D 0) (H 1 2) (D 3)+
    actualDet4 z (D 0) (D 2) (H 1 3))+
  (actualDet4 (D 2) (D 0) (D 1) (D 3)+
    actualDet4 z (H 2 0) (D 1) (D 3)+actualDet4 z (D 0) (H 2 1) (D 3)+
    actualDet4 z (D 0) (D 1) (H 2 3))-
  (actualDet4 (D 3) (D 0) (D 1) (D 2)+
    actualDet4 z (H 3 0) (D 1) (D 2)+actualDet4 z (D 0) (H 3 1) (D 2)+
    actualDet4 z (D 0) (D 1) (H 3 2))

theorem actualFluxJacobianDiagonal_eq (z:ActualV4) (D:Fin 4→ActualV4)
    (H:Fin 4→Fin 4→ActualV4) (hSym:∀ i j,H i j=H j i):
    actualFluxJacobianDiagonal z D H=4*actualDet4 (D 0) (D 1) (D 2) (D 3):=by
  unfold actualFluxJacobianDiagonal
  rw [hSym 1 0,hSym 2 0,hSym 3 0,hSym 2 1,hSym 3 1,hSym 3 2]
  simp [actualDet4,actualDet3Rows]
  ring

theorem actualFluxJacobianDiagonal_zero (z:ActualV4) (D:Fin 4→ActualV4)
    (H:Fin 4→Fin 4→ActualV4) (hSym:∀ i j,H i j=H j i)
    (hz:dot z z=1) (hD:∀ i,dot z (D i)=0):
    actualFluxJacobianDiagonal z D H=0:=by
  rw [actualFluxJacobianDiagonal_eq z D H hSym,
    actualDet4_four_tangent_zero z (D 0) (D 1) (D 2) (D 3) hz (hD 0) (hD 1) (hD 2) (hD 3),mul_zero]

end
end HomogeneousRanders
