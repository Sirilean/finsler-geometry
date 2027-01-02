import HomogeneousRanders.ActualSphereActionOctonionTransitive

/-! The standard G2 action is the genuine action of orthogonal
octonion automorphisms on the imaginary seven-space. Both sphere
and stabilizer transitivity follow from the explicit elimination
sequences, not from an external homogeneous-space classification. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped Matrix BigOperators

theorem octPairing_leftInverse {A:Matrix OIndex OIndex ℝ} (hA:RealPairingMatrix A) (x:Vec OIndex):
    A.transpose.mulVec (A.mulVec x)=x:=by
  let w:=A.transpose.mulVec (A.mulVec x)-x
  have hPair:∀ y:Vec OIndex,dot (A.transpose.mulVec (A.mulVec x)) y=dot x y:=by
    intro y
    rw [sphereMatrix_dot_transpose,Matrix.transpose_transpose,hA.2]
  have hW:dot w w=0:=by
    unfold w at ⊢
    rw [dotSubLeft,hPair,sub_self]
  by_contra h
  exact (roundDotSelfPositive w (sub_ne_zero.mpr h)).ne' hW

theorem octPairing_rightInverse {A:Matrix OIndex OIndex ℝ} (hA:RealPairingMatrix A) (x:Vec OIndex):
    A.mulVec (A.transpose.mulVec x)=x:=by
  obtain ⟨y,rfl⟩:=hA.1 x
  rw [octPairing_leftInverse hA]

theorem oct_G2_transpose {A:Matrix OIndex OIndex ℝ} (hA:OctAutomorphism A):OctAutomorphism A.transpose:=by
  refine ⟨⟨fun x=>⟨A.mulVec x,octPairing_leftInverse hA.1 x⟩,?_⟩,?_,?_⟩
  · intro x y
    rw [←hA.1.2,octPairing_rightInverse hA.1,octPairing_rightInverse hA.1]
  · rw [←hA.2.1,octPairing_leftInverse hA.1,hA.2.1]
  · intro x y
    obtain ⟨a,rfl⟩:=hA.1.1 x
    obtain ⟨b,rfl⟩:=hA.1.1 y
    rw [←hA.2.2,octPairing_leftInverse hA.1,octPairing_leftInverse hA.1,octPairing_leftInverse hA.1]

theorem oct_imaginary_preserved {A:Matrix OIndex OIndex ℝ} (hA:OctAutomorphism A)
    (x:Vec OIndex) (hx:x 0=0):(A.mulVec x) 0=0:=by
  have h:=hA.1.2 (octAxis 0) x
  rw [hA.2.1] at h
  have he:∀ z:Vec OIndex,dot (octAxis 0) z=z 0:=by intro z;simp [dot,octAxis]
  rwa [he,he,hx] at h

def octImagEmbed (x:Vec (Fin 7)):Vec OIndex:=fun i=>if h:i=0 then 0 else x ⟨i.val-1,by omega⟩

def octImagRestrict (x:Vec OIndex):Vec (Fin 7):=fun i=>x i.succ

theorem octImag_embed_restrict (x:Vec OIndex) (hx:x 0=0):octImagEmbed (octImagRestrict x)=x:=by
  funext k;fin_cases k <;> simp [octImagEmbed,octImagRestrict,hx]

theorem octImag_restrict_embed (x:Vec (Fin 7)):octImagRestrict (octImagEmbed x)=x:=by
  funext k;fin_cases k <;> simp [octImagEmbed,octImagRestrict]

theorem octImag_embed_dot (x y:Vec (Fin 7)):dot (octImagEmbed x) (octImagEmbed y)=dot x y:=by
  unfold dot;rw [Fin.sum_univ_succ];simp [octImagEmbed]

def octImagMatrix (A:Matrix OIndex OIndex ℝ):Matrix (Fin 7) (Fin 7) ℝ:=fun i j=>A i.succ j.succ

theorem octImagMatrix_action (A:Matrix OIndex OIndex ℝ) (x:Vec (Fin 7)):
    (octImagMatrix A).mulVec x=octImagRestrict (A.mulVec (octImagEmbed x)):=by
  funext i
  unfold octImagMatrix octImagRestrict Matrix.mulVec dotProduct
  rw [Fin.sum_univ_succ (n:=7)]
  simp [octImagEmbed]

theorem octImagMatrix_embed_action {A:Matrix OIndex OIndex ℝ} (hA:OctAutomorphism A) (x:Vec (Fin 7)):
    octImagEmbed ((octImagMatrix A).mulVec x)=A.mulVec (octImagEmbed x):=by
  rw [octImagMatrix_action,octImag_embed_restrict _ (oct_imaginary_preserved hA _ (by simp [octImagEmbed]))]

def actualG2Group (B:Matrix (Fin 7) (Fin 7) ℝ):Prop:=∃ A:Matrix OIndex OIndex ℝ,OctAutomorphism A ∧ B=octImagMatrix A

theorem actualG2_pairing {B:Matrix (Fin 7) (Fin 7) ℝ} (hB:actualG2Group B):RealPairingMatrix B:=by
  obtain ⟨A,hA,rfl⟩:=hB
  constructor
  · intro y
    let x:=octImagRestrict (A.transpose.mulVec (octImagEmbed y))
    have hx:octImagEmbed x=A.transpose.mulVec (octImagEmbed y):=
      octImag_embed_restrict _ (oct_imaginary_preserved (oct_G2_transpose hA) _ (by simp [octImagEmbed]))
    refine ⟨x,?_⟩
    rw [octImagMatrix_action,hx,octPairing_rightInverse hA.1,octImag_restrict_embed]
  · intro x y
    rw [←octImag_embed_dot,octImagMatrix_embed_action hA,octImagMatrix_embed_action hA,hA.1.2,octImag_embed_dot]

theorem oct_G2_imaginary_transitive (x z:Vec OIndex) (hx:OnSphere x) (hz:OnSphere z) (hx0:x 0=0) (hz0:z 0=0):
    ∃ A:Matrix OIndex OIndex ℝ,OctAutomorphism A ∧ OctCompGenerated A ∧ A.mulVec x=z:=by
  obtain ⟨B,hB,hBG,hBx⟩:=oct_G2_to_first_axis x hx hx0
  obtain ⟨C,hC,hCG,hCz⟩:=oct_G2_to_first_axis z hz hz0
  exact ⟨C.transpose*B,oct_G2_mul (oct_G2_transpose hC) hB,OctCompGenerated.mul (OctCompGenerated.inverse hCG) hBG,
    by rw [←Matrix.mulVec_mulVec,hBx,←hCz,octPairing_leftInverse hC.1]⟩

theorem oct_G2_imaginary_stabilizer_transitive (x y z:Vec OIndex)
    (hx:OnSphere x) (hy:OnSphere y) (hz:OnSphere z) (hx0:x 0=0) (hy0:y 0=0) (hz0:z 0=0)
    (hxy:Tangent x y) (hxz:Tangent x z):
    ∃ A:Matrix OIndex OIndex ℝ,OctAutomorphism A ∧ OctCompGenerated A ∧ A.mulVec x=x ∧ A.mulVec y=z:=by
  obtain ⟨B,hB,hBG,hBx⟩:=oct_G2_to_first_axis x hx hx0
  let u:=B.mulVec y
  let v:=B.mulVec z
  have hu:OnSphere u:=by unfold OnSphere u;rw [hB.1.2];exact hy
  have hv:OnSphere v:=by unfold OnSphere v;rw [hB.1.2];exact hz
  have hu0:=oct_imaginary_preserved hB y hy0
  have hv0:=oct_imaginary_preserved hB z hz0
  have hu1:u 1=0:=by
    have h:=hB.1.2 x y;rw [hBx] at h
    change dot (octAxis 1) u=dot x y at h
    rw [show dot x y=0 from hxy] at h;simpa [dot,octAxis] using h
  have hv1:v 1=0:=by
    have h:=hB.1.2 x z;rw [hBx] at h
    change dot (octAxis 1) v=dot x z at h
    rw [show dot x z=0 from hxz] at h;simpa [dot,octAxis] using h
  obtain ⟨C,hC,hCG,hCu,hC1⟩:=oct_G2_stabilizer_to_second_axis u hu hu0 hu1
  obtain ⟨D,hD,hDG,hDv,hD1⟩:=oct_G2_stabilizer_to_second_axis v hv hv0 hv1
  let A:=B.transpose*D.transpose*C*B
  refine ⟨A,oct_G2_mul (oct_G2_mul (oct_G2_mul (oct_G2_transpose hB) (oct_G2_transpose hD)) hC) hB,OctCompGenerated.mul (OctCompGenerated.mul (OctCompGenerated.mul (OctCompGenerated.inverse hBG) (OctCompGenerated.inverse hDG)) hCG) hBG,?_,?_⟩
  · unfold A
    rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,hBx,hC1,←hD1,octPairing_leftInverse hD.1,←hBx,octPairing_leftInverse hB.1]
  · unfold A
    rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,show B.mulVec y=u from rfl,hCu,←hDv,octPairing_leftInverse hD.1]
    unfold v;rw [octPairing_leftInverse hB.1]

theorem actualG2_round_isotropy:ActualRoundIsotropyAction actualG2Group:=by
  refine ⟨fun B hB=>actualG2_pairing hB,?_,?_⟩
  · intro x z hx hz
    have hX:OnSphere (octImagEmbed x):=by unfold OnSphere;rw [octImag_embed_dot];exact hx
    have hZ:OnSphere (octImagEmbed z):=by unfold OnSphere;rw [octImag_embed_dot];exact hz
    obtain ⟨A,hA,hAG,hAz⟩:=oct_G2_imaginary_transitive _ _ hX hZ (by simp [octImagEmbed]) (by simp [octImagEmbed])
    refine ⟨octImagMatrix A,⟨A,hA,rfl⟩,?_⟩
    rw [octImagMatrix_action,hAz,octImag_restrict_embed]
  · intro x y z hx hy hz hxy hxz
    have hX:OnSphere (octImagEmbed x):=by unfold OnSphere;rw [octImag_embed_dot];exact hx
    have hY:OnSphere (octImagEmbed y):=by unfold OnSphere;rw [octImag_embed_dot];exact hy
    have hZ:OnSphere (octImagEmbed z):=by unfold OnSphere;rw [octImag_embed_dot];exact hz
    have hXY:Tangent (octImagEmbed x) (octImagEmbed y):=by unfold Tangent;rw [octImag_embed_dot];exact hxy
    have hXZ:Tangent (octImagEmbed x) (octImagEmbed z):=by unfold Tangent;rw [octImag_embed_dot];exact hxz
    obtain ⟨A,hA,hAG,hAx,hAy⟩:=oct_G2_imaginary_stabilizer_transitive _ _ _ hX hY hZ
      (by simp [octImagEmbed]) (by simp [octImagEmbed]) (by simp [octImagEmbed]) hXY hXZ
    exact ⟨octImagMatrix A,⟨A,hA,rfl⟩,by rw [octImagMatrix_action,hAx,octImag_restrict_embed],by rw [octImagMatrix_action,hAy,octImag_restrict_embed]⟩

end
end HomogeneousRanders
