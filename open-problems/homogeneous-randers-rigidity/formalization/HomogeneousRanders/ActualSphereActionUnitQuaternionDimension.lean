import HomogeneousRanders.ActualSphereActionSphereNoRetraction

/-! The full unit quaternion group's actual real-matrix Lie
direction dimension is exactly three. Every imaginary
quaternion supplies a genuine direction by its explicit
matrix exponential, and the previously proved direction
projection is injective. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology

instance actualUnitQuaternionTopCompact:CompactSpace (⊤:Subgroup ActualUnitQuaternion):=
  isCompact_iff_compactSpace.mp (by
    change IsCompact (univ:Set ActualUnitQuaternion)
    exact isCompact_univ)

theorem actualUnitQuaternionTopDirection_surjective:
    Function.Surjective (actualUnitQuaternionDirectionIm (⊤:Subgroup ActualUnitQuaternion)):=by
  intro u
  let S:Subgroup ActualUnitQuaternion:=⊤
  let D:=actualUnitQuaternionRestrictedEmbedding S
  let ξ:=imag3 u
  have hi:Q4.Imaginary ξ:=rfl
  let A:=actualQuaternionLeft (actualQuaternionVec ξ)
  have hA:A∈actualMatrixGroupDirections D:=by
    intro t
    let q:ActualUnitQuaternion:=⟨qExpImaginary ξ t,qExpImaginaryNorm ξ hi t⟩
    let g:S:=⟨q,Subgroup.mem_top q⟩
    refine ⟨⟨D.φ g,⟨g,rfl⟩⟩,?_⟩
    exact (actualQuaternionLeft_exp ξ hi t).symm
  let v:actualMatrixGroupDirections D:=⟨A,hA⟩
  refine ⟨v,?_⟩
  change stereoTail (A actualQuaternionIdentityVec)=u
  rw [actualQuaternionLeft_eval_one]
  funext i
  fin_cases i <;> rfl

theorem actualUnitQuaternionTopDirection_finrank:
    Module.finrank ℝ (actualMatrixGroupDirections
      (actualUnitQuaternionRestrictedEmbedding (⊤:Subgroup ActualUnitQuaternion)))=3:=by
  let S:Subgroup ActualUnitQuaternion:=⊤
  let E:=LinearEquiv.ofBijective (actualUnitQuaternionDirectionIm S)
    ⟨actualUnitQuaternionDirectionIm_injective S,actualUnitQuaternionTopDirection_surjective⟩
  simpa [Vec,Module.finrank_fintype_fun_eq_card] using E.finrank_eq

theorem actualUnitQuaternionDirection_finrank:
    Module.finrank ℝ (actualMatrixGroupDirections actualUnitQuaternionEmbedding)=3:=by
  let D:=actualUnitQuaternionEmbedding
  let S:Subgroup ActualUnitQuaternion:=⊤
  have he:actualMatrixRestrictedDirections D S=⊤:=by
    apply top_unique
    intro v hv
    exact actualMatrixRestrictedDirections_of_allExp D S v (fun t=>Subgroup.mem_top _)
  have h:Module.finrank ℝ (actualMatrixRestrictedDirections D S)=
      Module.finrank ℝ (actualMatrixGroupDirections (actualUnitQuaternionRestrictedEmbedding S)):=
    (actualRestrictedDirections_equiv D S).finrank_eq
  rw [he,finrank_top] at h
  exact h.trans actualUnitQuaternionTopDirection_finrank

theorem actualTwoQuatDirection_finrank:
    Module.finrank ℝ (actualMatrixGroupDirections
      (actualMatrixEmbedding_product actualUnitQuaternionEmbedding actualUnitQuaternionEmbedding))=6:=by
  rw [actualProductDirection_finrank,actualUnitQuaternionDirection_finrank]

end
end HomogeneousRanders
