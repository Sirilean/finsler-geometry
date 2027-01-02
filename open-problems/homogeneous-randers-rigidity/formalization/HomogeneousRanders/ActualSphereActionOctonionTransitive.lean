import HomogeneousRanders.ActualSphereActionOctonionElimination

/-! Two explicit elimination sequences prove transitivity of the
actual G2 octonion automorphisms, including the stabilizer of the
first imaginary basis vector. Inverses and products remain real
orthogonal octonion automorphisms. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix

theorem oct_G2_to_first_axis (x:Vec OIndex) (hx:OnSphere x) (h0:x 0=0):
    ∃ A:Matrix OIndex OIndex ℝ,OctAutomorphism A ∧ OctCompGenerated A ∧ A.mulVec x=octAxis 1:=by
  obtain ⟨c1,s1,hcirc1,hp1,hz1⟩:=oct_choose_rotation (x 1) (x 2)
  let R1:=octRotation 0 c1 s1
  have hR1:OctAutomorphism R1:=octRotation_G2 0 c1 s1 hcirc1
  let x1:=R1.mulVec x
  have hx1:OnSphere x1:=by unfold OnSphere x1;rw [hR1.1.2];exact hx
  have hx1_0:x1 0=0:=by
    unfold x1 R1;rw [octRotation_apply]
    exact h0
  have hx1_2:x1 2=0:=by
    unfold x1 R1;rw [octRotation_apply]
    exact hz1
  obtain ⟨c2,s2,hcirc2,hp2,hz2⟩:=oct_choose_rotation (x1 1) (x1 4)
  let R2:=octRotation 1 c2 s2
  have hR2:OctAutomorphism R2:=octRotation_G2 1 c2 s2 hcirc2
  let x2:=R2.mulVec x1
  have hx2:OnSphere x2:=by unfold OnSphere x2;rw [hR2.1.2];exact hx1
  have hx2_0:x2 0=0:=by
    unfold x2 R2;rw [octRotation_apply]
    exact hx1_0
  have hx2_2:x2 2=0:=by
    unfold x2 R2;rw [octRotation_apply]
    exact hx1_2
  have hx2_4:x2 4=0:=by
    unfold x2 R2;rw [octRotation_apply]
    exact hz2
  obtain ⟨c3,s3,hcirc3,hp3,hz3⟩:=oct_choose_rotation (x2 1) (x2 3)
  let R3:=octRotation 2 c3 s3
  have hR3:OctAutomorphism R3:=octRotation_G2 2 c3 s3 hcirc3
  let x3:=R3.mulVec x2
  have hx3:OnSphere x3:=by unfold OnSphere x3;rw [hR3.1.2];exact hx2
  have hx3_0:x3 0=0:=by
    unfold x3 R3;rw [octRotation_apply]
    exact hx2_0
  have hx3_2:x3 2=0:=by
    unfold x3 R3;rw [octRotation_apply]
    exact hx2_2
  have hx3_4:x3 4=0:=by
    unfold x3 R3;rw [octRotation_apply]
    exact hx2_4
  have hx3_3:x3 3=0:=by
    unfold x3 R3;rw [octRotation_apply]
    exact hz3
  obtain ⟨c4,s4,hcirc4,hp4,hz4⟩:=oct_choose_rotation (x3 1) (x3 6)
  let R4:=octRotation 3 c4 s4
  have hR4:OctAutomorphism R4:=octRotation_G2 3 c4 s4 hcirc4
  let x4:=R4.mulVec x3
  have hx4:OnSphere x4:=by unfold OnSphere x4;rw [hR4.1.2];exact hx3
  have hx4_0:x4 0=0:=by
    unfold x4 R4;rw [octRotation_apply]
    exact hx3_0
  have hx4_2:x4 2=0:=by
    unfold x4 R4;rw [octRotation_apply]
    exact hx3_2
  have hx4_4:x4 4=0:=by
    unfold x4 R4;rw [octRotation_apply]
    simp [octRotApply,octPlaneTable,hx3_4,hx3_3]
  have hx4_3:x4 3=0:=by
    unfold x4 R4;rw [octRotation_apply]
    simp [octRotApply,octPlaneTable,hx3_3,hx3_4]
  have hx4_6:x4 6=0:=by
    unfold x4 R4;rw [octRotation_apply]
    exact hz4
  obtain ⟨c5,s5,hcirc5,hp5,hz5⟩:=oct_choose_rotation (x4 1) (x4 5)
  let R5:=octRotation 4 c5 s5
  have hR5:OctAutomorphism R5:=octRotation_G2 4 c5 s5 hcirc5
  let x5:=R5.mulVec x4
  have hx5:OnSphere x5:=by unfold OnSphere x5;rw [hR5.1.2];exact hx4
  have hx5_0:x5 0=0:=by
    unfold x5 R5;rw [octRotation_apply]
    exact hx4_0
  have hx5_2:x5 2=0:=by
    unfold x5 R5;rw [octRotation_apply]
    simp [octRotApply,octPlaneTable,hx4_2,hx4_6]
  have hx5_4:x5 4=0:=by
    unfold x5 R5;rw [octRotation_apply]
    exact hx4_4
  have hx5_3:x5 3=0:=by
    unfold x5 R5;rw [octRotation_apply]
    exact hx4_3
  have hx5_6:x5 6=0:=by
    unfold x5 R5;rw [octRotation_apply]
    simp [octRotApply,octPlaneTable,hx4_6,hx4_2]
  have hx5_5:x5 5=0:=by
    unfold x5 R5;rw [octRotation_apply]
    exact hz5
  obtain ⟨c6,s6,hcirc6,hp6,hz6⟩:=oct_choose_rotation (x5 1) (x5 7)
  let R6:=octRotation 5 c6 s6
  have hR6:OctAutomorphism R6:=octRotation_G2 5 c6 s6 hcirc6
  let x6:=R6.mulVec x5
  have hx6:OnSphere x6:=by unfold OnSphere x6;rw [hR6.1.2];exact hx5
  have hx6_0:x6 0=0:=by
    unfold x6 R6;rw [octRotation_apply]
    exact hx5_0
  have hx6_2:x6 2=0:=by
    unfold x6 R6;rw [octRotation_apply]
    simp [octRotApply,octPlaneTable,hx5_2,hx5_4]
  have hx6_4:x6 4=0:=by
    unfold x6 R6;rw [octRotation_apply]
    simp [octRotApply,octPlaneTable,hx5_4,hx5_2]
  have hx6_3:x6 3=0:=by
    unfold x6 R6;rw [octRotation_apply]
    exact hx5_3
  have hx6_6:x6 6=0:=by
    unfold x6 R6;rw [octRotation_apply]
    exact hx5_6
  have hx6_5:x6 5=0:=by
    unfold x6 R6;rw [octRotation_apply]
    exact hx5_5
  have hx6_7:x6 7=0:=by
    unfold x6 R6;rw [octRotation_apply]
    exact hz6
  have hpos:0≤x6 1:=by
    unfold x6 R6;rw [octRotation_apply]
    exact (Real.sqrt_nonneg _).trans_eq hp6.symm
  let A:=R6*R5*R4*R3*R2*R1
  have hA:OctAutomorphism A:=(oct_G2_mul (oct_G2_mul (oct_G2_mul (oct_G2_mul (oct_G2_mul hR6 hR5) hR4) hR3) hR2) hR1)
  have hGen:OctCompGenerated A:=(OctCompGenerated.mul (OctCompGenerated.mul (OctCompGenerated.mul (OctCompGenerated.mul (OctCompGenerated.mul (OctCompGenerated.rotation 5 c6 s6 hcirc6) (OctCompGenerated.rotation 4 c5 s5 hcirc5)) (OctCompGenerated.rotation 3 c4 s4 hcirc4)) (OctCompGenerated.rotation 2 c3 s3 hcirc3)) (OctCompGenerated.rotation 1 c2 s2 hcirc2)) (OctCompGenerated.rotation 0 c1 s1 hcirc1))
  have hAx:A.mulVec x=x6:=by unfold A x6 x5 x4 x3 x2 x1;repeat' rw [←Matrix.mulVec_mulVec]
  have hzero : ∀ k : OIndex,k ≠ 1 → x6 k = 0 := by
    intro k hk
    fin_cases k
    · exact hx6_0
    · exact (hk rfl).elim
    · exact hx6_2
    · exact hx6_3
    · exact hx6_4
    · exact hx6_5
    · exact hx6_6
    · exact hx6_7
  have hsum := hx6
  change (∑ k,x6 k*x6 k)=1 at hsum
  rw [Finset.sum_eq_single 1] at hsum
  · have hval:x6 1=1:=by nlinarith only [hsum,hpos]
    have he:x6=octAxis 1:=by
      funext i
      by_cases hi : i=1
      · subst i;simp [octAxis,hval]
      · simp [octAxis,hi,hzero i hi]
    refine ⟨A,hA,hGen,hAx.trans he⟩
  · intro k _ hk;rw [hzero k hk,mul_zero]
  · simp

theorem oct_G2_stabilizer_to_second_axis (x:Vec OIndex) (hx:OnSphere x) (h0:x 0=0) (h1:x 1=0):
    ∃ A:Matrix OIndex OIndex ℝ,OctAutomorphism A ∧ OctCompGenerated A ∧ A.mulVec x=octAxis 2 ∧ A.mulVec (octAxis 1)=octAxis 1:=by
  obtain ⟨c1,s1,hcirc1,hp1,hz1⟩:=oct_choose_rotation (x 2) (x 3)
  let R1:=octRotation 6 c1 s1
  have hR1:OctAutomorphism R1:=octRotation_G2 6 c1 s1 hcirc1
  let x1:=R1.mulVec x
  have hx1:OnSphere x1:=by unfold OnSphere x1;rw [hR1.1.2];exact hx
  have hx1_0:x1 0=0:=by
    unfold x1 R1;rw [octRotation_apply]
    exact h0
  have hx1_1:x1 1=0:=by
    unfold x1 R1;rw [octRotation_apply]
    exact h1
  have hx1_3:x1 3=0:=by
    unfold x1 R1;rw [octRotation_apply]
    exact hz1
  obtain ⟨c2,s2,hcirc2,hp2,hz2⟩:=oct_choose_rotation (x1 5) (x1 4)
  let R2:=octRotation 7 c2 (-s2)
  have hR2:OctAutomorphism R2:=octRotation_G2 7 c2 (-s2) (by rw [neg_sq]; exact hcirc2)
  let x2:=R2.mulVec x1
  have hx2:OnSphere x2:=by unfold OnSphere x2;rw [hR2.1.2];exact hx1
  have hx2_0:x2 0=0:=by
    unfold x2 R2;rw [octRotation_apply]
    exact hx1_0
  have hx2_1:x2 1=0:=by
    unfold x2 R2;rw [octRotation_apply]
    exact hx1_1
  have hx2_3:x2 3=0:=by
    unfold x2 R2;rw [octRotation_apply]
    exact hx1_3
  have hx2_4:x2 4=0:=by
    unfold x2 R2;rw [octRotation_apply]
    change c2*x1 4-(-s2)*x1 5=0
    linarith only [hz2]
  obtain ⟨c3,s3,hcirc3,hp3,hz3⟩:=oct_choose_rotation (x2 2) (x2 5)
  let R3:=octRotation 8 c3 s3
  have hR3:OctAutomorphism R3:=octRotation_G2 8 c3 s3 hcirc3
  let x3:=R3.mulVec x2
  have hx3:OnSphere x3:=by unfold OnSphere x3;rw [hR3.1.2];exact hx2
  have hx3_0:x3 0=0:=by
    unfold x3 R3;rw [octRotation_apply]
    exact hx2_0
  have hx3_1:x3 1=0:=by
    unfold x3 R3;rw [octRotation_apply]
    exact hx2_1
  have hx3_3:x3 3=0:=by
    unfold x3 R3;rw [octRotation_apply]
    simp [octRotApply,octPlaneTable,hx2_3,hx2_4]
  have hx3_4:x3 4=0:=by
    unfold x3 R3;rw [octRotation_apply]
    simp [octRotApply,octPlaneTable,hx2_4,hx2_3]
  have hx3_5:x3 5=0:=by
    unfold x3 R3;rw [octRotation_apply]
    exact hz3
  obtain ⟨c4,s4,hcirc4,hp4,hz4⟩:=oct_choose_rotation (x3 7) (x3 6)
  let R4:=octRotation 7 c4 (-s4)
  have hR4:OctAutomorphism R4:=octRotation_G2 7 c4 (-s4) (by rw [neg_sq]; exact hcirc4)
  let x4:=R4.mulVec x3
  have hx4:OnSphere x4:=by unfold OnSphere x4;rw [hR4.1.2];exact hx3
  have hx4_0:x4 0=0:=by
    unfold x4 R4;rw [octRotation_apply]
    exact hx3_0
  have hx4_1:x4 1=0:=by
    unfold x4 R4;rw [octRotation_apply]
    exact hx3_1
  have hx4_3:x4 3=0:=by
    unfold x4 R4;rw [octRotation_apply]
    exact hx3_3
  have hx4_4:x4 4=0:=by
    unfold x4 R4;rw [octRotation_apply]
    simp [octRotApply,octPlaneTable,hx3_4,hx3_5]
  have hx4_5:x4 5=0:=by
    unfold x4 R4;rw [octRotation_apply]
    simp [octRotApply,octPlaneTable,hx3_5,hx3_4]
  have hx4_6:x4 6=0:=by
    unfold x4 R4;rw [octRotation_apply]
    change c4*x3 6-(octPlaneSign 7:ℝ)*(-s4)*x3 7=0
    rw [show octPlaneSign 7=(1:ℤ) from rfl,Int.cast_one]
    linarith only [hz4]
  obtain ⟨c5,s5,hcirc5,hp5,hz5⟩:=oct_choose_rotation (x4 2) (x4 7)
  let R5:=octRotation 9 c5 s5
  have hR5:OctAutomorphism R5:=octRotation_G2 9 c5 s5 hcirc5
  let x5:=R5.mulVec x4
  have hx5:OnSphere x5:=by unfold OnSphere x5;rw [hR5.1.2];exact hx4
  have hx5_0:x5 0=0:=by
    unfold x5 R5;rw [octRotation_apply]
    exact hx4_0
  have hx5_1:x5 1=0:=by
    unfold x5 R5;rw [octRotation_apply]
    exact hx4_1
  have hx5_3:x5 3=0:=by
    unfold x5 R5;rw [octRotation_apply]
    simp [octRotApply,octPlaneTable,hx4_3,hx4_6]
  have hx5_4:x5 4=0:=by
    unfold x5 R5;rw [octRotation_apply]
    exact hx4_4
  have hx5_5:x5 5=0:=by
    unfold x5 R5;rw [octRotation_apply]
    exact hx4_5
  have hx5_6:x5 6=0:=by
    unfold x5 R5;rw [octRotation_apply]
    simp [octRotApply,octPlaneTable,hx4_6,hx4_3]
  have hx5_7:x5 7=0:=by
    unfold x5 R5;rw [octRotation_apply]
    exact hz5
  have hpos:0≤x5 2:=by
    unfold x5 R5;rw [octRotation_apply]
    exact (Real.sqrt_nonneg _).trans_eq hp5.symm
  let A:=R5*R4*R3*R2*R1
  have hA:OctAutomorphism A:=(oct_G2_mul (oct_G2_mul (oct_G2_mul (oct_G2_mul hR5 hR4) hR3) hR2) hR1)
  have hGen:OctCompGenerated A:=(OctCompGenerated.mul (OctCompGenerated.mul (OctCompGenerated.mul (OctCompGenerated.mul (OctCompGenerated.rotation 9 c5 s5 hcirc5) (OctCompGenerated.rotation 7 c4 (-s4) (by rw [neg_sq]; exact hcirc4))) (OctCompGenerated.rotation 8 c3 s3 hcirc3)) (OctCompGenerated.rotation 7 c2 (-s2) (by rw [neg_sq]; exact hcirc2))) (OctCompGenerated.rotation 6 c1 s1 hcirc1))
  have hAx:A.mulVec x=x5:=by unfold A x5 x4 x3 x2 x1;repeat' rw [←Matrix.mulVec_mulVec]
  have hzero : ∀ k : OIndex,k ≠ 2 → x5 k = 0 := by
    intro k hk
    fin_cases k
    · exact hx5_0
    · exact hx5_1
    · exact (hk rfl).elim
    · exact hx5_3
    · exact hx5_4
    · exact hx5_5
    · exact hx5_6
    · exact hx5_7
  have hsum := hx5
  change (∑ k,x5 k*x5 k)=1 at hsum
  rw [Finset.sum_eq_single 2] at hsum
  · have hval:x5 2=1:=by nlinarith only [hsum,hpos]
    have he:x5=octAxis 2:=by
      funext i
      by_cases hi : i=2
      · subst i;simp [octAxis,hval]
      · simp [octAxis,hi,hzero i hi]
    refine ⟨A,hA,hGen,hAx.trans he,?_⟩
    unfold A
    repeat' rw [←Matrix.mulVec_mulVec]
    rw [show R1.mulVec (octAxis 1)=octAxis 1 from octRotation_fixes_first 6 (by decide) _ _]
    rw [show R2.mulVec (octAxis 1)=octAxis 1 from octRotation_fixes_first 7 (by decide) _ _]
    rw [show R3.mulVec (octAxis 1)=octAxis 1 from octRotation_fixes_first 8 (by decide) _ _]
    rw [show R4.mulVec (octAxis 1)=octAxis 1 from octRotation_fixes_first 7 (by decide) _ _]
    rw [show R5.mulVec (octAxis 1)=octAxis 1 from octRotation_fixes_first 9 (by decide) _ _]
  
  · intro k _ hk;rw [hzero k hk,mul_zero]
  · simp

end
end HomogeneousRanders
