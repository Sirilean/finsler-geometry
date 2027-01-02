import HomogeneousRanders.ActualContactAngularPartition

/-! Exact global partition of each original shell chart into two
angular charts, radial interval [1,2], and the actual measurable
unit-tangent test set. No angular boundary is counted twice. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal BigOperators

theorem contactUnitNormalizedPreimageIff {n : ℕ} (F : SphereMetric (Fin (n+1)))
    (U : Set (UnitTangent F)) (z : Vec (Fin (n+1))×Vec (Fin (n+1)))
    (hz : z∈actualContactShellLocus F) :
    z∈contactUnitNormalizedPreimage F U ↔
      actualContactShellNormalize F ⟨z,hz⟩∈U := by
  constructor
  · rintro ⟨w,hw,h⟩
    have he : w=⟨z,hz⟩ := Subtype.ext h
    exact he ▸ hw
  · intro h
    exact ⟨⟨z,hz⟩,h,rfl⟩

theorem contactUnitPointInShell {n : ℕ} (F : SphereMetric (Fin (n+1)))
    (a : Vec (Fin (n+1))×Vec (Fin (n+1))) (ha : a∈finslerUnitTangentLocus F) :
    a∈actualContactShellLocus F := by
  have hn : a.2≠0 := by
    intro h
    have hF := ha.2.2
    rw [h,F.zero _ ha.1] at hF
    norm_num at hF
  exact ⟨⟨ha.1,ha.2.1,hn⟩,by simp [actualContactRadius,ha.2.2]⟩

theorem contactShellNormalizedUnitPoint {n : ℕ} (F : SphereMetric (Fin (n+1)))
    (a : Vec (Fin (n+1))×Vec (Fin (n+1))) (ha : a∈finslerUnitTangentLocus F) :
    (actualContactShellNormalize F ⟨a,contactUnitPointInShell F a ha⟩).val=a := by
  change actualContactUnitNormalize F a=a
  simp [actualContactUnitNormalize,actualContactRadius,ha.2.2]

def contactShellFiberPiece {m : ℕ} (F : SphereMetric (Fin (m+2)))
    (i j : Bool) (U : Set (UnitTangent F)) : Set (ChartPhase (m+1)) :=
  contactShellChartDomain F i ∩
    (actualContactChartWrite (contactShellChart (m+1) i) ⁻¹' contactUnitNormalizedPreimage F U) ∩
    {z | contactHemisphereTag (contactRoundDirection z.2)=j}

theorem contactShellFiberPieceImage {m : ℕ} (F : SphereMetric (Fin (m+2)))
    (i j : Bool) (U : Set (UnitTangent F)) :
    contactShellFiberPiece F i j U=
      contactRadialCoordinateMap F (contactShellChart (m+1) i) (contactAngularPole j) ''
        (contactRadiusProductEquiv m '' (contactShellAngularPiece F i j U ×ˢ Icc 1 2)) := by
  let C := contactShellChart (m+1) i
  let s := contactAngularPole j
  let B := contactRadialCoordinateMap F C s
  have hC : ∀ q,q∈C.U := by intro q;cases i <;> exact mem_univ _
  have hs := contactAngularPoleSq j
  ext z
  constructor
  · intro hz
    have hS := hz.1.1.1
    have hv : z.2≠0 := by
      intro h
      have hn := hS.1.2.2
      apply hn
      change fderiv ℝ C.X z.1 z.2=0
      rw [h,map_zero]
    let r := contactChartRadius F C z.1 z.2
    have hr : r∈Icc 1 2 := hS.2
    have hw := contactRoundDirectionUnit z.2 hv
    have hdir := contactAngularPoleDomain (contactRoundDirection z.2) hw
    have htag : contactHemisphereTag (contactRoundDirection z.2)=j := hz.2
    rw [htag] at hdir
    let u := actualStereoY s (contactRoundDirection z.2)
    have hu := actualStereoRightInverse s hs (contactRoundDirection z.2) hw hdir
    let a : ContactAngularCoordinates m := (z.1,u)
    have he : B (contactRadiusProductEquiv m (a,r))=z := by
      rw [contactRadiusProductEquivApply]
      exact contactRadialCoordinateRightInverse F C s hs z (hC _) hv hdir
    have hRead := contactAngularChartRadialReadout F C s hs a (hC _) r (by linarith [hr.1])
    dsimp only at hRead
    unfold B at he
    rw [he] at hRead
    let x := actualContactChartWrite C (a.1,contactAngularUnit F C s a.1 a.2)
    have hx := contactAngularUnitChartWrite F C s hs a (hC _)
    have hxS := contactUnitPointInShell F x hx
    have hy : actualContactShellNormalize F ⟨actualContactChartWrite C z,hS⟩∈U :=
      (contactUnitNormalizedPreimageIff F U _ hS).mp hz.1.2
    have hEq : actualContactShellNormalize F ⟨x,hxS⟩=
        actualContactShellNormalize F ⟨actualContactChartWrite C z,hS⟩ := by
      apply Subtype.ext
      rw [contactShellNormalizedUnitPoint F x hx]
      exact hRead.2.1.symm
    have ha : a∈contactShellAngularPiece F i j U := by
      refine ⟨?_,?_,?_⟩
      · change contactHemisphereTag (actualStereoX s u)=j
        rwa [hu]
      · exact hz.1.1.2
      · apply (contactUnitNormalizedPreimageIff F U x hxS).mpr
        rw [hEq]
        exact hy
    exact ⟨contactRadiusProductEquiv m (a,r),⟨(a,r),⟨ha,hr⟩,rfl⟩,he⟩
  · rintro ⟨w,⟨⟨a,r⟩,⟨ha,hr⟩,rfl⟩,rfl⟩
    have hR : 0<r := by linarith [hr.1]
    let z := B (contactRadiusProductEquiv m (a,r))
    let x := actualContactChartWrite C (a.1,contactAngularUnit F C s a.1 a.2)
    let y := actualContactChartWrite C z
    have hx := contactAngularUnitChartWrite F C s hs a (hC _)
    have hxS := contactUnitPointInShell F x hx
    have hRead := contactAngularChartRadialReadout F C s hs a (hC _) r hR
    have he : y=actualContactRadialExpand r x := by
      unfold y z
      rw [contactRadiusProductEquivApply]
      simp [B,contactRadialCoordinateMap,actualContactChartWrite,actualContactRadialExpand,x,map_smul]
    have hyS : y∈actualContactShellLocus F := by
      rw [he,actualContactShellImage]
      exact ⟨(x,r),⟨hx,hr⟩,rfl⟩
    have hxU := (contactUnitNormalizedPreimageIff F U x hxS).mp ha.2.2
    have hEq : actualContactShellNormalize F ⟨y,hyS⟩=
      actualContactShellNormalize F ⟨x,hxS⟩ := by
      apply Subtype.ext
      rw [contactShellNormalizedUnitPoint F x hx]
      exact hRead.2.1
    refine ⟨⟨⟨hyS,ha.2.1⟩,?_⟩,?_⟩
    · apply (contactUnitNormalizedPreimageIff F U y hyS).mpr
      rw [hEq]
      exact hxU
    · change contactHemisphereTag (contactRoundDirection z.2)=j
      rw [hRead.2.2]
      exact ha.1

end
end HomogeneousRanders
