import HomogeneousRanders.ActualIsotropyTransportProof

/-! Actual compactness of the F-unit tangent locus on the sphere.
This uses the compact round unit tangent locus and continuous
positive normalization on the slit, never continuity at zero. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

def roundUnitTangentLocus {ι : Type*} [Fintype ι] : Set (Vec ι × Vec ι) :=
  {z | OnSphere z.1 ∧ Tangent z.1 z.2 ∧ dot z.2 z.2=1}

def finslerUnitTangentLocus {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) : Set (Vec ι × Vec ι) :=
  {z | OnSphere z.1 ∧ Tangent z.1 z.2 ∧ F.F z.1 z.2=1}

theorem roundUnitTangentLocusCompact {ι : Type*} [Fintype ι] :
    IsCompact (roundUnitTangentLocus (ι:=ι)) := by
  let box : Set (Vec ι) := Set.pi Set.univ (fun _ => Set.Icc (-1:ℝ) 1)
  have hb : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hclosed : IsClosed (roundUnitTangentLocus (ι:=ι)) := by
    have hdot : Continuous (fun z : Vec ι × Vec ι => dot z.1 z.2) := by
      unfold dot
      fun_prop
    exact (isClosed_eq (selfDotContinuous.comp continuous_fst) continuous_const).inter
      ((isClosed_eq hdot continuous_const).inter
        (isClosed_eq (selfDotContinuous.comp continuous_snd) continuous_const))
  apply (hb.prod hb).of_isClosed_subset hclosed
  intro z hz
  have hx : roundLength z.1=1 := by rw [roundLength,show dot z.1 z.1=1 from hz.1]; norm_num
  have hy : roundLength z.2=1 := by rw [roundLength,hz.2.2]; norm_num
  constructor
  · intro i hi
    have h := componentAbsLeRoundLength z.1 i
    rw [hx] at h
    exact abs_le.mp h
  · intro i hi
    have h := componentAbsLeRoundLength z.2 i
    rw [hy] at h
    exact abs_le.mp h

theorem roundUnitTangentInSlit {ι : Type*} [Fintype ι] :
    roundUnitTangentLocus (ι:=ι) ⊆ slitAmbient := by
  intro z hz
  refine ⟨?_,?_⟩
  · change 0<dot z.1 z.1
    rw [show dot z.1 z.1=1 from hz.1]
    norm_num
  · change tangentProjection z.1 z.2≠0
    rw [projectionTangentIdentity z.1 z.2 hz.1 hz.2.1]
    intro h
    have h1 := hz.2.2
    rw [h] at h1
    simp [dot] at h1

def normalizeFinslerTangent {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (z : Vec ι × Vec ι) : Vec ι × Vec ι :=
  (z.1,(F.F z.1 z.2)⁻¹ • z.2)

theorem normalizeFinslerTangentContinuous {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) :
    ContinuousOn (normalizeFinslerTangent F) roundUnitTangentLocus := by
  have hF := F.smoothSlit.continuousOn.mono roundUnitTangentInSlit
  have hne : ∀ z∈roundUnitTangentLocus, F.F z.1 z.2≠0 := by
    intro z hz
    have hz2 : z.2≠0 := by intro h; have hh := hz.2.2; rw [h] at hh; simp [dot] at hh
    exact ne_of_gt (F.positive z.1 z.2 hz.1 hz.2.1 hz2)
  exact continuous_fst.continuousOn.prodMk
    ((hF.inv₀ hne).smul continuous_snd.continuousOn)

theorem actualUnitTangentNormalizationImage {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) :
    normalizeFinslerTangent F '' roundUnitTangentLocus=finslerUnitTangentLocus F := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    have hw2 : w.2≠0 := by intro h; have hh := hw.2.2; rw [h] at hh; simp [dot] at hh
    have hp := F.positive w.1 w.2 hw.1 hw.2.1 hw2
    refine ⟨hw.1,tangentScaled w.1 w.2 _ hw.2.1,?_⟩
    change F.F w.1 ((F.F w.1 w.2)⁻¹ • w.2)=1
    rw [F.posHomogeneous _ _ _ hw.1 hw.2.1 (inv_pos.mpr hp)]
    exact inv_mul_cancel₀ (ne_of_gt hp)
  · intro hz
    have hy : z.2≠0 := by
      intro h
      have hunit := hz.2.2
      rw [h,F.zero _ hz.1] at hunit
      norm_num at hunit
    let r := roundLength z.2
    have hr : 0<r := Real.sqrt_pos.mpr (roundDotSelfPositive z.2 hy)
    let w := (z.1,r⁻¹ • z.2)
    have hw : w∈roundUnitTangentLocus :=
      ⟨hz.1,tangentScaled _ _ _ hz.2.1,normalizedRoundDirection z.2 hy⟩
    refine ⟨w,hw,?_⟩
    apply Prod.ext
    · rfl
    · change (F.F z.1 (r⁻¹ • z.2))⁻¹ • (r⁻¹ • z.2)=z.2
      rw [F.posHomogeneous _ _ _ hz.1 hz.2.1 (inv_pos.mpr hr),hz.2.2,mul_one,
        inv_inv,smul_smul,mul_inv_cancel₀ (ne_of_gt hr),one_smul]

theorem actualFinslerUnitTangentCompact {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) : IsCompact (finslerUnitTangentLocus F) := by
  rw [←actualUnitTangentNormalizationImage F]
  exact roundUnitTangentLocusCompact.image_of_continuousOn (normalizeFinslerTangentContinuous F)

end
end HomogeneousRanders
