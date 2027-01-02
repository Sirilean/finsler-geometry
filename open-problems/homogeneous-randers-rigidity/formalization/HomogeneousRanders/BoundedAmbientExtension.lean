import HomogeneousRanders.CompactLocalLipschitz

/-! The true intrinsic field is Lipschitz on its compact locus.
Extend its two finite coordinate blocks by the scalar Lipschitz
extension theorem and clip beyond a genuine bound. Values on the
unit tangent locus are unchanged. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

theorem intrinsicAmbientFieldLocallyLipschitz {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hAtlas : HasAtlas (ι:=ι) n) :
    LocallyLipschitzOn (finslerUnitTangentLocus F) (intrinsicAmbientField F hAtlas) := by
  let K := finslerUnitTangentLocus F
  let f := intrinsicAmbientField F hAtlas
  intro z hz
  obtain ⟨A,hA,he⟩ := intrinsicAmbientFieldLocalExtension F hAtlas z hz
  obtain ⟨L,U,hU,hLip⟩ := (hA.of_le (by simp : (1:WithTop ℕ∞)≤∞)).exists_lipschitzOnWith
  let V : Set (Vec ι × Vec ι) := U ∩ {w | f w=A w} ∩ K
  have he' : ∀ᶠ w in nhdsWithin z K, f w=A w := eventually_nhdsWithin_iff.mpr he
  have hV : V∈nhdsWithin z K := by
    exact inter_mem (inter_mem (mem_nhdsWithin_of_mem_nhds hU) he') self_mem_nhdsWithin
  refine ⟨L,V,hV,?_⟩
  intro w hw y hy
  change edist (f w) (f y) ≤ _
  rw [hw.1.2,hy.1.2]
  exact hLip hw.1.1 hy.1.1

theorem intrinsicAmbientFieldLipschitz {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hAtlas : HasAtlas (ι:=ι) n) :
    ∃ L : NNReal, LipschitzOnWith L (intrinsicAmbientField F hAtlas)
      (finslerUnitTangentLocus F) :=
  by
    by_cases he : (finslerUnitTangentLocus F).Nonempty
    · obtain ⟨z,hz,hmax⟩ := (actualFinslerUnitTangentCompact F).exists_isMaxOn he
        (continuous_norm.comp_continuousOn (intrinsicAmbientFieldContinuousOn F hAtlas))
      exact compactLocallyLipschitzBounded _ _ (actualFinslerUnitTangentCompact F)
        (intrinsicAmbientFieldLocallyLipschitz F hAtlas) _ (norm_nonneg _) (fun w hw => hmax hw)
    · have h : finslerUnitTangentLocus F=∅ := Set.not_nonempty_iff_eq_empty.mp he
      rw [h]
      exact ⟨0,lipschitzOnWith_empty _ _⟩

def boundedCoordinateClamp {ι : Type*} (B : ℝ) (u : Vec ι) : Vec ι :=
  fun i => max (-B) (min B (u i))

theorem boundedCoordinateClampLipschitz {ι : Type*} [Fintype ι] (B : ℝ) :
    LipschitzWith 1 (boundedCoordinateClamp (ι:=ι) B) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  have hi : LipschitzWith 1 (fun w : Vec ι => max (-B) (min B (w i))) :=
    ((LipschitzWith.eval i).const_min B).const_max (-B)
  exact hi.dist_le_mul u v

theorem boundedCoordinateClampBound {ι : Type*} [Fintype ι] (B : ℝ) (hB : 0≤B)
    (u : Vec ι) : ‖boundedCoordinateClamp B u‖≤B := by
  rw [←dist_zero_right]
  apply (dist_pi_le_iff hB).mpr
  intro i
  change |max (-B) (min B (u i))-0|≤B
  rw [sub_zero,abs_le]
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem boundedCoordinateClampIdentity {ι : Type*} [Fintype ι] (B : ℝ) (hB : 0≤B)
    (u : Vec ι) (hu : ‖u‖≤B) : boundedCoordinateClamp B u=u := by
  have hu' : dist u (0:Vec ι)≤B := by simpa only [dist_zero_right] using hu
  have h := (dist_pi_le_iff hB).mp hu'
  funext i
  have hi : |u i|≤B := by simpa [Real.dist_eq] using h i
  unfold boundedCoordinateClamp
  rw [min_eq_right (abs_le.mp hi).2,max_eq_right (abs_le.mp hi).1]

theorem actualBoundedAmbientExtension {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hAtlas : HasAtlas (ι:=ι) n)
    (hne : (finslerUnitTangentLocus F).Nonempty) :
    ∃ A : (Vec ι × Vec ι) → Vec ι × Vec ι, ∃ L B : NNReal,
      LipschitzWith L A ∧ (∀ z, ‖A z‖≤(B:ℝ)) ∧
      Set.EqOn (intrinsicAmbientField F hAtlas) A (finslerUnitTangentLocus F) := by
  let K := finslerUnitTangentLocus F
  let f := intrinsicAmbientField F hAtlas
  obtain ⟨L,hL⟩ := intrinsicAmbientFieldLipschitz F hAtlas
  have hfst : LipschitzOnWith L (fun z => (f z).1) K := by
    simpa using (@LipschitzWith.prod_fst (Vec ι) (Vec ι) _ _).comp_lipschitzOnWith hL
  have hsnd : LipschitzOnWith L (fun z => (f z).2) K := by
    simpa using (@LipschitzWith.prod_snd (Vec ι) (Vec ι) _ _).comp_lipschitzOnWith hL
  obtain ⟨a,ha,hea⟩ := hfst.extend_pi
  obtain ⟨b,hb,heb⟩ := hsnd.extend_pi
  obtain ⟨z,hz,hmax⟩ := (actualFinslerUnitTangentCompact F).exists_isMaxOn hne
    (continuous_norm.comp_continuousOn (intrinsicAmbientFieldContinuousOn F hAtlas))
  let B : NNReal := ⟨‖f z‖,norm_nonneg _⟩
  let A := fun w => (boundedCoordinateClamp B (a w),boundedCoordinateClamp B (b w))
  have ha' : LipschitzWith L (fun w => boundedCoordinateClamp B (a w)) := by
    simpa using (boundedCoordinateClampLipschitz (ι:=ι) B).comp ha
  have hb' : LipschitzWith L (fun w => boundedCoordinateClamp B (b w)) := by
    simpa using (boundedCoordinateClampLipschitz (ι:=ι) B).comp hb
  refine ⟨A,L,B,by simpa [A] using ha'.prodMk hb',?_,?_⟩
  · intro w
    rw [Prod.norm_def]
    exact max_le (boundedCoordinateClampBound _ B.2 _) (boundedCoordinateClampBound _ B.2 _)
  · intro w hw
    have hm : ‖f w‖≤(B:ℝ) := hmax hw
    rw [Prod.norm_def] at hm
    have h1 : ‖(f w).1‖≤(B:ℝ) := (le_max_left _ _).trans hm
    have h2 : ‖(f w).2‖≤(B:ℝ) := (le_max_right _ _).trans hm
    apply Prod.ext
    · change (f w).1=boundedCoordinateClamp B (a w)
      rw [←hea hw]
      dsimp only
      exact (boundedCoordinateClampIdentity _ B.2 _ h1).symm
    · change (f w).2=boundedCoordinateClamp B (b w)
      rw [←heb hw]
      dsimp only
      exact (boundedCoordinateClampIdentity _ B.2 _ h2).symm

end
end HomogeneousRanders
