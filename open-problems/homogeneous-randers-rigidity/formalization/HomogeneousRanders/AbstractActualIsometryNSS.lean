import HomogeneousRanders.AbstractActualIsometryLocalNSS
import HomogeneousRanders.ActualSphereActionActualLieRecognition

/-! No-small-subgroups and the actual finite faithful Haar
matrix representation for the compact abstract Finsler
isometry group. All transformation-group prerequisites are
derived from the genuine atlas, flow, and constant flag
curvature. The existing Haar-L² finite-eigenspace proof is
used as a theorem, not reimplemented. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [SimplyConnectedSpace M] [CompactSpace M]
  {I : Type v} (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))
  (hn : 2≤n) (hK : AbstractAtlasConstantFlag A 1)
local instance : TopologicalSpace (AbstractActualIsometryGroup A) := abstractActualIsometryTopology A
local notation "K" => AbstractActualIsometryGroup A

private theorem abstractActualNSSDerivativeBound {d : ℕ}
    (f : Vec (Fin d) → Vec (Fin d))
    (L : Vec (Fin d) → Vec (Fin d) →L[ℝ] Vec (Fin d))
    (q : Vec (Fin d)) (δ : ℝ)
    (hder : ∀ t ∈ Metric.closedBall q δ, HasFDerivAt f (L t) t)
    (hbound : ∀ t ∈ Metric.closedBall q δ, ‖L t‖ ≤ (1/4 : ℝ))
    (x y : Vec (Fin d)) (hx : x ∈ Metric.closedBall q δ)
    (hy : y ∈ Metric.closedBall q δ) :
    ‖f y - f x‖ ≤ (1/4 : ℝ) * ‖y-x‖ := by
  exact (convex_closedBall q δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun t ht => (hder t ht).hasFDerivWithinAt) hbound hx hy

include G hn hK in
theorem abstractActualIsometryNoSmallSubgroups :
    ∃ U : Set K,IsOpen U ∧ (1:K)∈U ∧
      ∀ H : Subgroup K,(H:Set K)⊆U→H=⊥ := by
  let x := Classical.choice (inferInstance : Nonempty M)
  obtain ⟨i,hi⟩ := A.cover x
  let q := A.chart i x
  obtain ⟨δ,hδ,U,hUo,hU1,hBall,hDer,hCenter⟩ :=
    abstractActualIsometryLocalDerivativeNeighborhood A G hn hK x i hi
  refine ⟨U,hUo,hU1,?_⟩
  intro H hH
  have hDisp : ∀ D∈H,∀ r∈Metric.closedBall q δ,
      ‖abstractIsometryCoordinateMap A D.val i i r-r‖≤δ/8+‖r-q‖/4 := by
    intro D hD r hr
    let f := fun t : Vec (Fin n)=>abstractIsometryCoordinateMap A D.val i i t-t
    have hder : ∀ t∈Metric.closedBall q δ,HasFDerivAt f
        (fderiv ℝ (abstractIsometryCoordinateMap A D.val i i) t-ContinuousLinearMap.id ℝ _) t := by
      intro t ht
      let d := abstractActualIsometryRepresentative A D
      have hs := (d.smoothF i i t (hBall ht) (by rw [abstractActualIsometryRepresentativeBase];exact (hDer D (hH hD) t ht).1)).differentiableAt (by simp)
      rw [abstractActualIsometryRepresentativeBase] at hs
      exact hs.hasFDerivAt.sub (hasFDerivAt_id t)
    have hBound : ∀ t∈Metric.closedBall q δ,
        ‖fderiv ℝ (abstractIsometryCoordinateMap A D.val i i) t-ContinuousLinearMap.id ℝ (Vec (Fin n))‖ ≤ (1/4:ℝ) :=
      fun t ht => (hDer D (hH hD) t ht).2
    have hLip : ‖f r-f q‖≤(1/4:ℝ)*‖r-q‖ :=
      abstractActualNSSDerivativeBound f _ q δ hder hBound q r
        (Metric.mem_closedBall_self hδ.le) hr
    have hTri := norm_add_le (f r-f q) (f q)
    rw [sub_add_cancel] at hTri
    have hC := hCenter D (hH hD)
    change ‖f q‖<δ/8 at hC
    change ‖f r‖≤_
    linarith
  by_contra hnH
  obtain ⟨D,hD,hD1⟩ : ∃ D∈H,D≠(1:K) := by
    by_contra h
    push_neg at h
    exact hnH (le_antisymm (fun d hd=>by rw [h d hd];exact Subgroup.one_mem _) bot_le)
  obtain ⟨r,hr,hMove⟩ : ∃ r∈Metric.ball q (δ/4),D.val ((A.chart i).symm r)≠(A.chart i).symm r := by
    by_contra h
    push_neg at h
    have hnear : ∀ᶠ y in nhds x,D.val y=y := by
      have hc := ((A.chart i).continuousOn_toFun x hi).continuousAt ((A.chart i).open_source.mem_nhds hi)
      filter_upwards [hc.eventually (Metric.ball_mem_nhds q (by positivity : 0<δ/4)),
        (A.chart i).open_source.mem_nhds hi] with y hy hyi
      have he := h (A.chart i y) hy
      rw [(A.chart i).left_inv hyi] at he
      exact he
    exact hD1 (abstractActualLocalIdentityIsometry A G hn hK D x hnear)
  let z := (A.chart i).symm r
  let O := {y : M | ∃ E∈H,y=E.val z}
  have hz : z∈O := ⟨1,H.one_mem,rfl⟩
  have hr' : r∈Metric.closedBall q δ := Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hr).trans_le (by linarith)).le
  have hzChart : z∈(A.chart i).source := (A.chart i).map_target (hBall hr')
  have hOrbit : ∀ y∈O,y∈(A.chart i).source ∧ A.chart i y∈Metric.closedBall q δ := by
    rintro y ⟨B,hB,rfl⟩
    have hsource := (hDer B (hH hB) r hr').1
    have h := hDisp B hB r hr'
    have hsmall : ‖r-q‖<δ/4 := by simpa [Metric.mem_ball,dist_eq_norm] using hr
    have hTri := norm_add_le (abstractIsometryCoordinateMap A B.val i i r-r) (r-q)
    have he : (abstractIsometryCoordinateMap A B.val i i r-r)+(r-q)=A.chart i (B.val z)-q := by
      change (A.chart i (B.val z)-r)+(r-q)=A.chart i (B.val z)-q
      abel
    rw [he] at hTri
    refine ⟨hsource,Metric.mem_closedBall.mpr ?_⟩
    rw [dist_eq_norm]
    linarith
  let T : Set ℝ := {d | ∃ B∈H,∃ y∈O,d=‖A.chart i (B.val y)-A.chart i y‖}
  have hTne : T.Nonempty := ⟨_,D,hD,z,hz,rfl⟩
  have hOact : ∀ B∈H,∀ y∈O,B.val y∈O := by
    rintro B hB y ⟨E,hE,rfl⟩
    exact ⟨B*E,H.mul_mem hB hE,rfl⟩
  have hTbd : BddAbove T := by
    refine ⟨2*δ,?_⟩
    rintro s ⟨B,hB,y,hy,rfl⟩
    have h1 := Metric.mem_closedBall.mp (hOrbit y hy).2
    have h2 := Metric.mem_closedBall.mp (hOrbit (B.val y) (hOact B hB y hy)).2
    have h := dist_triangle (A.chart i (B.val y)) q (A.chart i y)
    rw [dist_comm q] at h
    simp only [dist_eq_norm] at h h1 h2
    linarith
  let m := sSup T
  have hm : 0<m := by
    have hpos : 0<‖A.chart i (D.val z)-A.chart i z‖ :=
      norm_pos_iff.mpr (fun h=>hMove ((A.chart i).injOn (hOrbit _ (hOact D hD z hz)).1 hzChart (sub_eq_zero.mp h)))
    exact hpos.trans_le (le_csSup hTbd ⟨D,hD,z,hz,rfl⟩)
  obtain ⟨s,hs,hlarge⟩ := exists_lt_of_lt_csSup hTne (show 3*m/4<m by linarith)
  obtain ⟨B,hB,y,hy,rfl⟩ := hs
  let p := A.chart i y
  let z' := A.chart i (B.val y)
  let f := fun t : Vec (Fin n)=>abstractIsometryCoordinateMap A B.val i i t-t
  have hp : p∈Metric.closedBall q δ := (hOrbit y hy).2
  have hz' : z'∈Metric.closedBall q δ := (hOrbit (B.val y) (hOact B hB y hy)).2
  have hder : ∀ t∈Metric.closedBall q δ,HasFDerivAt f
      (fderiv ℝ (abstractIsometryCoordinateMap A B.val i i) t-ContinuousLinearMap.id ℝ _) t := by
    intro t ht
    let b := abstractActualIsometryRepresentative A B
    have h := (b.smoothF i i t (hBall ht) (by rw [abstractActualIsometryRepresentativeBase];exact (hDer B (hH hB) t ht).1)).differentiableAt (by simp)
    rw [abstractActualIsometryRepresentativeBase] at h
    exact h.hasFDerivAt.sub (hasFDerivAt_id t)
  have hBound : ∀ t∈Metric.closedBall q δ,
      ‖fderiv ℝ (abstractIsometryCoordinateMap A B.val i i) t-ContinuousLinearMap.id ℝ (Vec (Fin n))‖ ≤ (1/4:ℝ) :=
    fun t ht => (hDer B (hH hB) t ht).2
  have hLip : ‖f z'-f p‖≤(1/4:ℝ)*‖z'-p‖ :=
    abstractActualNSSDerivativeBound f _ q δ hder hBound p z' hp hz'
  have hf1 : f p=z'-p := by
    unfold f p z' abstractIsometryCoordinateMap
    rw [Function.comp_apply,Function.comp_apply,(A.chart i).left_inv (hOrbit y hy).1]
  have hf2 : f z'=A.chart i ((B*B).val y)-z' := by
    unfold f z' abstractIsometryCoordinateMap
    rw [Function.comp_apply,Function.comp_apply,(A.chart i).left_inv (hOrbit _ (hOact B hB y hy)).1]
    rfl
  have he : A.chart i ((B*B).val y)-p=(2:ℝ) • (z'-p)+(f z'-f p) := by
    rw [hf1,hf2]
    module
  have hM : ‖A.chart i ((B*B).val y)-p‖≤m := le_csSup hTbd ⟨B*B,H.mul_mem hB hB,y,hy,rfl⟩
  have hTri := norm_add_le (A.chart i ((B*B).val y)-p) (-(f z'-f p))
  have hEq : A.chart i ((B*B).val y)-p+ -(f z'-f p)=(2:ℝ) • (z'-p) := by rw [he];abel
  rw [hEq,norm_smul,norm_neg,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0≤(2:ℝ))] at hTri
  change 3*m/4<‖z'-p‖ at hlarge
  linarith

include G hn hK in
theorem abstractActualIsometryFaithfulMatrix :
    Nonempty (ActualFiniteMatrixEmbedding K) := by
  letI := abstractActualIsometryCompact A G hn hK
  letI := abstractActualIsometryHausdorff A hn
  letI := abstractActualIsometryTopologicalGroup A G hn hK
  letI := abstractActualIsometrySecondCountable A G hn hK
  obtain ⟨U,hU,h1,hNSS⟩ := abstractActualIsometryNoSmallSubgroups A G hn hK
  exact actualCompactNSS_finiteMatrixEmbedding U hU h1 hNSS

include G hn hK in
theorem abstractActualIsometryLieRecognition :
    Nonempty (ActualLieRecognition K) := by
  letI := abstractActualIsometryCompact A G hn hK
  letI := abstractActualIsometryHausdorff A hn
  letI := abstractActualIsometryTopologicalGroup A G hn hK
  obtain ⟨D⟩ := abstractActualIsometryFaithfulMatrix.{u,v,0} A G hn hK
  exact actualFiniteMatrixEmbedding_lieRecognition D

end
end HomogeneousRanders
