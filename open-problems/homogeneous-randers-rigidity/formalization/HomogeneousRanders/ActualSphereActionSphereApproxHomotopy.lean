import HomogeneousRanders.ActualQuotientIsometryLift
import HomogeneousRanders.ActualSphereActionLowerSphereImage
import HomogeneousRanders.ActualSphereActionSmoothApproximation

/-! Every continuous map of actual coordinate spheres is
homotopic to a globally smooth ambient map restricted to the
sphere. The homotopy is explicit radial normalization of the
uniformly close segment, with quantitative nonvanishing. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff ContinuousMap

theorem actualSphere_nonzero {n:ℕ} (x:RoundSphereType n):x.val≠0:=by
  intro h
  have H:=x.property
  rw [h] at H
  norm_num [OnSphere,dot] at H

theorem actualSphere_normalizedSegmentHomotopy {m n:ℕ}
    (f g:RoundSphereType m→Vec (Fin (n+1))) (hf:Continuous f) (hg:Continuous g)
    (hF:∀ x,OnSphere (f x)) (hG:∀ x,g x≠0)
    (hNZ:∀ (t:unitInterval) x,f x+t.val • (g x-f x)≠0):
    let F: C(RoundSphereType m,RoundSphereType n):=
      ⟨fun x=>⟨f x,hF x⟩,hf.subtype_mk _⟩
    let B: C(RoundSphereType m,RoundSphereType n):=
      ⟨fun x=>sphereNormalizePoint (g x) (hG x),by
        apply continuous_induced_rng.2
        change Continuous (fun x=>(roundLength (g x))⁻¹ • g x)
        exact ((roundLengthContinuous.comp hg).inv₀ (fun x=>(roundLengthPositive _ (hG x)).ne')).smul hg⟩
    F.Homotopic B:=by
  dsimp
  let c:=fun p:unitInterval×RoundSphereType m=>f p.2+p.1.val • (g p.2-f p.2)
  have hc:Continuous c:=
    (hf.comp continuous_snd).add ((continuous_subtype_val.comp continuous_fst).smul
      ((hg.comp continuous_snd).sub (hf.comp continuous_snd)))
  let J:=fun p:unitInterval×RoundSphereType m=>sphereNormalizePoint (c p) (hNZ p.1 p.2)
  have hJ:Continuous J:=by
    apply continuous_induced_rng.2
    change Continuous (fun p=>(roundLength (c p))⁻¹ • c p)
    exact ((roundLengthContinuous.comp hc).inv₀ (fun p=>(roundLengthPositive _ (hNZ p.1 p.2)).ne')).smul hc
  refine ⟨{toFun:=J,continuous_toFun:=hJ,map_zero_left:=?_,map_one_left:=?_}⟩
  · intro x
    have h0:c (0,x)=f x:=by simp [c]
    apply Subtype.ext
    change (roundLength (c (0,x)))⁻¹ • c (0,x)=f x
    rw [h0,show roundLength (f x)=1 by unfold roundLength;rw [show dot (f x) (f x)=1 from hF x];norm_num]
    simp
  · intro x
    have h1:c (1,x)=g x:=by simp [c]
    apply Subtype.ext
    change (roundLength (c (1,x)))⁻¹ • c (1,x)=(roundLength (g x))⁻¹ • g x
    rw [h1]

theorem actualSphere_continuousMap_smoothHomotopy {m n:ℕ}
    (F:C(RoundSphereType m,RoundSphereType n)):
    ∃ b:Vec (Fin (m+1))→Vec (Fin (n+1)),∃ hS:∀ x,OnSphere x→OnSphere (b x),
      ∃ hb:ContDiff ℝ ∞ b,
      F.Homotopic ⟨fun x=>⟨b x.val,hS _ x.property⟩,
        (hb.continuous.comp continuous_subtype_val).subtype_mk _⟩:=by
  letI:=actualCoordinateSphereCompactSpace m
  letI:Nonempty (RoundSphereType m):=⟨⟨actualStereoX 1 0,actualStereoXUnit 1 (by norm_num) 0⟩⟩
  let f:=fun x:RoundSphereType m=>(F x).val
  have hf:Continuous f:=continuous_subtype_val.comp F.continuous
  have hR:IsCompact (Set.range (fun x:RoundSphereType m=>‖f x‖)):=isCompact_range (continuous_norm.comp hf)
  obtain ⟨r,hr,hrMin⟩:=hR.exists_isMinOn (Set.range_nonempty _) continuous_id.continuousOn
  have hrPos:0<r:=by
    obtain ⟨x,hx⟩:=hr
    rw [←hx]
    exact norm_pos_iff.mpr (actualSphere_nonzero (F x))
  have hBound:∀ x:RoundSphereType m,r≤‖f x‖:=fun x=>hrMin ⟨x,rfl⟩
  obtain ⟨A,hA,hApprox⟩:=actualCompactContinuousSmoothApproximation
    {x:Vec (Fin (m+1))|OnSphere x} (actualCoordinateSphereCompact m) f hf (r/2) (by positivity)
  let g:=fun x:RoundSphereType m=>A x.val
  have hg:Continuous g:=hA.continuous.comp continuous_subtype_val
  have hNZ:∀ (t:unitInterval) x,f x+t.val • (g x-f x)≠0:=by
    intro t x h
    have hEq: t.val • (g x-f x)= -f x:=by
      exact eq_neg_of_add_eq_zero_right h
    have hn:=congrArg norm hEq
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1,norm_neg] at hn
    have hle:t.val*‖g x-f x‖≤‖g x-f x‖:=by
      nlinarith [t.property.2,norm_nonneg (g x-f x)]
    linarith [hBound x,hApprox x]
  have hG:∀ x,g x≠0:=by
    intro x h
    have h1:=hNZ 1 x
    apply h1
    simp [h]
  let a:=fun z:Vec (Fin (m+1))=>(roundLength (A z))⁻¹ • A z
  have hSmooth:∀ x,OnSphere x→ContDiffAt ℝ ∞ a x:=by
    intro x hx
    have hL:ContDiffAt ℝ ∞ roundLength (A x):=by
      unfold roundLength
      exact (show ContDiff ℝ ∞ (fun z:Vec (Fin (n+1))=>dot z z) by unfold dot;fun_prop).contDiffAt.sqrt
        (roundDotSelfPositive _ (hG ⟨x,hx⟩)).ne'
    exact ((hL.comp x hA.contDiffAt).inv (roundLengthPositive _ (hG ⟨x,hx⟩)).ne').smul hA.contDiffAt
  obtain ⟨b,hb,hbSupport,hbEq⟩:=sphereRadialSmoothCompactExtension m a
    (fun x hx=>⟨a,hSmooth x hx,Eventually.of_forall (fun _ _=>rfl)⟩)
  have hS:∀ x,OnSphere x→OnSphere (b x):=by
    intro x hx
    rw [←hbEq hx]
    exact normalizedRoundDirection (A x) (hG ⟨x,hx⟩)
  refine ⟨b,hS,hb,?_⟩
  have H:=actualSphere_normalizedSegmentHomotopy f g hf hg (fun x=>(F x).property) hG hNZ
  have he: (⟨fun x=>sphereNormalizePoint (g x) (hG x),by
      apply continuous_induced_rng.2
      exact ((roundLengthContinuous.comp hg).inv₀ (fun x=>(roundLengthPositive _ (hG x)).ne')).smul hg⟩:
        C(RoundSphereType m,RoundSphereType n))=
      ⟨fun x=>⟨b x.val,hS _ x.property⟩,(hb.continuous.comp continuous_subtype_val).subtype_mk _⟩:=by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    exact hbEq x.property
  rw [he] at H
  exact H

end
end HomogeneousRanders
