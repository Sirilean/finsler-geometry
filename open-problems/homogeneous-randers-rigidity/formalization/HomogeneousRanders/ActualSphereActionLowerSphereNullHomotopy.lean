import HomogeneousRanders.ActualSphereActionSphereApproxHomotopy

/-! Every continuous map S^m→S^n for m<n is nullhomotopic.
The proof approximates the map by an actual smooth one,
finds an omitted point using the two source charts and
Hausdorff dimension, then contracts away from that point by
normalized straight segments to its antipode. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff ContinuousMap

theorem actualSphere_antipodeSegment_nonzero {n:ℕ}
    (x p:RoundSphereType n) (hxp:x.val≠p.val) (t:unitInterval):
    x.val+t.val • (-p.val-x.val)≠0:=by
  intro h
  have he:(1-t.val) • x.val=t.val • p.val:=by
    rw [sub_smul,one_smul]
    have h':x.val+(-(t.val • p.val)-t.val • x.val)=0:=by
      simpa [smul_sub,smul_neg] using h
    calc
      x.val-t.val • x.val=(x.val+(-(t.val • p.val)-t.val • x.val))+t.val • p.val:=by abel
      _=t.val • p.val:=by rw [h',zero_add]
  have hDot:=congrArg (fun z:Vec (Fin (n+1))=>dot z z) he
  simp only [dotSmulLeft,dotSmulRight,show dot x.val x.val=1 from x.property,
    show dot p.val p.val=1 from p.property,mul_one] at hDot
  have ht:t.val=1/2:=by nlinarith
  rw [ht,show (1:ℝ)-1/2=1/2 by norm_num] at he
  have hx:=congrArg (fun z:Vec (Fin (n+1))=>(2:ℝ) • z) he
  simp [smul_smul] at hx
  exact hxp hx

theorem actualSphere_map_omittedPoint_nullHomotopic {m n:ℕ}
    (F:C(RoundSphereType m,RoundSphereType n))
    (p:RoundSphereType n) (hAvoid:∀ x:RoundSphereType m,(F x).val≠p.val):
    ∃ q:RoundSphereType n,F.Homotopic (ContinuousMap.const (RoundSphereType m) q):=by
  let f:=fun x:RoundSphereType m=>(F x).val
  let g:=fun _:RoundSphereType m=> -p.val
  have hf:Continuous f:=continuous_subtype_val.comp F.continuous
  have hg:Continuous g:=continuous_const
  have hG:∀ x,g x≠0:=fun x=>neg_ne_zero.mpr (actualSphere_nonzero p)
  have hNZ:∀ (t:unitInterval) x,f x+t.val • (g x-f x)≠0:=
    fun t x=>actualSphere_antipodeSegment_nonzero (F x) p (hAvoid x) t
  have H:=actualSphere_normalizedSegmentHomotopy f g hf hg (fun x=>(F x).property) hG hNZ
  let q:=sphereNormalizePoint (-p.val) (neg_ne_zero.mpr (actualSphere_nonzero p))
  refine ⟨q,?_⟩
  exact H

theorem actualSphere_lowerDimension_nullHomotopic {m n:ℕ} (hmn:m<n)
    (F:C(RoundSphereType m,RoundSphereType n)):
    ∃ q:RoundSphereType n,F.Homotopic (ContinuousMap.const (RoundSphereType m) q):=by
  obtain ⟨b,hS,hb,hHom⟩:=actualSphere_continuousMap_smoothHomotopy F
  obtain ⟨p,hAvoid⟩:=actualSphereLowerDimension_omitsPoint hmn b hb
  let B:C(RoundSphereType m,RoundSphereType n):=
    ⟨fun x=>⟨b x.val,hS _ x.property⟩,(hb.continuous.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨q,hB⟩:=actualSphere_map_omittedPoint_nullHomotopic B p hAvoid
  exact ⟨q,hHom.trans hB⟩

end
end HomogeneousRanders
