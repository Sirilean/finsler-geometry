import HomogeneousRanders.ActualSphereActionSardRegularPoint
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! A smooth map from a lower-dimensional coordinate sphere
cannot fill a higher-dimensional sphere. Both source charts
are actual global stereographic parametrizations. Projecting
to the target's last n coordinates and applying Mathlib's
Hausdorff-dimension Sard theorem gives an omitted point. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal

theorem actualSphereLowerDimension_omitsPoint {m n:ℕ} (hmn:m<n)
    (b:Vec (Fin (m+1))→Vec (Fin (n+1))) (hb:ContDiff ℝ ∞ b):
    ∃ p:RoundSphereType n,∀ x:RoundSphereType m,b x.val≠p.val:=by
  let f:=fun q:Vec (Fin m)=>stereoTail (b (actualStereoX 1 q))
  let g:=fun q:Vec (Fin m)=>stereoTail (b (actualStereoX (-1) q))
  have htail:ContDiff ℝ ∞ (stereoTail (n:=n)):=by
    unfold stereoTail
    fun_prop
  have hf:ContDiff ℝ 1 f:=
    (htail.comp (hb.comp (actualStereoXSmooth 1))).of_le (by simp)
  have hg:ContDiff ℝ 1 g:=
    (htail.comp (hb.comp (actualStereoXSmooth (-1)))).of_le (by simp)
  let U:=Set.range f∪Set.range g
  have hDim:dimH U≤(m:ℝ≥0∞):=by
    rw [dimH_union]
    apply max_le
    · simpa [Vec,Module.finrank_fintype_fun_eq_card] using hf.dimH_range_le
    · simpa [Vec,Module.finrank_fintype_fun_eq_card] using hg.dimH_range_le
  have hdense:Dense Uᶜ:=dense_compl_of_dimH_lt_finrank (hDim.trans_lt (by
    simp [Vec,Module.finrank_fintype_fun_eq_card]
    exact_mod_cast hmn))
  let V: Set (Vec (Fin n)):={z|dot z z<1}
  have hV:IsOpen V:=isOpen_lt (by unfold dot;fun_prop) continuous_const
  obtain ⟨z,hz,hzV⟩:=hdense.exists_mem_open hV ⟨0,by simp [V,dot]⟩
  let p : Vec (Fin (n+1)) :=Fin.cons (Real.sqrt (1-dot z z)) z
  have hz0:0≤1-dot z z:=sub_nonneg.mpr (le_of_lt hzV)
  have htailp:stereoTail p=z:=by funext i;exact Fin.cons_succ _ _ _
  have hp:OnSphere p:=by
    unfold OnSphere
    rw [stereoSplit,htailp,show p 0=Real.sqrt (1-dot z z) from Fin.cons_zero _ _,
      ←pow_two,Real.sq_sqrt hz0]
    ring
  refine ⟨⟨p,hp⟩,?_⟩
  intro x he
  obtain ⟨s,hs,hDom⟩:=actualStereoTwoCover x
  have hx:=actualStereoRightInverse s hs x.val x.property hDom
  have htailx:stereoTail (b x.val)=z:=by rw [he,htailp]
  have hs' : s=1∨s=-1:=by
    rcases mul_eq_zero.mp (show (s-1)*(s+1)=0 by nlinarith) with h|h
    · left;linarith
    · right;linarith
  rcases hs' with rfl|rfl
  · apply hz
    left
    refine ⟨actualStereoY 1 x.val,?_⟩
    change stereoTail (b (actualStereoX 1 (actualStereoY 1 x.val)))=z
    rwa [hx]
  · apply hz
    right
    refine ⟨actualStereoY (-1) x.val,?_⟩
    change stereoTail (b (actualStereoX (-1) (actualStereoY (-1) x.val)))=z
    rwa [hx]

end
end HomogeneousRanders
