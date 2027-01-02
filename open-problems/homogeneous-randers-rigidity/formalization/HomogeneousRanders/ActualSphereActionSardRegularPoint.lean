import HomogeneousRanders.ActualSphereActionSmoothEquivariantMap
import HomogeneousRanders.ActualRoundSphereAtlas
import Mathlib.MeasureTheory.Function.Jacobian

/-! Equal-dimensional Sard on the genuine two stereographic
charts. Any actual smooth surjection of the sphere has a point
where its tangent derivative is injective. No Sard theorem on
abstract manifolds or equivariant rigidity is assumed. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff

theorem actualSphereMap_tangent {n:ℕ}
    (b:Vec (Fin (n+1))→Vec (Fin (n+1))) (hb:ContDiff ℝ ∞ b)
    (hS:∀ x,OnSphere x→OnSphere (b x))
    (x v:Vec (Fin (n+1))) (hx:OnSphere x) (hv:Tangent x v):
    Tangent (b x) (fderiv ℝ b x v):=by
  let γ:=actualNavigationTangentCurve x v
  obtain ⟨h0,hd,hγ⟩:=actualNavigationTangentCurveSpec x v hx hv
  change γ 0 = x at h0
  let c:=fun t=>b (γ t)
  have hc:HasDerivAt c (fderiv ℝ b x v) 0:=by
    have H:=((hb.differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hd)
    rwa [h0] at H
  have hD:=dotCurveDerivativeActual c c 0 _ _ hc hc
  have hEq:(fun t=>dot (c t) (c t))=fun _=>(1:ℝ):=funext fun t=>hS _ (hγ t)
  rw [hEq] at hD
  have h:=hD.unique (hasDerivAt_const (0:ℝ) (1:ℝ))
  change dot (b x) (fderiv ℝ b x v)=0
  simp only [c,h0] at h
  rw [dotComm (fderiv ℝ b x v) (b x)] at h
  linarith

def actualSphereMap_subtype {n:ℕ} (b:Vec (Fin (n+1))→Vec (Fin (n+1)))
    (hS:∀ x,OnSphere x→OnSphere (b x)) (x:RoundSphereType n):RoundSphereType n:=
  ⟨b x.val,hS x.val x.property⟩

theorem actualStereoTwoCover {n:ℕ} (x:RoundSphereType n):
    ∃ s:ℝ,s*s=1 ∧ x.val∈actualStereoDomain s:=by
  by_cases h:x.val 0=1
  · refine ⟨-1,by norm_num,?_⟩
    change (-1:ℝ)*x.val 0≠1
    rw [h];norm_num
  · refine ⟨1,by norm_num,?_⟩
    change (1:ℝ)*x.val 0≠1
    rwa [one_mul]

def actualSphereSardChartDomain {n:ℕ} (b:Vec (Fin (n+1))→Vec (Fin (n+1))) (s:ℝ):
    Set (Vec (Fin n)):=
  {q|b (actualStereoX s q)∈actualStereoDomain (1:ℝ)}

def actualSphereSardChartMap {n:ℕ} (b:Vec (Fin (n+1))→Vec (Fin (n+1))) (s:ℝ)
    (q:Vec (Fin n)):Vec (Fin n):=
  actualStereoY 1 (b (actualStereoX s q))

def actualSphereSardChartDerivative {n:ℕ} (b:Vec (Fin (n+1))→Vec (Fin (n+1))) (s:ℝ)
    (q:Vec (Fin n)):Vec (Fin n)→L[ℝ]Vec (Fin n):=
  (fderiv ℝ (actualStereoY 1) (b (actualStereoX s q))).comp
    ((fderiv ℝ b (actualStereoX s q)).comp (fderiv ℝ (actualStereoX s) q))

theorem actualSphereSardChart_hasDerivative {n:ℕ}
    (b:Vec (Fin (n+1))→Vec (Fin (n+1))) (hb:ContDiff ℝ ∞ b)
    (s:ℝ) (q:Vec (Fin n)) (hq:q∈actualSphereSardChartDomain b s):
    HasFDerivAt (actualSphereSardChartMap b s) (actualSphereSardChartDerivative b s q) q:=by
  exact ((actualStereoYSmoothAt 1 _ hq).differentiableAt (by simp)).hasFDerivAt.comp q
    (((hb.differentiable (by simp) (actualStereoX s q)).hasFDerivAt).comp q
      ((actualStereoXSmooth s).differentiable (by simp) q).hasFDerivAt)

theorem actualSphereSardChart_det_ne_zero_tangentInjective {n:ℕ}
    (b:Vec (Fin (n+1))→Vec (Fin (n+1))) (s:ℝ) (hs:s*s=1)
    (q:Vec (Fin n)) (h:(actualSphereSardChartDerivative b s q).det≠0):
    ∀ v,Tangent (actualStereoX s q) v→fderiv ℝ b (actualStereoX s q) v=0→v=0:=by
  intro v hv hv0
  let w:=fderiv ℝ (actualStereoY s) (actualStereoX s q) v
  have hX:fderiv ℝ (actualStereoX s) q w=v:=actualStereoDifferentialRightInverse s hs q v hv
  let L:=actualSphereSardChartDerivative b s q
  have hL:L w=0:=by
    unfold L actualSphereSardChartDerivative
    simp [ContinuousLinearMap.comp_apply,hX,hv0]
  have hker:LinearMap.ker L.toLinearMap=⊥:=by
    by_contra hn
    exact h (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hn)
  have hw:w=0:=by
    have H:w∈LinearMap.ker L.toLinearMap:=hL
    rw [hker] at H
    exact H
  rw [←hX,hw,map_zero]

theorem actualSphereMap_exists_regularPoint {n:ℕ}
    (b:Vec (Fin (n+1))→Vec (Fin (n+1))) (hb:ContDiff ℝ ∞ b)
    (hS:∀ x,OnSphere x→OnSphere (b x))
    (hSurj:Function.Surjective (actualSphereMap_subtype b hS)):
    ∃ x:RoundSphereType n,∀ v,Tangent x.val v→fderiv ℝ b x.val v=0→v=0:=by
  by_contra H
  have hdet:∀ s:ℝ,s*s=1→∀ q:Vec (Fin n),q∈actualSphereSardChartDomain b s→
      (actualSphereSardChartDerivative b s q).det=0:=by
    intro s hs q hq
    by_contra hd
    exact H ⟨⟨actualStereoX s q,actualStereoXUnit s hs q⟩,
      actualSphereSardChart_det_ne_zero_tangentInjective b s hs q hd⟩
  let μ:Measure (Vec (Fin n)):=volume
  have hnorth:μ (actualSphereSardChartMap b 1 '' actualSphereSardChartDomain b 1)=0:=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (fun q hq=>(actualSphereSardChart_hasDerivative b hb 1 q hq).hasFDerivWithinAt)
      (hdet 1 (by norm_num))
  have hsouth:μ (actualSphereSardChartMap b (-1) '' actualSphereSardChartDomain b (-1))=0:=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (fun q hq=>(actualSphereSardChart_hasDerivative b hb (-1) q hq).hasFDerivWithinAt)
      (hdet (-1) (by norm_num))
  have hCover:(univ:Set (Vec (Fin n)))⊆
      (actualSphereSardChartMap b 1 '' actualSphereSardChartDomain b 1) ∪
      (actualSphereSardChartMap b (-1) '' actualSphereSardChartDomain b (-1)):=by
    intro z hz
    let Z:RoundSphereType n:=⟨actualStereoX 1 z,actualStereoXUnit 1 (by norm_num) z⟩
    obtain ⟨x,hx⟩:=hSurj Z
    have hB:b x.val=actualStereoX 1 z:=congrArg Subtype.val hx
    have hBdom:b x.val∈actualStereoDomain 1:=by rw [hB];exact actualStereoXDomain 1 (by norm_num) z
    obtain ⟨s,hs,hsdom⟩:=actualStereoTwoCover x
    let q:=actualStereoY s x.val
    have hX:actualStereoX s q=x.val:=actualStereoRightInverse s hs x.val x.property hsdom
    have hq:q∈actualSphereSardChartDomain b s:=by change b (actualStereoX s q)∈actualStereoDomain 1;rw [hX];exact hBdom
    have hqz:actualSphereSardChartMap b s q=z:=by unfold actualSphereSardChartMap;rw [hX,hB,actualStereoLeftInverse 1 (by norm_num)]
    have hsCases:s=1∨s= -1:=by
      have h0:(s-1)*(s+1)=0:=by nlinarith
      rcases mul_eq_zero.mp h0 with h|h
      · left;linarith
      · right;linarith
    rcases hsCases with rfl|rfl
    · exact Or.inl ⟨q,hq,hqz⟩
    · exact Or.inr ⟨q,hq,hqz⟩
  have hnull:μ (univ:Set (Vec (Fin n)))=0:=by
    apply le_antisymm _ (zero_le _)
    calc
      μ univ≤μ (_ ∪ _):=measure_mono hCover
      _≤μ (actualSphereSardChartMap b 1 '' actualSphereSardChartDomain b 1)+
          μ (actualSphereSardChartMap b (-1) '' actualSphereSardChartDomain b (-1)):=measure_union_le _ _
      _=0:=by rw [hnorth,hsouth,add_zero]
  exact (ne_of_gt (isOpen_univ.measure_pos μ Set.univ_nonempty)) hnull

end
end HomogeneousRanders
