import HomogeneousRanders.ActualSphereActionFourCubeNoRadialExtension

/-! A putative contraction of the identity of S³ gives an
actual continuous map on all of ℝ⁴ into S³: make the contraction
constant already inside radius 1/2 and equal to radial
normalization outside radius 1. Multiplying by max(1,|x|)
then gives a continuous nowhere-zero map that equals the
identity outside the unit ball. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContinuousMap

def actualSphereContractionTime (x:ActualV4):unitInterval:=
  ⟨max 0 (min 1 (2-2*roundLength x)),le_max_left _ _,
    max_le (by norm_num) (min_le_left _ _)⟩

theorem actualSphereContractionTime_continuous:Continuous actualSphereContractionTime:=
  (continuous_const.max (continuous_const.min (continuous_const.sub
    (continuous_const.mul roundLengthContinuous)))).subtype_mk _

theorem actualSphereContractionTime_inner (x:ActualV4) (hx:roundLength x≤1/2):
    actualSphereContractionTime x=1:=by
  apply Subtype.ext
  change max (0:ℝ) (min 1 (2-2*roundLength x))=1
  rw [min_eq_left (by linarith),max_eq_right (by norm_num)]

theorem actualSphereContractionTime_outer (x:ActualV4) (hx:1≤roundLength x):
    actualSphereContractionTime x=0:=by
  apply Subtype.ext
  change max (0:ℝ) (min 1 (2-2*roundLength x))=0
  apply max_eq_left
  exact (min_le_right _ _).trans (by linarith)

def actualSphereContractionDirection (a:RoundSphereType 3) (x:ActualV4):RoundSphereType 3:=
  if hx:x≠0 then sphereNormalizePoint x hx else a

theorem actualSphereContractionDirection_continuousOn (a:RoundSphereType 3):
    ContinuousOn (actualSphereContractionDirection a) {x:ActualV4|x≠0}:=by
  apply continuousOn_iff_continuous_restrict.mpr
  let K:={x:ActualV4|x≠0}
  have he:(fun x:K=>actualSphereContractionDirection a x.val)=
      fun x:K=>sphereNormalizePoint x.val x.property:=by
    funext x; rw [actualSphereContractionDirection,dif_pos (show x.val ≠ 0 from x.property)]
  change Continuous (fun x:K=>actualSphereContractionDirection a x.val)
  rw [he]
  apply continuous_induced_rng.2
  change Continuous (fun x:K=>(roundLength x.val)⁻¹ • x.val)
  exact ((roundLengthContinuous.comp continuous_subtype_val).inv₀
    (fun x=>(roundLengthPositive _ x.property).ne')).smul continuous_subtype_val

def actualSphereContractionExtend (a:RoundSphereType 3)
    (H:ContinuousMap.Homotopy (ContinuousMap.id (RoundSphereType 3))
      (ContinuousMap.const (RoundSphereType 3) a)) (x:ActualV4):RoundSphereType 3:=
  H (actualSphereContractionTime x,actualSphereContractionDirection a x)

theorem actualSphereContractionExtend_inner (a:RoundSphereType 3)
    (H:ContinuousMap.Homotopy (ContinuousMap.id (RoundSphereType 3))
      (ContinuousMap.const (RoundSphereType 3) a))
    (x:ActualV4) (hx:roundLength x≤1/2):actualSphereContractionExtend a H x=a:=by
  rw [actualSphereContractionExtend,actualSphereContractionTime_inner x hx]
  exact H.map_one_left _

theorem actualSphereContractionExtend_outer (a:RoundSphereType 3)
    (H:ContinuousMap.Homotopy (ContinuousMap.id (RoundSphereType 3))
      (ContinuousMap.const (RoundSphereType 3) a))
    (x:ActualV4) (hx:1≤roundLength x):
    (actualSphereContractionExtend a H x).val=actualRadialFour x:=by
  have hx0:x≠0:=by intro h;rw [h] at hx;norm_num [roundLength,dot] at hx
  rw [actualSphereContractionExtend,actualSphereContractionTime_outer x hx]
  refine (congrArg Subtype.val (H.map_zero_left (actualSphereContractionDirection a x))).trans ?_
  change (actualSphereContractionDirection a x).val = _
  rw [actualSphereContractionDirection,dif_pos hx0]
  rfl

theorem actualSphereContractionExtend_continuous (a:RoundSphereType 3)
    (H:ContinuousMap.Homotopy (ContinuousMap.id (RoundSphereType 3))
      (ContinuousMap.const (RoundSphereType 3) a)):
    Continuous (actualSphereContractionExtend a H):=by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx:x=0
  · subst x
    have hNear:∀ᶠ y:ActualV4 in nhds 0,roundLength y<1/2:=by
      exact (roundLengthContinuous (ι:=Fin 4)).continuousAt.eventually (gt_mem_nhds (by norm_num [roundLength,dot] : roundLength (0:ActualV4)<1/2))
    have he:(actualSphereContractionExtend a H)=ᶠ[nhds (0:ActualV4)] (fun _=>a):=
      hNear.mono (fun y hy=>actualSphereContractionExtend_inner a H y hy.le)
    exact continuousAt_const.congr_of_eventuallyEq he
  · have hD:ContinuousAt (actualSphereContractionDirection a) x:=
      (actualSphereContractionDirection_continuousOn a).continuousAt
        (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds hx)
    exact H.continuous.continuousAt.comp
      (actualSphereContractionTime_continuous.continuousAt.prodMk hD)

theorem actualSphereContraction_globalNonzero (a:RoundSphereType 3)
    (H:ContinuousMap.Homotopy (ContinuousMap.id (RoundSphereType 3))
      (ContinuousMap.const (RoundSphereType 3) a)):
    ∃ G:ActualV4→ActualV4,Continuous G∧(∀ x,G x≠0)∧
      ∀ x,1≤roundLength x→G x=x:=by
  let G:=fun x:ActualV4=>(max 1 (roundLength x)) • (actualSphereContractionExtend a H x).val
  have hG:Continuous G:=(continuous_const.max roundLengthContinuous).smul
    (continuous_subtype_val.comp (actualSphereContractionExtend_continuous a H))
  refine ⟨G,hG,?_,?_⟩
  · intro x
    exact smul_ne_zero (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
      (actualSphere_nonzero (actualSphereContractionExtend a H x))
  · intro x hx
    change max 1 (roundLength x) • (actualSphereContractionExtend a H x).val=x
    rw [max_eq_right hx,actualSphereContractionExtend_outer a H x hx,actualRadialFour,
      smul_smul,mul_inv_cancel₀ (ne_of_gt (lt_of_lt_of_le zero_lt_one hx)),one_smul]

end
end HomogeneousRanders
