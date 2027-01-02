import HomogeneousRanders.SphereCoveringNoReturn
import Mathlib.Topology.Piecewise
import Mathlib.Topology.Compactness.Compact

/-! A local homeomorphism on a noncompact source is not automatically
a covering. This file proves continuation using a genuine compact
bound on *every partial lifted path*, and then the local parameter
dependence needed to construct evenly covered neighborhoods. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology

section Lift
variable {E X : Type*} [TopologicalSpace E] [T2Space E] [TopologicalSpace X] [T2Space X]
variable (f : E→X) (c : ℝ→X) (a : E)

structure BoundedPartialLift (T : ℝ) where
  curve : ℝ→E
  continuousCurve : ContinuousOn curve (Icc 0 T)
  initial : curve 0=a
  over : ∀ t∈Icc 0 T,f (curve t)=c t

omit [T2Space X] in
theorem actualLocalLiftUniqueOn {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    {f : E→X} (hf : IsLocalHomeomorph f) (u v : Y→E)
    (hu : Continuous u) (hv : Continuous v) (he : ∀ y,f (u y)=f (v y))
    (y₀ : Y) (h₀ : u y₀=v y₀) : u=v := by
  let S : Set Y := {y | u y=v y}
  have hS : IsClosed S := isClosed_eq hu hv
  have hOpen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨e,hy',heq⟩ := hf (u y)
    have hv' : v y∈e.source := by rwa [←show u y=v y from hy]
    have H := inter_mem (hu.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hy'))
      (hv.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hv'))
    filter_upwards [H] with z hz
    exact e.injOn hz.1 hz.2 (by simpa [←heq] using he z)
  have hAll : S=univ := IsClopen.eq_univ ⟨hS,hOpen⟩ ⟨y₀,h₀⟩
  funext y
  have hy : y∈S := hAll.symm ▸ mem_univ y
  exact hy

omit [T2Space X] in
/-- Uniqueness is used only on the common lifted interval. -/
theorem actualLocalLiftUniqueInterval (hf : IsLocalHomeomorph f)
    (l r : ℝ) (hlr : l≤r) (u v : ℝ→E)
    (hu : ContinuousOn u (Icc l r)) (hv : ContinuousOn v (Icc l r))
    (he : ∀ t∈Icc l r,f (u t)=f (v t)) (h0 : u l=v l) :
    ∀ t∈Icc l r,u t=v t := by
  letI : PreconnectedSpace (Icc l r) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hh := actualLocalLiftUniqueOn hf ((Icc l r).restrict u) ((Icc l r).restrict v)
    (continuousOn_iff_continuous_restrict.mp hu) (continuousOn_iff_continuous_restrict.mp hv)
    (fun t => he t.val t.property) (⟨l,le_rfl,hlr⟩:Icc l r) h0
  intro t ht
  exact congrFun hh ⟨t,ht⟩

/-- Extend an existing partial lift along a genuine inverse chart. -/
def actualPartialLiftAppend (f : E→X) (c : ℝ→X) (a : E)
    (l r : ℝ) (hl : 0≤l) (hlr : l≤r)
    (L : BoundedPartialLift f c a l)
    (e : OpenPartialHomeomorph E X) (he : f=e)
    (hStart : L.curve l∈e.source)
    (hc : Continuous c) (hTarget : ∀ t∈Icc l r,c t∈e.target) :
    BoundedPartialLift f c a r := by
  classical
  let g := fun t => e.symm (c t)
  have hmatch : L.curve l=g l := by
    change L.curve l=e.symm (c l)
    apply e.injOn hStart (e.map_target (hTarget l ⟨le_rfl,hlr⟩))
    rw [e.right_inv (hTarget l ⟨le_rfl,hlr⟩),← congrFun he (L.curve l)]
    exact L.over l ⟨hl,le_rfl⟩
  have hg : ContinuousOn g (Icc l r) :=
    e.continuousOn_invFun.comp hc.continuousOn hTarget
  refine ⟨fun t => if t≤l then L.curve t else g t,?_,?_,?_⟩
  · apply ContinuousOn.if
    · intro t ht
      have ht' : t=l := by
        have h : t∈frontier (Iic l) := ht.2
        rwa [frontier_Iic,mem_singleton_iff] at h
      subst t
      exact hmatch
    · apply L.continuousCurve.mono
      intro t ht
      refine ⟨ht.1.1,?_⟩
      have h : t∈closure (Iic l) := ht.2
      simpa only [isClosed_Iic.closure_eq] using h
    · apply hg.mono
      intro t ht
      refine ⟨?_,ht.1.2⟩
      have h : t∈closure (Ioi l) := by simpa only [mem_setOf_eq,not_le] using ht.2
      simpa only [closure_Ioi] using h
  · simp [hl,L.initial]
  · intro t ht
    by_cases h : t≤l
    · simp [h,L.over t ⟨ht.1,h⟩]
    · simp only [if_neg h]
      rw [he]
      exact e.right_inv (hTarget t ⟨le_of_not_ge h,ht.2⟩)

/-- A compact bound on all actual partial path lifts suffices
for complete lifting. Proof: the closure of the endpoint graph
is compact. At the supremum of the liftable times take an actual
limit point of that graph, use its inverse chart and extend any
sufficiently close existing partial lift. Thus no infinitely
many chart switches can cause loss of a path at finite time. -/
theorem actualBoundedPartialLiftComplete (hf : IsLocalHomeomorph f)
    (hc : Continuous c) (ha : f a=c 0)
    (K : Set E) (hK : IsCompact K)
    (hBound : ∀ T∈Icc (0:ℝ) 1,∀ L : BoundedPartialLift f c a T,L.curve T∈K) :
    Nonempty (BoundedPartialLift f c a 1) := by
  classical
  let S : Set ℝ := {T | T∈Icc 0 1 ∧ Nonempty (BoundedPartialLift f c a T)}
  have hS0 : (0:ℝ)∈S := by
    refine ⟨⟨le_rfl,zero_le_one⟩,⟨⟨fun _ => a,continuous_const.continuousOn,rfl,?_⟩⟩⟩
    intro t ht
    have he : t=0 := le_antisymm ht.2 ht.1
    rwa [he]
  have hSNE : S.Nonempty := ⟨0,hS0⟩
  have hSbdd : BddAbove S := ⟨1,fun t ht => ht.1.2⟩
  let b := sSup S
  have hb0 : 0≤b := le_csSup hSbdd hS0
  have hb1 : b≤1 := csSup_le hSNE (fun t ht => ht.1.2)
  have hbcl : b∈closure S := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    have hlt : b-ε<sSup S := by change b-ε<b;linarith
    obtain ⟨t,ht,hlt'⟩ := exists_lt_of_lt_csSup hSNE hlt
    have htb : t≤b := le_csSup hSbdd ht
    refine ⟨t,ht,?_⟩
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr htb)]
    linarith
  let B : Set (ℝ×E) := {p | p.1∈Icc 0 1 ∧ ∃ L : BoundedPartialLift f c a p.1,L.curve p.1=p.2}
  have hBsub : B⊆Icc (0:ℝ) 1 ×ˢ K := by
    rintro p ⟨hp,L,hL⟩
    exact ⟨hp,hL ▸ hBound p.1 hp L⟩
  have hbox : IsCompact (Icc (0:ℝ) 1 ×ˢ K) := isCompact_Icc.prod hK
  have hBc : IsCompact (closure B) :=
    hbox.of_isClosed_subset isClosed_closure (closure_minimal hBsub hbox.isClosed)
  have hSimage : S=Prod.fst '' B := by
    ext t
    constructor
    · rintro ⟨ht,⟨L⟩⟩
      exact ⟨(t,L.curve t),⟨ht,L,rfl⟩,rfl⟩
    · rintro ⟨p,⟨hp,L,hL⟩,rfl⟩
      exact ⟨hp,⟨L⟩⟩
  have himageClosed : IsClosed (Prod.fst '' closure B) := (hBc.image continuous_fst).isClosed
  have hBPoint : b∈Prod.fst '' closure B :=
    (closure_minimal (by rw [hSimage];exact image_mono subset_closure) himageClosed) hbcl
  obtain ⟨p,hp,hp₁⟩ := hBPoint
  let v := p.2
  have hpEq : p=(b,v) := Prod.ext hp₁ rfl
  have hRelation : closure B⊆{p : ℝ×E | f p.2=c p.1} := by
    apply closure_minimal
    · rintro p ⟨hp,L,hL⟩
      change f p.2 = c p.1
      rw [←hL]
      exact L.over p.1 ⟨hp.1,le_rfl⟩
    · exact isClosed_eq (hf.continuous.comp continuous_snd) (hc.comp continuous_fst)
  have hv : f v=c b := by
    have hh := hRelation hp
    rwa [hpEq] at hh
  obtain ⟨e,hve,he⟩ := hf v
  have hcb : c b∈e.target := by rw [←hv,he];exact e.map_source hve
  obtain ⟨δ,hδ,hδBall⟩ := Metric.mem_nhds_iff.mp
    ((e.open_target.preimage hc).mem_nhds hcb)
  let W : Set (ℝ×E) := Metric.ball b (δ/2) ×ˢ e.source
  have hW : IsOpen W := Metric.isOpen_ball.prod e.open_source
  have hpW : p∈W := by rw [hpEq];exact ⟨Metric.mem_ball_self (by positivity),hve⟩
  obtain ⟨q,hq⟩ := mem_closure_iff_nhds.mp hp W (hW.mem_nhds hpW)
  have hqB : q∈B := hq.2
  have hqW : q∈W := hq.1
  obtain ⟨hqt,L,hqL⟩ := hqB
  have hqS : q.1∈S := ⟨hqt,⟨L⟩⟩
  have hqb : q.1≤b := le_csSup hSbdd hqS
  have hqδ : dist q.1 b<δ/2 := hqW.1
  let r := min 1 (b+δ/2)
  have hbr : b≤r := le_min hb1 (by linarith)
  have hqr : q.1≤r := hqb.trans hbr
  have hTarget (t : ℝ) (ht : t∈Icc q.1 r) : c t∈e.target := by
    apply hδBall
    rw [Metric.mem_ball,Real.dist_eq]
    rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hqb)] at hqδ
    have htr : t≤b+δ/2 := ht.2.trans (min_le_right _ _)
    exact abs_lt.mpr ⟨by linarith [ht.1],by linarith⟩
  have hqSource : L.curve q.1∈e.source := by rw [hqL];exact hqW.2
  let M := actualPartialLiftAppend f c a q.1 r hqt.1 hqr L e he hqSource hc hTarget
  have hrS : r∈S := ⟨⟨hb0.trans hbr,min_le_left _ _⟩,⟨M⟩⟩
  have hrb : r≤b := le_csSup hSbdd hrS
  have hb : b=1 := by
    by_contra h
    have hlt : b<1 := lt_of_le_of_ne hb1 h
    have hbR : b<r := lt_min hlt (by linarith)
    exact (not_lt_of_ge hrb) hbR
  have hr : r=1 := by dsimp [r];rw [hb,min_eq_left];linarith
  rw [hr] at hrS
  exact hrS.2

/-- A genuine full lift is continuous on the unit interval. The
clamped extension allows global continuous parameter families and
the standard compact interval Lebesgue-number argument. -/
def actualClampedLift (L : BoundedPartialLift f c a 1) : ℝ→E :=
  fun t => L.curve (max 0 (min t 1))

omit [T2Space E] [TopologicalSpace X] [T2Space X] in
theorem actualClampedLiftContinuous (L : BoundedPartialLift f c a 1) :
    Continuous (actualClampedLift f c a L) := by
  apply ContinuousOn.comp_continuous L.continuousCurve (continuous_const.max (continuous_id.min continuous_const))
  intro t
  exact ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩

omit [T2Space E] [TopologicalSpace X] [T2Space X] in
theorem actualClampedLiftEq (L : BoundedPartialLift f c a 1)
    (t : ℝ) (ht : t∈Icc 0 1) :
    actualClampedLift f c a L t=L.curve t := by
  unfold actualClampedLift
  rw [min_eq_left ht.2,max_eq_right ht.1]

end Lift
end
end HomogeneousRanders
