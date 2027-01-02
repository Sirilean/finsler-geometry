import HomogeneousRanders.Geometry
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.NormedSpace.Connected
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Ordinary topology of the coordinate sphere

The two actual punctured coordinate spheres admit explicit stereographic
homeomorphisms to the real coordinate vector space. Their intersection is
identified with the complement of zero. All definitions use the original
round dot product, not the ambient Pi supremum norm.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Topology
open scoped BigOperators ContinuousMap

abbrev RoundSphereType (n : ℕ) := {x : Vec (Fin (n+1)) // OnSphere x}

def sphereNorthOpen (n : ℕ) : Set (RoundSphereType n) :=
  {x | x.val 0 ≠ 1}

def sphereSouthOpen (n : ℕ) : Set (RoundSphereType n) :=
  {x | x.val 0 ≠ -1}

def stereoTail {n : ℕ} (x : Vec (Fin (n+1))) : Vec (Fin n) :=
  fun j => x j.succ

theorem stereoSplit {n : ℕ} (x : Vec (Fin (n+1))) :
    dot x x = x 0 * x 0 + dot (stereoTail x) (stereoTail x) := by
  simp [dot, stereoTail, Fin.sum_univ_succ]

theorem stereoDotNonneg {n : ℕ} (u : Vec (Fin n)) :
    0 ≤ dot u u := by
  unfold dot
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (u i))

theorem stereoDotZero {n : ℕ} (u : Vec (Fin n)) (h : dot u u = 0) :
    u = 0 := by
  funext i
  have hle : u i * u i ≤ dot u u := by
    unfold dot
    exact Finset.single_le_sum (fun j _ => mul_self_nonneg (u j)) (Finset.mem_univ i)
  change u i = 0
  have hz : u i * u i = 0 := le_antisymm (by rwa [h] at hle) (mul_self_nonneg _)
  exact (mul_eq_zero.mp hz).elim id id

theorem stereoDotScale {n : ℕ} (a : ℝ) (u : Vec (Fin n)) :
    dot (a • u) (a • u) = a^2 * dot u u := by
  simp only [dot,Pi.smul_apply,smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

def stereoNorthCoord {n : ℕ} (x : Vec (Fin (n+1))) : Vec (Fin n) :=
  (1-x 0)⁻¹ • stereoTail x

def stereoNorthInv {n : ℕ} (u : Vec (Fin n)) : Vec (Fin (n+1)) :=
  Fin.cons ((dot u u-1)/(dot u u+1)) ((2/(dot u u+1)) • u)

theorem stereoNorthInvHead {n : ℕ} (u : Vec (Fin n)) :
    stereoNorthInv u 0 = (dot u u-1)/(dot u u+1) := by
  simp [stereoNorthInv]

theorem stereoNorthInvTail {n : ℕ} (u : Vec (Fin n)) :
    stereoTail (stereoNorthInv u) = (2/(dot u u+1)) • u := by
  funext j
  simp [stereoTail,stereoNorthInv]

theorem stereoNorthInvUnit {n : ℕ} (u : Vec (Fin n)) :
    OnSphere (stereoNorthInv u) := by
  have hq : dot u u+1 ≠ 0 := by
    linarith [stereoDotNonneg u]
  unfold OnSphere
  rw [stereoSplit, stereoNorthInvHead, stereoNorthInvTail, stereoDotScale]
  field_simp [hq]
  ring

theorem stereoNorthInvNotNorth {n : ℕ} (u : Vec (Fin n)) :
    stereoNorthInv u 0 ≠ 1 := by
  have hq : dot u u+1 ≠ 0 := by
    linarith [stereoDotNonneg u]
  rw [stereoNorthInvHead]
  intro h
  have hz := (div_eq_iff hq).mp h
  linarith

theorem stereoNorthInvNotSouth {n : ℕ} (u : Vec (Fin n)) :
    stereoNorthInv u 0 ≠ -1 ↔ u ≠ 0 := by
  have hq : dot u u+1 ≠ 0 := by
    linarith [stereoDotNonneg u]
  rw [stereoNorthInvHead]
  constructor
  · intro h hu
    subst u
    exact h (by norm_num [dot])
  · intro hu h
    have hz := (div_eq_iff hq).mp h
    apply hu
    apply stereoDotZero
    linarith

theorem stereoNorthCoordInv {n : ℕ} (u : Vec (Fin n)) :
    stereoNorthCoord (stereoNorthInv u) = u := by
  have hq : dot u u+1 ≠ 0 := by
    linarith [stereoDotNonneg u]
  have hd : 1-(dot u u-1)/(dot u u+1) = 2/(dot u u+1) := by
    field_simp [hq]; ring
  have he : (2:ℝ)/(dot u u+1) ≠ 0 := div_ne_zero (by norm_num) hq
  rw [stereoNorthCoord, stereoNorthInvHead, stereoNorthInvTail,hd,smul_smul,
    inv_mul_cancel₀ he,one_smul]

theorem stereoNorthCoordDot {n : ℕ} (x : Vec (Fin (n+1)))
    (hx : OnSphere x) (hn : x 0 ≠ 1) :
    dot (stereoNorthCoord x) (stereoNorthCoord x)+1 = 2/(1-x 0) := by
  have hd : 1-x 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
  have hs := stereoSplit x
  rw [show dot x x=1 from hx] at hs
  unfold stereoNorthCoord
  rw [stereoDotScale]
  field_simp [hd]
  nlinarith

theorem stereoNorthInvCoord {n : ℕ} (x : Vec (Fin (n+1)))
    (hx : OnSphere x) (hn : x 0 ≠ 1) :
    stereoNorthInv (stereoNorthCoord x) = x := by
  have hd : 1-x 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
  have hnorm := stereoNorthCoordDot x hx hn
  have hhead : (dot (stereoNorthCoord x) (stereoNorthCoord x)-1) /
      (dot (stereoNorthCoord x) (stereoNorthCoord x)+1) = x 0 := by
    rw [show dot (stereoNorthCoord x) (stereoNorthCoord x)-1 =
      (dot (stereoNorthCoord x) (stereoNorthCoord x)+1)-2 by ring,hnorm]
    field_simp [hd]; ring
  have hscalar : 2/(dot (stereoNorthCoord x) (stereoNorthCoord x)+1) =
      1-x 0 := by
    rw [hnorm]
    field_simp [hd]
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa only [stereoNorthInvHead] using hhead
  · have ht := congrFun (stereoNorthInvTail (stereoNorthCoord x)) i
    change stereoNorthInv (stereoNorthCoord x) i.succ = x i.succ
    rw [show stereoNorthInv (stereoNorthCoord x) i.succ =
      ((2/(dot (stereoNorthCoord x) (stereoNorthCoord x)+1)) •
        stereoNorthCoord x) i from ht, hscalar]
    simp only [stereoNorthCoord,stereoTail,Pi.smul_apply,smul_eq_mul]
    field_simp [hd]

theorem sphereNorthOpen_isOpen (n : ℕ) : IsOpen (sphereNorthOpen n) := by
  change IsOpen ((fun x : RoundSphereType n => x.val 0) ⁻¹' ({1} : Set ℝ)ᶜ)
  exact isOpen_compl_singleton.preimage ((continuous_apply 0).comp continuous_subtype_val)

theorem sphereSouthOpen_isOpen (n : ℕ) : IsOpen (sphereSouthOpen n) := by
  change IsOpen ((fun x : RoundSphereType n => x.val 0) ⁻¹' ({-1} : Set ℝ)ᶜ)
  exact isOpen_compl_singleton.preimage ((continuous_apply 0).comp continuous_subtype_val)

theorem spherePoleCover (n : ℕ) : sphereNorthOpen n ∪ sphereSouthOpen n = univ := by
  ext x
  simp only [sphereNorthOpen,sphereSouthOpen,mem_union,mem_setOf_eq,mem_univ,iff_true]
  by_cases h : x.val 0=1
  · right
    rw [h]
    norm_num
  · exact Or.inl h

def sphereNorthHomeo (n : ℕ) : sphereNorthOpen n ≃ₜ Vec (Fin n) where
  toFun x := stereoNorthCoord x.val.val
  invFun u := ⟨⟨stereoNorthInv u,stereoNorthInvUnit u⟩,stereoNorthInvNotNorth u⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    exact stereoNorthInvCoord x.val.val x.val.property x.property
  right_inv u := stereoNorthCoordInv u
  continuous_toFun := by
    apply continuous_pi
    intro i
    change Continuous (fun x : sphereNorthOpen n => (1-x.val.val 0)⁻¹ * x.val.val i.succ)
    have he (j : Fin (n+1)) : Continuous (fun x : sphereNorthOpen n => x.val.val j) :=
      (continuous_apply j).comp (continuous_subtype_val.comp continuous_subtype_val)
    apply (Continuous.inv₀ (continuous_const.sub (he 0)) ?_).mul (he i.succ)
    intro x
    exact sub_ne_zero.mpr (Ne.symm x.property)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [stereoNorthInvHead]
      exact (show Continuous fun u : Vec (Fin n) => dot u u-1 by unfold dot; fun_prop).div
        (show Continuous fun u : Vec (Fin n) => dot u u+1 by unfold dot; fun_prop)
        (fun u => by linarith [stereoDotNonneg u])
    · simp only [stereoNorthInv,Fin.cons_succ,Pi.smul_apply,smul_eq_mul]
      exact (continuous_const.div
        (show Continuous fun u : Vec (Fin n) => dot u u+1 by unfold dot; fun_prop)
        (fun u => by linarith [stereoDotNonneg u])).mul (by fun_prop)

theorem stereoNegUnit {n : ℕ} (x : RoundSphereType n) : OnSphere (-x.val) := by
  unfold OnSphere
  have hx : dot x.val x.val=1 := x.property
  simpa only [dot,Pi.neg_apply,neg_mul_neg] using hx

def sphereSouthToNorth (n : ℕ) : sphereSouthOpen n ≃ₜ sphereNorthOpen n where
  toFun x := ⟨⟨-x.val.val,stereoNegUnit x.val⟩,by
    change -x.val.val 0 ≠ 1
    intro h
    exact x.property (by linarith)⟩
  invFun x := ⟨⟨-x.val.val,stereoNegUnit x.val⟩,by
    change -x.val.val 0 ≠ -1
    intro h
    exact x.property (by linarith)⟩
  left_inv x := by apply Subtype.ext; apply Subtype.ext; exact neg_neg x.val.val
  right_inv x := by apply Subtype.ext; apply Subtype.ext; exact neg_neg x.val.val
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_subtype_val).neg
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_subtype_val).neg

def sphereSouthHomeo (n : ℕ) : sphereSouthOpen n ≃ₜ Vec (Fin n) :=
  (sphereSouthToNorth n).trans (sphereNorthHomeo n)

theorem sphereNorthContractible (n : ℕ) : ContractibleSpace (sphereNorthOpen n) :=
  (sphereNorthHomeo n).contractibleSpace

theorem sphereSouthContractible (n : ℕ) : ContractibleSpace (sphereSouthOpen n) :=
  (sphereSouthHomeo n).contractibleSpace

theorem spherePoleIntersectionImage (n : ℕ) :
    (fun u : Vec (Fin n) => ((sphereNorthHomeo n).symm u).val) ''
      ({0}ᶜ : Set (Vec (Fin n))) = sphereNorthOpen n ∩ sphereSouthOpen n := by
  apply Set.Subset.antisymm
  · rintro x ⟨u,hu,rfl⟩
    refine ⟨((sphereNorthHomeo n).symm u).property,?_⟩
    exact (stereoNorthInvNotSouth u).2 (by simpa using hu)
  · intro x hx
    let z : sphereNorthOpen n := ⟨x,hx.1⟩
    let u := sphereNorthHomeo n z
    have hz : (sphereNorthHomeo n).symm u = z :=
      (sphereNorthHomeo n).symm_apply_apply z
    refine ⟨u,?_,congrArg Subtype.val hz⟩
    have h : stereoNorthInv u 0 ≠ -1 := by
      change (((sphereNorthHomeo n).symm u).val.val 0) ≠ -1
      rw [hz]
      exact hx.2
    simpa using (stereoNorthInvNotSouth u).1 h

theorem spherePoleIntersectionPathConnected (n : ℕ) (hn : 2 ≤ n) :
    IsPathConnected (sphereNorthOpen n ∩ sphereSouthOpen n) := by
  have hr : 1 < Module.rank ℝ (Vec (Fin n)) := by
    apply Module.lt_rank_of_lt_finrank
    rw [Module.finrank_fin_fun]
    omega
  have hp := isPathConnected_compl_singleton_of_one_lt_rank hr (0 : Vec (Fin n))
  rw [←spherePoleIntersectionImage n]
  exact hp.image (continuous_subtype_val.comp (sphereNorthHomeo n).symm.continuous)

theorem sphereCoordinatePathConnected (n : ℕ) (hn : 2 ≤ n) :
    PathConnectedSpace (RoundSphereType n) := by
  letI := sphereNorthContractible n
  letI := sphereSouthContractible n
  have hU : IsPathConnected (sphereNorthOpen n) :=
    isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  have hV : IsPathConnected (sphereSouthOpen n) :=
    isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  have hI := spherePoleIntersectionPathConnected n hn
  rw [pathConnectedSpace_iff_univ,←spherePoleCover n]
  exact hU.union hV (show (_ ∩ _ : Set _).Nonempty from hI.imp (fun _ h => h.1))


section TwoOpenSets

open unitInterval

variable {X : Type*} [TopologicalSpace X]

/-- Actual affine reparametrization of the indicated restriction of a path. -/
def topologicalSubpath {x y : X} (p : Path x y) (a b : ℝ) :
    Path (p.extend a) (p.extend b) where
  toFun t := p.extend (a+(b-a)*(t : ℝ))
  continuous_toFun := p.continuous_extend.comp (by fun_prop)
  source' := by simp
  target' := by
    change p.extend (a+(b-a)*1) = p.extend b
    congr 1
    ring

theorem topologicalSubpathMidpoint {x y : X} (p : Path x y) (a b : ℝ) :
    (topologicalSubpath p a ((a+b)/2)).trans
      (topologicalSubpath p ((a+b)/2) b) = topologicalSubpath p a b := by
  ext t
  rw [Path.trans_apply]
  split_ifs
  · change p.extend (a+((a+b)/2-a)*(2*(t:ℝ))) =
      p.extend (a+(b-a)*(t:ℝ))
    congr 1
    ring
  · change p.extend ((a+b)/2+(b-(a+b)/2)*(2*(t:ℝ)-1)) =
      p.extend (a+(b-a)*(t:ℝ))
    congr 1
    ring

theorem topologicalSubpathWhole {x y : X} (p : Path x y) :
    (topologicalSubpath p 0 1).cast p.extend_zero.symm p.extend_one.symm = p := by
  ext t
  change p.extend (0+(1-0)*(t:ℝ)) = p t
  simpa only [sub_zero,one_mul,zero_add] using p.extend_extends' t

/-- A path lying in an actual subspace is a genuine path in that subtype. -/
def topologicalRestrictPath {S : Set X} {x y : X} (p : Path x y)
    (hx : x∈S) (hy : y∈S) (hp : ∀ t, p t∈S) :
    Path (⟨x,hx⟩ : S) ⟨y,hy⟩ where
  toFun t := ⟨p t,hp t⟩
  continuous_toFun := p.continuous.subtype_mk _
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

theorem topologicalPathsHomotopicIn (S : Set X) [SimplyConnectedSpace S]
    {x y : X} (p q : Path x y) (hp : ∀ t,p t∈S) (hq : ∀ t,q t∈S) :
    p.Homotopic q := by
  let pS := topologicalRestrictPath p (p.source ▸ hp 0) (p.target ▸ hp 1) hp
  let qS := topologicalRestrictPath q (q.source ▸ hq 0) (q.target ▸ hq 1) hq
  have h : pS.Homotopic qS := SimplyConnectedSpace.paths_homotopic pS qS
  let f : C(S,X) := ⟨Subtype.val,continuous_subtype_val⟩
  have hm := h.map f
  have he₁ : pS.map f.continuous = p := by ext t; rfl
  have he₂ : qS.map f.continuous = q := by ext t; rfl
  rwa [he₁,he₂] at hm

theorem topologicalConcatMem {S : Set X} {a b c : X} (p : Path a b)
    (q : Path b c) (hp : ∀ t,p t∈S) (hq : ∀ t,q t∈S) :
    ∀ t,(p.trans q) t∈S := by
  intro t
  rw [Path.trans_apply]
  split_ifs
  · exact hp _
  · exact hq _

theorem topologicalAnchorTransport {z a b c d : X}
    (P : ∀ x : X, Path z x) (p : Path a b) (ha : c=a) (hb : d=b)
    (h : ((P a).trans p).Homotopic (P b)) :
    ((P c).trans (p.cast ha hb)).Homotopic (P d) := by
  subst c
  subst d
  exact h

theorem topologicalAnchorCancel {z x y : X} (p : Path x y) (A : Path z x)
    (B : Path z y) (h : (A.trans p).Homotopic B) :
    p.Homotopic (A.symm.trans B) := by
  have h₀ : p.Homotopic ((Path.refl x).trans p) :=
    ⟨(Path.Homotopy.reflTrans p).symm⟩
  have h₁ : ((Path.refl x).trans p).Homotopic ((A.symm.trans A).trans p) :=
    (show (Path.refl x).Homotopic (A.symm.trans A) from
      ⟨Path.Homotopy.reflSymmTrans A⟩).hcomp (Path.Homotopic.refl p)
  have h₂ : ((A.symm.trans A).trans p).Homotopic (A.symm.trans (A.trans p)) :=
    ⟨Path.Homotopy.transAssoc A.symm A p⟩
  exact h₀.trans (h₁.trans (h₂.trans ((Path.Homotopic.refl A.symm).hcomp h)))

/-- The two-set form of the elementary gluing argument. A common anchor
is chosen in the intersection, and the anchor paths into each point stay
in every patch containing that point. A Lebesgue number for the actual
path preimages supplies finite subdivision; each small subpath is
contracted with the anchor paths in its one actual patch. -/
theorem topologicalTwoOpenSimplyConnected (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U∪V=univ)
    (hUs : SimplyConnectedSpace U) (hVs : SimplyConnectedSpace V)
    (hI : IsPathConnected (U∩V)) :
    SimplyConnectedSpace X := by
  classical
  letI : SimplyConnectedSpace U := hUs
  letI : SimplyConnectedSpace V := hVs
  have hUp : IsPathConnected U :=
    isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  have hVp : IsPathConnected V :=
    isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  obtain ⟨z,hz⟩ : (U ∩ V).Nonempty := hI.imp (fun _ h => h.1)
  have hmem : ∀ x : X, x∈U ∨ x∈V := by
    intro x
    have hx : x∈U∪V := by rw [hcover]; trivial
    exact hx
  have hchoose : ∀ x : X, ∃ p : Path z x,
      (x∈U → ∀ t,p t∈U) ∧ (x∈V → ∀ t,p t∈V) := by
    intro x
    by_cases hxU : x∈U
    · by_cases hxV : x∈V
      · let J := hI.joinedIn z hz x ⟨hxU,hxV⟩
        exact ⟨J.somePath,fun _ t => (J.somePath_mem t).1,
          fun _ t => (J.somePath_mem t).2⟩
      · let J := hUp.joinedIn z hz.1 x hxU
        exact ⟨J.somePath,fun _ => J.somePath_mem,fun h => (hxV h).elim⟩
    · have hxV := (hmem x).resolve_left hxU
      let J := hVp.joinedIn z hz.2 x hxV
      exact ⟨J.somePath,fun h => (hxU h).elim,fun _ => J.somePath_mem⟩
  choose P hP using hchoose
  have hpiece : ∀ {a b : X} (p : Path a b),
      ((∀ t,p t∈U) ∨ (∀ t,p t∈V)) →
      ((P a).trans p).Homotopic (P b) := by
    intro a b p hp
    rcases hp with hp|hp
    · have ha : a∈U := p.source ▸ hp 0
      have hb : b∈U := p.target ▸ hp 1
      exact topologicalPathsHomotopicIn U _ _
        (topologicalConcatMem _ _ ((hP a).1 ha) hp) ((hP b).1 hb)
    · have ha : a∈V := p.source ▸ hp 0
      have hb : b∈V := p.target ▸ hp 1
      exact topologicalPathsHomotopicIn V _ _
        (topologicalConcatMem _ _ ((hP a).2 ha) hp) ((hP b).2 hb)
  have hglobal : ∀ {x y : X} (p : Path x y),
      ((P x).trans p).Homotopic (P y) := by
    intro x y p
    let C : Bool → Set ℝ := fun i => p.extend ⁻¹' (if i then U else V)
    have hCo : ∀ i : Bool, IsOpen (C i) := by
      intro i
      cases i
      · simpa [C] using hV.preimage p.continuous_extend
      · simpa [C] using hU.preimage p.continuous_extend
    have hCc : (Set.Icc (0:ℝ) 1) ⊆ ⋃ i, C i := by
      intro t _
      rcases hmem (p.extend t) with h|h
      · exact mem_iUnion.2 ⟨true,by simpa [C] using h⟩
      · exact mem_iUnion.2 ⟨false,by simpa [C] using h⟩
    obtain ⟨δ,hδ,hlebesgue⟩ :=
      lebesgue_number_lemma_of_metric isCompact_Icc hCo hCc
    have hsmall : ∀ (a b : ℝ), a∈Set.Icc (0:ℝ) 1 → b∈Set.Icc (0:ℝ) 1 →
        a≤b → b-a<δ →
        ((P (p.extend a)).trans (topologicalSubpath p a b)).Homotopic (P (p.extend b)) := by
      intro a b ha hb hab hlen
      obtain ⟨i,hi⟩ := hlebesgue a ha
      have hm : ∀ t : I, a+(b-a)*(t:ℝ)∈Metric.ball a δ := by
        intro t
        rw [Metric.mem_ball, Real.dist_eq,add_sub_cancel_left,abs_of_nonneg
          (mul_nonneg (sub_nonneg.mpr hab) t.property.1)]
        nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr t.property.2)]
      apply hpiece
      cases i
      · right
        intro t
        have ht := hi (hm t)
        change p.extend (a+(b-a)*(t:ℝ))∈V
        simpa [C] using ht
      · left
        intro t
        have ht := hi (hm t)
        change p.extend (a+(b-a)*(t:ℝ))∈U
        simpa [C] using ht
    -- The harmless linear bound rather than an exponential one suffices
    -- for induction: half of (k+2) is at most (k+1).
    have hdivide : ∀ (k : ℕ) (a b : ℝ), a∈Set.Icc (0:ℝ) 1 →
        b∈Set.Icc (0:ℝ) 1 → a≤b → b-a<δ*((k:ℝ)+1) →
        ((P (p.extend a)).trans (topologicalSubpath p a b)).Homotopic (P (p.extend b)) := by
      intro k
      induction k with
      | zero =>
          intro a b ha hb hab hlen
          apply hsmall a b ha hb hab
          simpa using hlen
      | succ k ih =>
          intro a b ha hb hab hlen
          let m : ℝ := (a+b)/2
          have ham : a≤m := by dsimp [m]; linarith
          have hmb : m≤b := by dsimp [m]; linarith
          have hm : m∈Set.Icc (0:ℝ) 1 := ⟨ha.1.trans ham,hmb.trans hb.2⟩
          have hkn : 0≤(k:ℝ) := by positivity
          have hkδ : 0≤δ*(k:ℝ) := mul_nonneg hδ.le hkn
          have hlen₁ : m-a<δ*((k:ℝ)+1) := by
            push_cast at hlen
            dsimp [m]
            nlinarith
          have hlen₂ : b-m<δ*((k:ℝ)+1) := by
            push_cast at hlen
            dsimp [m]
            nlinarith
          have h₁ := ih a m ha hm ham hlen₁
          have h₂ := ih m b hm hb hmb hlen₂
          have hassoc :
            ((P (p.extend a)).trans ((topologicalSubpath p a m).trans
              (topologicalSubpath p m b))).Homotopic
                (((P (p.extend a)).trans (topologicalSubpath p a m)).trans
                  (topologicalSubpath p m b)) :=
            ⟨(Path.Homotopy.transAssoc _ _ _).symm⟩
          have hwhole := hassoc.trans
            ((h₁.hcomp (Path.Homotopic.refl (topologicalSubpath p m b))).trans h₂)
          rw [show (topologicalSubpath p a m).trans (topologicalSubpath p m b) =
              topologicalSubpath p a b from topologicalSubpathMidpoint p a b] at hwhole
          exact hwhole
    obtain ⟨k,hk⟩ := exists_nat_gt (1/δ)
    have hlen : (1:ℝ)-0<δ*((k:ℝ)+1) := by
      have ht : (1:ℝ)<(k:ℝ)*δ := (div_lt_iff₀ hδ).mp hk
      nlinarith
    have H := hdivide k 0 1 (by norm_num) (by norm_num) (by norm_num) hlen
    have H' := topologicalAnchorTransport P (topologicalSubpath p 0 1)
      p.extend_zero.symm p.extend_one.symm H
    rwa [topologicalSubpathWhole] at H'
  apply simply_connected_iff_paths_homotopic'.mpr
  constructor
  · rw [pathConnectedSpace_iff_univ, ←hcover]
    exact hUp.union hVp (show (_ ∩ _ : Set _).Nonempty from hI.imp (fun _ h => h.1))
  · intro x y p q
    exact (topologicalAnchorCancel p (P x) (P y) (hglobal p)).trans
      (topologicalAnchorCancel q (P x) (P y) (hglobal q)).symm

end TwoOpenSets

/-- The original coordinate sphere of dimension at least two is simply
connected. No covering-space or geodesic hypothesis enters the proof. -/
theorem sphereCoordinateSimplyConnected (n : ℕ) (hn : 2≤n) :
    SimplyConnectedSpace {x : Vec (Fin (n+1)) // OnSphere x} := by
  exact topologicalTwoOpenSimplyConnected (sphereNorthOpen n) (sphereSouthOpen n)
    (sphereNorthOpen_isOpen n) (sphereSouthOpen_isOpen n) (spherePoleCover n)
    (by letI := sphereNorthContractible n; infer_instance)
    (by letI := sphereSouthContractible n; infer_instance)
    (spherePoleIntersectionPathConnected n hn)

end
end HomogeneousRanders
