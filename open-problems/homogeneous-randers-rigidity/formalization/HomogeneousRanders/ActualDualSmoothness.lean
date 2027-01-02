import HomogeneousRanders.IntrinsicGradientInjective

/-!
# Smoothness of the actual dual support off the zero section

The global inverse is chosen only from the previously proved primal
Legendre maximizer, and local smooth inverse regularity is transferred
by injectivity. The support equals F of this actual inverse. Hence
smoothness is proved on the original tangent space, including the
mixed quaternionic profile's nonzero momentum points.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

theorem intrinsicCovectorPairingUnique {ι : Type*} [Fintype ι]
    {x : Vec ι} (a b : tangentSubmodule x)
    (h : ∀ u : tangentSubmodule x, dot a.val u.val=dot b.val u.val) :
    a=b := by
  have he := h (a-b)
  have hzero : dot (a.val-b.val) (a.val-b.val)=0 := by
    rw [dotSubLeft]
    exact sub_eq_zero.mpr he
  exact Subtype.ext (sub_eq_zero.mp (roundDotSelfZero _ hzero))

theorem actualIntrinsicLegendreSurjectiveSlit {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x : Vec ι) (hx : OnSphere x)
    (p : tangentSubmodule x) (hp : p.val≠0) :
    ∃ z : tangentSubmodule x, z.val≠0 ∧
      F.F x z.val=support F.F x p.val ∧ intrinsicGradient F x hx z=p := by
  obtain ⟨z,hz,hzn,hF,hgrad⟩ := actualEnergyLegendre F x p.val hx p.property hp
  let y : tangentSubmodule x := ⟨z,hz⟩
  refine ⟨y,hzn,hF,intrinsicCovectorPairingUnique _ _ ?_⟩
  intro u
  rw [intrinsicGradientPairing F x hx y u]
  exact hgrad u.val u.property

def actualIntrinsicInverse {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x : Vec ι) (hx : OnSphere x)
    (p : tangentSubmodule x) : tangentSubmodule x :=
  if h : p.val≠0 then Classical.choose (actualIntrinsicLegendreSurjectiveSlit F x hx p h)
  else 0

theorem actualIntrinsicInverseSpec {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x : Vec ι) (hx : OnSphere x)
    (p : tangentSubmodule x) (hp : p.val≠0) :
    (actualIntrinsicInverse F x hx p).val≠0 ∧
    F.F x (actualIntrinsicInverse F x hx p).val=support F.F x p.val ∧
    intrinsicGradient F x hx (actualIntrinsicInverse F x hx p)=p := by
  unfold actualIntrinsicInverse
  rw [dif_pos hp]
  exact Classical.choose_spec (actualIntrinsicLegendreSurjectiveSlit F x hx p hp)

/-- The chosen actual inverse is smooth near every nonzero covector
because it agrees with the local inverse on a full neighborhood. -/
theorem actualIntrinsicInverseSmooth {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x : Vec ι) (hx : OnSphere x)
    (p : tangentSubmodule x) (hp : p.val≠0) :
    ContDiffAt ℝ ∞ (actualIntrinsicInverse F x hx) p := by
  let z := actualIntrinsicInverse F x hx p
  have hs := actualIntrinsicInverseSpec F x hx p hp
  obtain ⟨g,hgs,hg0,hgi⟩ := actualIntrinsicLocalInverse F x hx z hs.1
  have hgp : g p=z := by rw [←hs.2.2]; exact hg0
  have hgs' : ContDiffAt ℝ ∞ g p := by simpa only [z,hs.2.2] using hgs
  have hgI : ∀ᶠ q in nhds p, intrinsicGradient F x hx (g q)=q := by
    simpa only [z,hs.2.2] using hgi
  have hpn : p≠0 := fun he => hp (congrArg Subtype.val he)
  have hnq : ∀ᶠ q in nhds p, q≠0 :=
    isOpen_compl_singleton.mem_nhds hpn
  have hzn : z≠0 := fun he => hs.1 (congrArg Subtype.val he)
  have hgn : ∀ᶠ q in nhds p, g q≠0 :=
    hgs'.continuousAt.eventually
      (isOpen_compl_singleton.mem_nhds (by rw [hgp]; exact hzn))
  have he : g =ᶠ[nhds p] actualIntrinsicInverse F x hx := by
    filter_upwards [hgI,hnq,hgn] with q hqI hq hqg
    have hqv : q.val≠0 := fun h => hq (Subtype.ext h)
    have hqgv : (g q).val≠0 := fun h => hqg (Subtype.ext h)
    have hSpec := actualIntrinsicInverseSpec F x hx q hqv
    exact intrinsicGradientInjectiveSlit F x hx (g q) (actualIntrinsicInverse F x hx q)
      hqgv hSpec.1 (hqI.trans hSpec.2.2.symm)
  exact hgs'.congr_of_eventuallyEq he.symm

theorem actualTangentSupportSmooth {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x : Vec ι) (hx : OnSphere x)
    (p : tangentSubmodule x) (hp : p.val≠0) :
    ContDiffAt ℝ ∞ (fun q : tangentSubmodule x => support F.F x q.val) p := by
  let z := actualIntrinsicInverse F x hx p
  have hs := actualIntrinsicInverseSpec F x hx p hp
  have hInv := actualIntrinsicInverseSmooth F x hx p hp
  have hF := F.smoothSlit.contDiffAt
    (slitAmbientOpen.mem_nhds (tangentSlitMember x z.val hx z.property hs.1))
  have hmap : ContDiffAt ℝ ∞
      (fun q : tangentSubmodule x => (x,(actualIntrinsicInverse F x hx q).val)) p := by
    exact contDiffAt_const.prodMk ((tangentInclusionCLM x).contDiff.contDiffAt.comp p hInv)
  have hd := hF.comp p hmap
  have hpne : p≠0 := fun he => hp (congrArg Subtype.val he)
  have he : (fun q : tangentSubmodule x => F.F x (actualIntrinsicInverse F x hx q).val)
      =ᶠ[nhds p] (fun q => support F.F x q.val) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hpne] with q hq
    exact (actualIntrinsicInverseSpec F x hx q (fun h => hq (Subtype.ext h))).2.1
  exact hd.congr_of_eventuallyEq he.symm

/-- Ambient projection leaves the actual support unchanged because
each vector in the support set is tangent to the original sphere. -/
theorem supportProjectionActual {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x p : Vec ι) (hx : OnSphere x) :
    support F.F x (tangentProjection x p)=support F.F x p := by
  unfold support
  congr 1
  ext z
  constructor <;> rintro ⟨y,hy,hyF,he⟩ <;> refine ⟨y,hy,hyF,?_⟩
  · rw [normalProjectionPairing x p y hx hy] at he
    exact he
  · rw [normalProjectionPairing x p y hx hy]
    exact he

/-- Smoothness of the actual full ambient support at a nonzero tangent
covector follows from smoothness of the tangent restriction. -/
theorem actualAmbientSupportSmooth {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x p : Vec ι) (hx : OnSphere x)
    (hp : Tangent x p) (hpn : p≠0) :
    ContDiffAt ℝ ∞ (support F.F x) p := by
  let P := (tangentProjectionLinear x hx).toContinuousLinearMap
  have hPp : (P p).val=p := by
    change tangentProjection x p=p
    rw [normalProjectionFormula _ _ hx,show dot x p=0 from hp,zero_smul,sub_zero]
  have hPpn : (P p).val≠0 := by rwa [hPp]
  have hs := actualTangentSupportSmooth F x hx (P p) hPpn
  have hd := hs.comp p P.contDiff.contDiffAt
  have he : (fun q => support F.F x (P q).val)=support F.F x := by
    funext q
    exact supportProjectionActual F x q hx
  rw [←he]
  exact hd

end
end HomogeneousRanders
