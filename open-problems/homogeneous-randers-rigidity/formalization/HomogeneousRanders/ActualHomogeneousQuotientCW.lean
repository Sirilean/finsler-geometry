import HomogeneousRanders.ActualUniversalQuotientSphereIsometry
import HomogeneousRanders.ActualNavigationForwardDistance

/-! Reverse homogeneity in the normalized model. A shorter route
than integrating Lie generators is available: all downstairs
isometries lift and conjugate the finite deck group. The displacement
of one fixed deck element therefore belongs to a finite list.
Its navigation root varies in a closed root locus. Connectedness
then forces the displacement to be constant. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Topology
variable {n : ℕ}

def ActualOrbitSmoothHomogeneous
    (Γ : ActualHomeomorphGroup (RoundSphereType n))
    (F : SphereMetric (Fin (n+1))) : Prop :=
  ∀ q r : ActualSphereQuotient Γ,∃ V : ActualSphereQuotient Γ ≃ₜ ActualSphereQuotient Γ,
    V q=r ∧ ActualOrbitLocalIsometry Γ Γ F F V ∧
      ActualOrbitLocalIsometry Γ Γ F F V.symm

theorem actualHomogeneousQuotientFiniteDisplacements
    (hn : 2≤n) (Γ : ActualHomeomorphGroup (RoundSphereType n))
    (hfin : Γ.carrier.Finite)
    (hfree : ∀ g∈Γ.carrier,g≠Homeomorph.refl (RoundSphereType n) → ∀ x,g x≠x)
    (F : SphereMetric (Fin (n+1))) (hH : ActualOrbitSmoothHomogeneous Γ F)
    (g : RoundSphereType n ≃ₜ RoundSphereType n) (hg : g∈Γ.carrier)
    (x y : RoundSphereType n) :
    ∃ k : Γ.carrier,actualSphereForwardDistance F y (g y)=
      actualSphereForwardDistance F x (k.val x) := by
  obtain ⟨V,hV,hVi,hVi'⟩ := hH (actualOrbitProjection Γ x) (actualOrbitProjection Γ y)
  obtain ⟨U,hUy,hU,hConj,D,hD,hRep⟩ :=
    actualUniversalQuotientSphereIsometry hn Γ Γ hfin hfin hfree hfree F F V hVi hVi' x y hV.symm
  let k := (U.trans g).trans U.symm
  have he : (U.symm.trans k).trans U=g := by
    apply Homeomorph.ext;intro z
    change U (U.symm (g (U (U.symm z))))=g z
    simp
  have hk : k∈Γ.carrier := (hConj k).mpr (by rwa [he])
  refine ⟨⟨k,hk⟩,?_⟩
  have hdist := actualMetricBetweenForwardDistance F F D hD x.val (k x).val x.property (k x).property
  have hrel : U (k x)=g y := by
    change U (U.symm (g (U x)))=g y
    rw [U.apply_symm_apply,hUy]
  rw [←hRep x,←hRep (k x),hUy,hrel] at hdist
  exact hdist

theorem actualNavigationFixedRootClosed
    (A : CWMatrix n) (b t : ℝ)
    (g : RoundSphereType n ≃ₜ RoundSphereType n) :
    IsClosed {x : RoundSphereType n |
      actualNavigationAngle A b x.val (g x).val t=t} := by
  apply isClosed_eq _ continuous_const
  unfold actualNavigationAngle
  apply Real.continuous_arccos.comp
  have hrot : Continuous (fun x : RoundSphereType n=>
      actualNavigationRotation A b (-t) (g x).val) :=
    (actualNavigationRotation A b (-t)).continuous_of_finiteDimensional.comp (continuous_subtype_val.comp g.continuous)
  unfold dot
  exact continuous_finset_sum _ (fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).mul
      ((continuous_apply i).comp hrot))

theorem actualNavigationRootEquality
    (A : CWMatrix n) (b : ℝ) (hA : Skew A) (hb : ConstantLength A b)
    (hb0 : 0≤b) (hb1 : b<1)
    (x y : RoundSphereType n) (s t : ℝ)
    (hs : actualNavigationAngle A b x.val y.val s=s)
    (ht : actualNavigationAngle A b x.val y.val t=t) : s=t := by
  have hmono := actualNavigationRootStrict A b hA hb hb0 hb1 x.val y.val x.property y.property
  apply hmono.injective
  change s-actualNavigationAngle A b x.val y.val s=t-actualNavigationAngle A b x.val y.val t
  rw [hs,ht,sub_self,sub_self]

theorem actualHomogeneousNormalizedQuotientEveryDeckCW
    (hn : 2≤n) (Γ : ActualHomeomorphGroup (RoundSphereType n))
    (hfin : Γ.carrier.Finite)
    (hfree : ∀ g∈Γ.carrier,g≠Homeomorph.refl (RoundSphereType n) → ∀ x,g x≠x)
    (F : SphereMetric (Fin (n+1))) (A : CWMatrix n) (b : ℝ)
    (hA : Skew A) (hb : ConstantLength A b) (hb0 : 0≤b) (hb1 : b<1)
    (hNav : NavigationSupport F.F A) (hH : ActualOrbitSmoothHomogeneous Γ F)
    (g : RoundSphereType n ≃ₜ RoundSphereType n) (hg : g∈Γ.carrier) :
    ∃ s : ℝ,∀ y : RoundSphereType n,actualSphereForwardDistance F y (g y)=s := by
  classical
  letI := sphereCoordinatePathConnected n hn
  letI : Finite Γ.carrier := hfin.to_subtype
  let x : RoundSphereType n := ⟨cwBase n,cwBaseUnit n⟩
  let t := actualSphereForwardDistance F x (g x)
  let v : Γ.carrier→ℝ := fun k=>actualSphereForwardDistance F x (k.val x)
  let S : Set (RoundSphereType n) :=
    {y | actualNavigationAngle A b y.val (g y).val t=t}
  have hsC : IsClosed S := actualNavigationFixedRootClosed A b t g
  have hroot (y : RoundSphereType n) :
      actualNavigationAngle A b y.val (g y).val (actualSphereForwardDistance F y (g y))=
        actualSphereForwardDistance F y (g y) := by
    obtain ⟨s,hs,_⟩ := actualNavigationForwardDistance (by omega : 1≤n) F A b hA hb hb0 hb1 hNav
      y.val (g y).val y.property (g y).property
    unfold actualSphereForwardDistance
    rw [hs.2.2]
    exact hs.2.1
  have hSx : x∈S := hroot x
  have hcover (y : RoundSphereType n) :
      ∃ k : Γ.carrier,actualNavigationAngle A b y.val (g y).val (v k)=v k := by
    obtain ⟨k,hk⟩ := actualHomogeneousQuotientFiniteDisplacements hn Γ hfin hfree F hH g hg x y
    exact ⟨k,by unfold v; rw [←hk];exact hroot y⟩
  let K := {k : Γ.carrier // v k≠t}
  have hSc : Sᶜ=⋃ k : K,{y : RoundSphereType n |
      actualNavigationAngle A b y.val (g y).val (v k.val)=v k.val} := by
    ext y
    constructor
    · intro hy
      obtain ⟨k,hk⟩ := hcover y
      have hne : v k≠t := fun he=>hy (by simpa only [he] using hk)
      exact mem_iUnion.mpr ⟨⟨k,hne⟩,hk⟩
    · intro hy hs
      obtain ⟨k,hk⟩ := mem_iUnion.mp hy
      exact k.property (actualNavigationRootEquality A b hA hb hb0 hb1 y (g y) (v k.val) t hk hs)
  have hScC : IsClosed Sᶜ := by
    rw [hSc]
    exact isClosed_iUnion_of_finite (fun k : K=>actualNavigationFixedRootClosed A b (v k.val) g)
  have he : S=univ := IsClopen.eq_univ ⟨hsC,by simpa using hScC.isOpen_compl⟩ ⟨x,hSx⟩
  refine ⟨t,?_⟩
  intro y
  have hy : y∈S := by rw [he];trivial
  exact actualNavigationRootEquality A b hA hb hb0 hb1 y (g y) _ t (hroot y) hy

end
end HomogeneousRanders
