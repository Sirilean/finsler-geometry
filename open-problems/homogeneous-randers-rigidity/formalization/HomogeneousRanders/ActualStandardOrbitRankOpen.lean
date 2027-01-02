import HomogeneousRanders.AbstractActualEquivariantOrbitSection
import HomogeneousRanders.ActualSphereActionMatrixGroupLocalChart

/-! A smooth map with injective derivative and images of every
small neighborhood containing a target neighborhood has
surjective derivative. This elementary finite-dimensional
rank argument uses a complementary subspace and the actual
inverse function theorem. It is useful for a genuine compact
group orbit after separating stabilizer directions. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [CompleteSpace E] [CompleteSpace F]

theorem actualInjectiveDerivativeOpenGermSurjective
    (f : E→F) (x : E) (hC : ContDiffAt ℝ 1 f x)
    (hInject : Injective (fderiv ℝ f x))
    (hOpen : ∀ U∈nhds x,f '' U∈nhds (f x)) :
    Surjective (fderiv ℝ f x) := by
  let D := fderiv ℝ f x
  let R := LinearMap.range D.toLinearMap
  obtain ⟨S,hS⟩ := Submodule.exists_isCompl R
  haveI : CompleteSpace S := (S.closed_of_finiteDimensional).completeSpace_coe
  let H := fun z : E×S=>f z.1+z.2.val
  let L : E×S→L[ℝ]F := D.coprod S.subtypeL
  have hL : Bijective L := by
    constructor
    · intro u v huv
      have he : D (u.1-v.1)=v.2.val-u.2.val := by
        change D u.1+u.2.val=D v.1+v.2.val at huv
        rw [map_sub]
        exact sub_eq_sub_iff_add_eq_add.mpr (huv.trans (add_comm _ _))
      have hR : D (u.1-v.1)∈R := ⟨_,rfl⟩
      have hV : D (u.1-v.1)∈S := by rw [he];exact S.sub_mem v.2.property u.2.property
      have hzero := Submodule.disjoint_def.mp hS.disjoint _ hR hV
      have hu : u.1=v.1 := sub_eq_zero.mp (hInject (by rw [map_zero];exact hzero))
      have hv : u.2=v.2 := Subtype.ext (by rw [hzero] at he;exact sub_eq_zero.mp he.symm |>.symm)
      exact Prod.ext hu hv
    · intro y
      have hy : y∈R⊔S := by rw [hS.sup_eq_top];exact Submodule.mem_top
      obtain ⟨r,hr,s,hs,he⟩ := Submodule.mem_sup.mp hy
      obtain ⟨u,hu⟩ := hr;change D u = r at hu
      exact ⟨(u,⟨s,hs⟩),by change D u+s=y;rw [hu,he]⟩
  let B := (LinearEquiv.ofBijective L.toLinearMap hL).toContinuousLinearEquiv
  have hH : ContDiffAt ℝ 1 H (x,0) :=
    (hC.comp _ contDiffAt_fst).add (S.subtypeL.contDiff.contDiffAt.comp _ contDiffAt_snd)
  have hD : HasFDerivAt H (B : E×S →L[ℝ] F) (x,0) := by
    have h := ((hC.differentiableAt_one.hasFDerivAt).comp (x,0)
      (ContinuousLinearMap.fst ℝ E S).hasFDerivAt).add
      (S.subtypeL.hasFDerivAt.comp (x,0) (ContinuousLinearMap.snd ℝ E S).hasFDerivAt)
    convert h using 1
  let e := hH.toOpenPartialHomeomorph H hD (by simp)
  have he : (e:E×S→F)=H := hH.toOpenPartialHomeomorph_coe hD (by simp)
  have hxe : (x,0)∈e.source := hH.mem_toOpenPartialHomeomorph_source hD (by simp)
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp (e.open_source.mem_nhds hxe)
  have hfU := hOpen U hU
  have hx0 : f x∈e.target := by
    have h := e.map_source hxe
    rw [he] at h
    simpa [H] using h
  have hNear : ∀ᶠ y in nhds (f x),y∈e.target ∧
      (e.symm y).2=0 := by
    filter_upwards [e.open_target.mem_nhds hx0,hfU] with y hy hy'
    obtain ⟨z,hz,rfl⟩ := hy'
    have hz0 : (z,0)∈e.source := hUV ⟨hz,mem_of_mem_nhds hV⟩
    have hez : e (z,0)=f z := by rw [he];simp [H]
    rw [←hez,e.left_inv hz0]
    exact ⟨by rwa [hez],rfl⟩
  have hSmall : ∀ᶠ z : S in nhds 0,e (x,z)∈e.target ∧ (e.symm (e (x,z))).2=0 := by
    have hcont : ContinuousAt (fun z : S=>e (x,z)) 0 := by
      rw [he]
      exact continuous_const.continuousAt.add S.subtypeL.continuous.continuousAt
    have h0 : e (x,0) = f x := by rw [he];simp [H]
    rw [←h0] at hNear
    exact hcont.eventually hNear
  have hZero : ∀ᶠ z : S in nhds 0,z=0 := by
    filter_upwards [hSmall, (continuous_const.prodMk continuous_id).continuousAt.eventually
      (e.open_source.mem_nhds hxe)] with z hz hze
    change (x,z) ∈ e.source at hze
    have hzz : (e.symm (e (x,z))).2 = 0 := hz.2
    rw [e.left_inv hze] at hzz
    exact hzz
  have hSub : Subsingleton S := by
    constructor
    intro u v
    have h : u-v=0 := by
      by_contra hn
      have hc : ContinuousAt (fun t : ℝ=>t • (u-v)) 0 := by fun_prop
      have hn' := hc.eventually (by simpa using hZero)
      obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp hn'
      have hm : δ/2∈Metric.ball (0:ℝ) δ := by
        rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by positivity : 0<δ/2)]
        linarith
      exact (smul_ne_zero (by positivity : δ/2≠0) hn) (hδsub hm)
    exact sub_eq_zero.mp h
  intro y
  have hy : y∈R⊔S := by rw [hS.sup_eq_top];exact Submodule.mem_top
  obtain ⟨r,hr,s,hs,he'⟩ := Submodule.mem_sup.mp hy
  obtain ⟨u,hu⟩ := hr;change D u = r at hu
  have hs0 : s=0 := congrArg Subtype.val (hSub.elim (⟨s,hs⟩ : S) 0)
  exact ⟨u,hu.trans (by rw [hs0,add_zero] at he';exact he')⟩

end
end HomogeneousRanders
