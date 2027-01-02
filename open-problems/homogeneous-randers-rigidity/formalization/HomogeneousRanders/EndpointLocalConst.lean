import HomogeneousRanders.RootPersistence

/-!
# Zero time differential implies local constancy

The angular coordinates are ordinary finite-dimensional charts;
we integrate the derivative along a segment in a small convex ball.
This supplies the local constancy step when the endpoint wedge and
actual simple-root implicit function theorem have been proved.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology

theorem zeroFDerivOnConvexScalar {ι : Type*} [Fintype ι]
    (U : Set (Vec ι)) (hU : Convex ℝ U) (f : Vec ι → ℝ)
    (h : ∀ z∈U, HasFDerivAt (𝕜 := ℝ) f 0 z)
    (x y : Vec ι) (hx : x∈U) (hy : y∈U) :
    f y=f x := by
  let γ := fun t : ℝ => x+t • (y-x)
  have hg : ∀ t∈Set.Icc (0:ℝ) 1, γ t∈U := by
    intro t ht
    have hmem := hU hx hy (show 0≤1-t by linarith [ht.2]) ht.1
      (show (1-t)+t=1 by ring)
    have he : γ t=(1-t) • x+t • y := by
      unfold γ
      rw [smul_sub,sub_smul,one_smul]
      abel
    rwa [he]
  have hd : ∀ t∈Set.Icc (0:ℝ) 1, HasDerivAt (fun t => f (γ t)) 0 t := by
    intro t ht
    have h1 := (h (γ t) (hg t ht)).comp_hasDerivAt t (affineHasDerivAt x (y-x) t)
    simpa [γ] using h1
  have he := zeroDerivativeClosed01 _ hd
  have hγ0 : γ 0=x := by simp [γ]
  have hγ1 : γ 1=y := by unfold γ; rw [one_smul]; abel
  rwa [hγ0,hγ1] at he

theorem zeroFDerivOnConvexVector {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : Set (Vec ι)) (hU : Convex ℝ U) (f : Vec ι → Vec κ)
    (h : ∀ z∈U, HasFDerivAt (𝕜 := ℝ) f 0 z)
    (x y : Vec ι) (hx : x∈U) (hy : y∈U) :
    f y=f x := by
  funext i
  apply zeroFDerivOnConvexScalar U hU (fun z => f z i) _ x y hx hy
  intro z hz
  have hd := (ContinuousLinearMap.proj i).hasFDerivAt.comp z (h z hz)
  simpa using hd

theorem zeroTimeDifferentialLocal {ι : Type*} [Fintype ι]
    (U : Set (Vec ι)) (hU : IsOpen U) (f : Vec ι → ℝ)
    (h : ∀ z∈U, HasFDerivAt (𝕜 := ℝ) f 0 z) (x : Vec ι) (hx : x∈U) :
    ∀ᶠ y in nhds x, f y=f x := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy
  exact zeroFDerivOnConvexScalar (Metric.ball x ε) (convex_ball x ε) f
    (fun z hz => h z (hball hz)) x y (Metric.mem_ball_self hε) hy

theorem zeroEndpointDifferentialLocal {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : Set (Vec ι)) (hU : IsOpen U) (f : Vec ι → Vec κ)
    (h : ∀ z∈U, HasFDerivAt (𝕜 := ℝ) f 0 z) (x : Vec ι) (hx : x∈U) :
    ∀ᶠ y in nhds x, f y=f x := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy
  exact zeroFDerivOnConvexVector (Metric.ball x ε) (convex_ball x ε) f
    (fun z hz => h z (hball hz)) x y (Metric.mem_ball_self hε) hy

end
end HomogeneousRanders
