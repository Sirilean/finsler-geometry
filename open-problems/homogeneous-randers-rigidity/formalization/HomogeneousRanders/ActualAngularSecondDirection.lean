import HomogeneousRanders.ActualConjugateEndpointDifferential
import HomogeneousRanders.ActualRadialExpLocalHomeomorph

/-! At dimension at least three, the true F-unit indicatrix has
a second independent angular direction at every specified
nonzero angular vector. This follows by decomposing the actual
tangent space with the original fundamental tensor pairing,
not from an assumed flag-normal basis. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

theorem secondKernelDirection {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (hDim : 3≤Module.finrank ℝ E)
    (L : E→ₗ[ℝ]ℝ) (y a : E) (hy : L y≠0) (ha : L a=0) :
    ∃ b : E,L b=0 ∧ ∀ r : ℝ,b≠r • a := by
  by_contra! h
  let G : ℝ×ℝ→ₗ[ℝ]E :=
    { toFun:=fun p=>p.1 • y+p.2 • a
      map_add':=by intro p q;simp [add_smul];abel
      map_smul':=by intro r p;simp [smul_add,smul_smul] }
  have hs : Function.Surjective G := by
    intro v
    let c := L v/L y
    let w := v-c • y
    have hw : L w=0 := by rw [← ha]; unfold w c;rw [map_sub,ha,map_smul,smul_eq_mul];field_simp [hy];ring
    obtain ⟨r,hr⟩ := h w hw
    refine ⟨(c,r),?_⟩
    change c • y+r • a=v
    rw [←hr]
    unfold w
    abel
  have hd := G.finrank_range_le
  rw [LinearMap.range_eq_top.mpr hs,finrank_top] at hd
  rw [Module.finrank_prod,Module.finrank_self] at hd
  omega

theorem actualAngularSecondDirection {n : ℕ} (hn : 3≤n)
    (F : SphereMetric (Fin (n+1))) (hAtlas : HasAtlas (ι:=Fin (n+1)) n)
    (x y a : Vec (Fin (n+1))) (hx : OnSphere x) (hy : Tangent x y)
    (hunit : F.F x y=1) (ha : Tangent x a)
    (haN : fibreHessian F.F x y y a=0) :
    ∃ b : Vec (Fin (n+1)),Tangent x b ∧ fibreHessian F.F x y y b=0 ∧
      ∀ r : ℝ,b≠r • a := by
  obtain ⟨C,q,hq,hxC⟩ := hAtlas x hx
  let e := actualChartTangentEquiv C q hq x hxC
  let S := collapseTangentSubmodule x
  have hdim : 3≤Module.finrank ℝ S := by
    have he := e.finrank_eq
    rw [Module.finrank_pi_fintype,Module.finrank_self] at he
    simp at he
    exact he ▸ hn
  let L : S→ₗ[ℝ]ℝ :=
    { toFun:=fun w=>fibreHessian F.F x y y w.val
      map_add':=by intro u v;unfold fibreHessian;exact map_add _ _ _
      map_smul':=by intro r u;unfold fibreHessian;exact map_smul _ _ _ }
  have hyn : y≠0 := by intro h;rw [h,F.zero x hx] at hunit;norm_num at hunit
  have hLy : L ⟨y,hy⟩≠0 := ne_of_gt (F.strongConvex _ _ _ hx hy hyn hy hyn)
  obtain ⟨b,hb,hbN⟩ := secondKernelDirection hdim L ⟨y,hy⟩ ⟨a,ha⟩ hLy haN
  refine ⟨b.val,b.property,hb,?_⟩
  intro r hr
  exact hbN r (Subtype.ext hr)

end
end HomogeneousRanders
