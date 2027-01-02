import HomogeneousRanders.AbstractActualHomogeneousScalarCommonTime

/-! Actual backward first conjugacy follows from the global positive
common first time along the same oriented (possibly nonreversible)
geodesic. Shift the true scalar Jacobi solution, normalize its genuine
nonzero terminal derivative, and use the exact Wronskian uniqueness.
No reversal of the Finsler metric is assumed. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff

theorem scalarJacobiNormalizedSolutionUnique
    (κ f fp g gp u up : ℝ→ℝ)
    (hf0 : f 0=1) (hfp0 : fp 0=0) (hg0 : g 0=0) (hgp0 : gp 0=1)
    (hu0 : u 0=0) (hup0 : up 0=1)
    (hf : ∀ t,HasDerivAt f (fp t) t) (hfp : ∀ t,HasDerivAt fp (-κ t*f t) t)
    (hg : ∀ t,HasDerivAt g (gp t) t) (hgp : ∀ t,HasDerivAt gp (-κ t*g t) t)
    (hu : ∀ t,HasDerivAt u (up t) t) (hup : ∀ t,HasDerivAt up (-κ t*u t) t)
    (hW : ∀ t,f t*gp t-fp t*g t=1) : ∀ t,u t=g t := by
  intro t
  have h0 := scalarJacobiWronskian κ g u gp up hg hu hgp hup t
  have h1 := scalarJacobiWronskian κ f u fp up hf hu hfp hup t
  rw [hg0,hgp0,hu0,hup0] at h0
  rw [hf0,hfp0,hu0,hup0] at h1
  have h0' : gp t*u t-g t*up t=0 := by linarith
  have h1' : f t*up t-fp t*u t=1 := by linarith
  have he : (f t*gp t-fp t*g t)*u t=
      f t*(gp t*u t-g t*up t)+g t*(f t*up t-fp t*u t) := by ring
  rwa [hW t,h0',h1',one_mul,mul_zero,mul_one,zero_add] at he

universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))

-- Keep the exact original positive-time assumption in the theorem signature.
set_option linter.unusedVariables false in
theorem abstractActualBackwardScalarFirstTime
    (hn : 2≤n) (hK : AbstractAtlasScalarFlag A) (T : ℝ) (hT : 0<T)
    (hAll : ∀ z : AbstractManifoldUnitState A,AbstractAtlasFirstConjugateAt A (fun r=>G.flow r z) T)
    (z : AbstractManifoldUnitState A) :
    AbstractAtlasConjugateAt A (fun r=>G.flow r z) (-T) ∧
      ∀ t,-T<t→t<0→¬AbstractAtlasConjugateAt A (fun r=>G.flow r z) t := by
  let z' := G.flow (-T) z
  let κ := fun t=>abstractActualStateScalar A (G.flow t z)
  let κShift := fun t=>abstractActualStateScalar A (G.flow t z')
  have hshift : ∀ t,κShift (t+T)=κ t := by
    intro t
    unfold κShift κ z'
    rw [←G.groupLaw,show t+T+ -T=t by ring]
  obtain ⟨f,fp,g,gp,hf0,hfp0,hg0,hgp0,hf,hfp,hg,hgp,hW,hIff⟩ := abstractActualScalarConjugateIff A G hn hK z
  obtain ⟨F,Fp,H,Hp,hF0,hFp0,hH0,hHp0,hF,hFp,hH,hHp,hW',hIff'⟩ := abstractActualScalarConjugateIff A G hn hK z'
  have hHT : H T=0 := (hIff' T).mp (hAll z').2.1
  have hHpT : Hp T≠0 := by
    intro he
    have h := hW' T
    rw [hHT,he] at h;norm_num at h
  let u := fun t=> (Hp T)⁻¹*H (t+T)
  let up := fun t=> (Hp T)⁻¹*Hp (t+T)
  have hu0 : u 0=0 := by simp [u,hHT]
  have hup0 : up 0=1 := by simp [up,hHpT]
  have hu : ∀ t,HasDerivAt u (up t) t := by
    intro t
    have hAdd : HasDerivAt (fun r : ℝ => r+T) 1 t := (hasDerivAt_id t).add_const T
    have hDeriv : HasDerivAt (fun r : ℝ => H (r+T)) (Hp (t+T)) t := by
      simpa only [mul_one] using ((hH (t+T)).comp t hAdd)
    exact hDeriv.const_mul (Hp T)⁻¹
  have hup : ∀ t,HasDerivAt up (-κ t*u t) t := by
    intro t
    have hBase : HasDerivAt Hp (-κShift (t+T)*H (t+T)) (t+T) := hHp (t+T)
    have hAdd : HasDerivAt (fun r : ℝ => r+T) 1 t := (hasDerivAt_id t).add_const T
    have hDeriv : HasDerivAt (fun r : ℝ => Hp (r+T)) (-κShift (t+T)*H (t+T)) t := by
      simpa only [mul_one] using (hBase.comp t hAdd)
    have h : HasDerivAt up ((Hp T)⁻¹ * (-κShift (t+T)*H (t+T))) t :=
      hDeriv.const_mul (Hp T)⁻¹
    rw [hshift t] at h
    rw [show -κ t*u t=(Hp T)⁻¹ * (-κ t*H (t+T)) by unfold u; ring]
    exact h
  have he := scalarJacobiNormalizedSolutionUnique κ f fp g gp u up hf0 hfp0 hg0 hgp0 hu0 hup0 hf hfp hg hgp hu hup hW
  refine ⟨(hIff (-T)).mpr ?_,?_⟩
  · rw [←he (-T)]
    simp [u,hH0]
  · intro t ht ht0 hConj
    have h0 := (hIff t).mp hConj
    rw [←he t] at h0
    change (Hp T)⁻¹ * H (t+T)=0 at h0
    have hH0' : H (t+T)=0 := (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hHpT)
    exact (hAll z').2.2 (t+T) (by linarith) (by linarith) ((hIff' _).mpr hH0')

end
end HomogeneousRanders
