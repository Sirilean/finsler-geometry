import HomogeneousRanders.ActualSphereActionSkewRayleigh

/-! An injective skew operator for a positive symmetric bilinear
form has a genuine rotation plane of minimum positive frequency.
The Rayleigh minimum gives a quadratic inequality in each
direction, hence the exact eigen-equation A²u=-λ²u. It also
bounds every actual real weight-pair away from zero. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem actualSkewMinimalPlane (B:V→ₗ[ℝ]V→ₗ[ℝ]ℝ)
    (hPos:∀ v≠0,0<B v v) (hSym:∀ u v,B u v=B v u)
    (A:V→ₗ[ℝ]V) (hA:Function.Injective A)
    (hSkew:∀ u v,B (A u) v+B u (A v)=0)
    (hNonzero:∃ v:V,v≠0):
    ∃ «λ»:ℝ,0<«λ»∧∃ u v:V,B u u=1∧B v v=1∧B u v=0∧
      actualRealWeight A «λ» (u,v)∧
      ∀ μ:ℝ,∀ p:V×V,p≠0→actualRealWeight A μ p→«λ»≤|μ|:=by
  obtain ⟨m,hm,u,hu,huEq,hMin⟩:=actualSkewRayleigh_minimum B hPos A hA hNonzero
  have hCross:∀ w:V,B (A u) (A w)=m*B u w:=by
    intro w
    let a:=B (A u) (A w)-m*B u w
    let b:=B (A w) (A w)-m*B w w
    have hQuad:∀ t:ℝ,0≤2*t*a+t^2*b:=by
      intro t
      have h:=hMin (u+t • w)
      simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at h
      rw [hSym w u,hSym (A w) (A u)] at h
      dsimp [a,b]
      nlinarith [huEq]
    exact sub_eq_zero.mp (actualQuadratic_linear_zero a b hQuad)
  have hEigen:A (A u)=(-m) • u:=by
    let w:=A (A u)+m • u
    have hw:∀ z,B w z=0:=by
      intro z
      unfold w
      simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
      linarith [hSkew (A u) z,hCross z]
    have hw0:w=0:=by
      by_contra hn
      exact (hPos w hn).ne' (hw w)
    have he:A (A u)+m • u=0:=hw0
    simpa [neg_smul] using eq_neg_of_add_eq_zero_left he
  let «λ»:=Real.sqrt m
  have «hλ»:0<«λ»:=Real.sqrt_pos.mpr hm
  have «hλ2»:«λ»^2=m:=Real.sq_sqrt hm.le
  let r:=Real.sqrt (B u u)
  have hr:0<r:=Real.sqrt_pos.mpr (hPos u hu)
  have hr2:r^2=B u u:=Real.sq_sqrt (hPos u hu).le
  let e:=r⁻¹ • u
  let f:=«λ»⁻¹ • A e
  have he:B e e=1:=by
    unfold e
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
    field_simp [hr.ne']
    nlinarith [hr2]
  have hAe:A (A e)=(-m) • e:=by
    unfold e
    rw [map_smul,map_smul,hEigen,smul_smul,smul_smul,mul_comm]
  have hEf:A e=«λ» • f:=by simp [f,smul_smul,mul_inv_cancel₀ «hλ».ne']
  have hFe:A f=(-«λ») • e:=by
    unfold f
    rw [map_smul,hAe,smul_smul]
    congr 1
    field_simp [«hλ».ne']
    nlinarith [«hλ2»]
  have hef:B e f=0:=by
    have hs:=hSkew e e
    rw [hEf] at hs
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at hs
    rw [hSym f e] at hs
    have hzero:«λ»*(B e f)=0:=by linarith
    exact (mul_eq_zero.mp hzero).resolve_left «hλ».ne'
  have hf:B f f=1:=by
    have hs:=hSkew e f
    rw [hEf,hFe] at hs
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,he,mul_one] at hs
    have heq:«λ»*(B f f-1)=0:=by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left «hλ».ne')
  refine ⟨«λ»,«hλ»,e,f,he,hf,hef,⟨hEf,hFe⟩,?_⟩
  intro μ p hp hw
  have hp1:=hMin p.1
  have hp2:=hMin p.2
  rw [hw.1] at hp1
  rw [hw.2] at hp2
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at hp1 hp2
  have hs:0<B p.1 p.1+B p.2 p.2:=by
    by_cases h1:p.1=0
    · have h2:p.2≠0:=fun h2=>hp (Prod.ext h1 h2)
      simpa [h1] using hPos p.2 h2
    · linarith [hPos p.1 h1,actualPositiveBilinear_nonneg B hPos p.2]
  have hLe:m≤μ^2:=by
    by_contra! hn
    have hP:0<(m-μ^2)*(B p.1 p.1+B p.2 p.2):=
      mul_pos (sub_pos.mpr hn) hs
    nlinarith [hp1,hp2,hP]
  have hAbs:0≤|μ|:=abs_nonneg _
  nlinarith [«hλ2»,sq_abs μ]

end
end HomogeneousRanders
