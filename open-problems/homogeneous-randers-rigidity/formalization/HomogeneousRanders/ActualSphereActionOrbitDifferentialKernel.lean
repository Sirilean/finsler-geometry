import HomogeneousRanders.ActualSphereActionQuotientDimensionLower
import HomogeneousRanders.ActualSphereActionExponentialGeneration

/-! Kernel of the genuine orbit exponential differential.
An infinitesimal direction vanishing at the base point fixes it for
all times: translate the differentiable zero-velocity germ by the
actual group action, then integrate the zero derivative. Thus the
kernel is exactly the closed stabilizer's Lie direction space. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
section
variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem actualMatrixGroupExp_smul_add (D:ActualFiniteMatrixEmbedding G)
    (v:actualMatrixGroupDirections D) (s t:ℝ):
    actualMatrixGroupExp D ((s+t) • v)=
      actualMatrixGroupExp D (s • v)*actualMatrixGroupExp D (t • v):=by
  rw [add_smul]
  apply actualMatrixGroupExp_add_commute D
  change (s • v.val)*(t • v.val)=(t • v.val)*(s • v.val)
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [mul_comm s t]

end

theorem actualMatrixRestrictedDirections_of_allExp {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (D:ActualFiniteMatrixEmbedding G)
    (H:Subgroup G) [CompactSpace H] (v:actualMatrixGroupDirections D)
    (hv:∀ t:ℝ,actualMatrixGroupExp D (t • v)∈H):
    v∈actualMatrixRestrictedDirections D H:=by
  change v.val∈actualMatrixGroupDirections (actualFiniteMatrixEmbedding_restrict D H)
  intro t
  let g:H:=⟨actualMatrixGroupExp D (t • v),hv t⟩
  refine ⟨⟨(actualFiniteMatrixEmbedding_restrict D H).φ g,⟨g,rfl⟩⟩,?_⟩
  exact actualMatrixGroupExp_value D (t • v)

theorem actualDerivativeZero_curve_constant {E:Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c:ℝ→E) (hc:∀ t,HasDerivAt c 0 t):
    ∀ t,c t=c 0:=by
  intro t
  have hd:∀ s∈(univ:Set ℝ),DifferentiableAt ℝ c s:=fun s _=>(hc s).differentiableAt
  have hb:∀ s∈(univ:Set ℝ),‖fderiv ℝ c s‖≤(0:ℝ):=by
    intro s hs
    rw [(hc s).hasFDerivAt.fderiv]
    simp
  have h:‖c t-c 0‖≤(0:ℝ):=by
    simpa using (convex_univ:Convex ℝ (univ:Set ℝ)).norm_image_sub_le_of_norm_fderiv_le
      hd hb (mem_univ 0) (mem_univ t)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

section
variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable {n:ℕ} [MulAction G (RoundSphereType n)]

def actualSphereOrbitExp (D:ActualFiniteMatrixEmbedding G) (x:RoundSphereType n)
    (v:actualMatrixGroupDirections D):Vec (Fin (n+1)):=
  (actualMatrixGroupExp D v • x).val

end

theorem actualSphereOrbitExp_zero {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {n:ℕ} [MulAction G (RoundSphereType n)] (D:ActualFiniteMatrixEmbedding G) (x:RoundSphereType n):
    actualSphereOrbitExp D x 0=x.val:=by
  have hz : actualMatrixGroupExp D 0 = 1 := by
    apply D.injectiveφ
    apply Units.ext
    rw [actualMatrixGroupExp_value,map_one]
    change NormedSpace.exp ℝ (0:D.A) = 1
    exact NormedSpace.exp_zero
  simp [actualSphereOrbitExp,hz]

theorem actualSphereOrbitExp_derivativeLine {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {n:ℕ} [MulAction G (RoundSphereType n)] (D:ActualFiniteMatrixEmbedding G)
    (x:RoundSphereType n) (hF:DifferentiableAt ℝ (actualSphereOrbitExp D x) 0)
    (v:actualMatrixGroupDirections D):
    HasDerivAt (fun t:ℝ=>actualSphereOrbitExp D x (t • v))
      (fderiv ℝ (actualSphereOrbitExp D x) 0 v) 0:=by
  have h:HasDerivAt (fun t:ℝ=>t • v) v 0:=
    by simpa using (hasDerivAt_id (0:ℝ)).smul_const v
  exact hF.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) h (zero_smul ℝ v).symm

theorem actualSphereOrbitExp_ker {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {n:ℕ} [MulAction G (RoundSphereType n)] (D:ActualFiniteMatrixEmbedding G)
    (x:RoundSphereType n) [CompactSpace (MulAction.stabilizer G x)]
    (hF:DifferentiableAt ℝ (actualSphereOrbitExp D x) 0)
    (A:G→Vec (Fin (n+1))→Vec (Fin (n+1)))
    (hAct:∀ g (y:RoundSphereType n),A g y.val=(g • y).val)
    (hDiff:∀ g,DifferentiableAt ℝ (A g) x.val):
    LinearMap.ker (fderiv ℝ (actualSphereOrbitExp D x) 0).toLinearMap=
      actualMatrixRestrictedDirections D (MulAction.stabilizer G x):=by
  ext v
  constructor
  · intro hv
    have hv0:fderiv ℝ (actualSphereOrbitExp D x) 0 v=0:=hv
    let c:=fun t:ℝ=>actualSphereOrbitExp D x (t • v)
    have hc0:c 0=x.val:=by simpa [c] using actualSphereOrbitExp_zero D x
    have hder0:HasDerivAt c 0 0:=by
      simpa [c,hv0] using actualSphereOrbitExp_derivativeLine D x hF v
    have hder:∀ s:ℝ,HasDerivAt c 0 s:=by
      intro s
      let g:=actualMatrixGroupExp D (s • v)
      have he:∀ t:ℝ,c (s+t)=A g (c t):=by
        intro t
        change (actualMatrixGroupExp D ((s+t) • v) • x).val=A g ((actualMatrixGroupExp D (t • v)) • x).val
        rw [actualMatrixGroupExp_smul_add D v,mul_smul,hAct]
      have ha:HasDerivAt (fun t:ℝ=>A g (c t)) 0 0:=by
        have hd:HasFDerivAt (A g) (fderiv ℝ (A g) x.val) (c 0):=by
          rw [hc0]
          exact (hDiff g).hasFDerivAt
        simpa using hd.comp_hasDerivAt 0 hder0
      have hshift:HasDerivAt (fun t:ℝ=>A g (c (t-s))) 0 s:=by
        have hd:HasDerivAt (fun t:ℝ=>t-s) 1 s:=(hasDerivAt_id s).sub_const s
        have hs:HasDerivAt (fun t:ℝ=>A g (c t)) 0 (s-s):=by simpa using ha
        simpa using hs.scomp_of_eq s hd rfl
      have hEq:(fun t:ℝ=>A g (c (t-s)))=c:=by
        funext t
        rw [←he,show s+(t-s)=t by ring]
      rw [hEq] at hshift
      exact hshift
    apply actualMatrixRestrictedDirections_of_allExp D _
    intro t
    change actualMatrixGroupExp D (t • v) • x=x
    exact Subtype.ext ((actualDerivativeZero_curve_constant c hder t).trans hc0)
  · intro hv
    have hc:∀ t:ℝ,actualSphereOrbitExp D x (t • v)=x.val:=by
      intro t
      have h:=actualMatrixRestrictedDirections_exp_mem D (MulAction.stabilizer G x)
        ((actualMatrixRestrictedDirections D _).smul_mem t hv)
      exact congrArg Subtype.val h
    have hd:=actualSphereOrbitExp_derivativeLine D x hF v
    rw [show (fun t:ℝ=>actualSphereOrbitExp D x (t • v))=fun _=>x.val from funext hc] at hd
    exact hd.unique (hasDerivAt_const _ _)

end
end HomogeneousRanders
