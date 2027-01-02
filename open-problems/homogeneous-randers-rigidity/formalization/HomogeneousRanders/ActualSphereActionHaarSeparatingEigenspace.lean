import HomogeneousRanders.ActualSphereActionCompactEigenspace

/-! A continuous real Hilbert representation separates a
nontrivial acting element on a finite-dimensional invariant
eigenspace. Average the rank-one projector on the nonzero
difference vector. The orthogonal complement of the fixed
space of the given element is invariant under the averaged
positive compact operator. Its positive eigenvector is
therefore not fixed, and its full eigenspace is a genuine
finite-dimensional invariant representation. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace

section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

theorem actualHaarCovariance_strict (μ:Measure G) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    (ρ:G→*(E≃ₗᵢ[ℝ]E)) (hρ:∀ v:E,Continuous fun g:G=>ρ g v) (v:E) (hv:v≠0):
    0<actualPositiveQuadratic (actualHaarCovariance μ ρ v) v:=by
  unfold actualPositiveQuadratic
  rw [actualHaarCovariance_inner μ ρ hρ]
  let f:=fun g:G=>inner ℝ (ρ g v) v*inner ℝ (ρ g v) v
  have hf:Continuous f:=((hρ v).inner continuous_const).mul ((hρ v).inner continuous_const)
  have h1:f 1≠0:=by
    unfold f
    rw [map_one,show (1:E≃ₗᵢ[ℝ]E) v=v from rfl,real_inner_self_eq_norm_sq]
    positivity
  exact hf.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (fun g=>mul_self_nonneg _) h1

def actualOrthogonalFixedSpace (ρ:G→*(E≃ₗᵢ[ℝ]E)) (a:G):Submodule ℝ E:=
  LinearMap.ker ((ρ a).toContinuousLinearEquiv.toContinuousLinearMap-ContinuousLinearMap.id ℝ E).toLinearMap

end

theorem actualOrthogonalFixedSpace_mem {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (ρ:G→*(E≃ₗᵢ[ℝ]E)) (a:G) (v:E):
    v∈actualOrthogonalFixedSpace ρ a↔ρ a v=v:=by
  unfold actualOrthogonalFixedSpace
  change ρ a v-v=0 ↔ _
  exact sub_eq_zero

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

theorem actualOrthogonalFixedSpace_difference (ρ:G→*(E≃ₗᵢ[ℝ]E)) (a:G) (w:E):
    ρ a w-w∈(actualOrthogonalFixedSpace ρ a)ᗮ:=by
  intro x hx
  have h:ρ a x=x:=(actualOrthogonalFixedSpace_mem ρ a x).mp hx
  rw [inner_sub_right,←h,(ρ a).inner_map_map,h,sub_self]

theorem actualHaarCovariance_separatingEigen (μ:Measure G) [IsFiniteMeasure μ]
    [μ.IsMulLeftInvariant] [Measure.IsOpenPosMeasure μ]
    (ρ:G→*(E≃ₗᵢ[ℝ]E)) (hρ:∀ v:E,Continuous fun g:G=>ρ g v)
    (a:G) (w:E) (hw:ρ a w≠w):
    ∃ (T:E→L[ℝ]E) («λ»:ℝ),0<«λ» ∧ IsCompactOperator T ∧
      (∀ g x,T (ρ g x)=ρ g (T x)) ∧
      ∃ v:E,v∈actualCompactEigenSubspace T «λ» ∧ ρ a v≠v:=by
  let v:=ρ a w-w
  have hv:v≠0:=sub_ne_zero.mpr hw
  let V:=actualOrthogonalFixedSpace ρ a
  let W:=Vᗮ
  let T:=actualHaarCovariance μ ρ v
  have hT:IsCompactOperator T:=actualHaarCovariance_compact μ ρ hρ v
  have hSym:T.toLinearMap.IsSymmetric:=actualHaarCovariance_symmetric μ ρ hρ v
  have hPos:∀ x,0≤actualPositiveQuadratic T x:=actualHaarCovariance_positive μ ρ hρ v
  have hComm:∀ g x,T (ρ g x)=ρ g (T x):=fun g x=>actualHaarCovariance_commutes μ ρ hρ v x g
  have hTV:∀ x∈V,T x∈V:=by
    intro x hx
    apply (actualOrthogonalFixedSpace_mem ρ a _).mpr
    rw [←hComm a,(actualOrthogonalFixedSpace_mem ρ a x).mp hx]
  have hTW:∀ x∈W,T x∈W:=by
    intro x hx y hy
    rw [←show inner ℝ (T y) x = inner ℝ y (T x) from hSym y x]
    exact hx (T y) (hTV y hy)
  have hW:IsClosed (W:Set E):=Submodule.isClosed_orthogonal V
  letI:CompleteSpace W:=hW.completeSpace_coe
  let R:=T.toLinearMap.restrict hTW
  have hTL : IsCompactOperator T.toLinearMap := hT
  have hR:IsCompactOperator R:=hTL.restrict hTW hW
  let L:=ContinuousLinearMap.mkOfIsCompactOperator hR
  have hLS:L.toLinearMap.IsSymmetric:=fun x y=>hSym x.val y.val
  have hLP:∀ x,0≤actualPositiveQuadratic L x:=fun x=>hPos x.val
  let vW:W:=⟨v,actualOrthogonalFixedSpace_difference ρ a w⟩
  have hL0:L≠0:=by
    intro h
    have H:=actualHaarCovariance_strict μ ρ hρ v hv
    change 0<actualPositiveQuadratic L vW at H
    rw [h] at H
    norm_num [actualPositiveQuadratic] at H
  obtain ⟨«λ»,«hλ»,z,hz,hzEig⟩:=actualPositiveCompact_exists_positiveEigen L hR hLS hLP hL0
  refine ⟨T,«λ»,«hλ»,hT,hComm,z.val,(actualCompactEigenSubspace_mem T «λ» _).mpr (congrArg Subtype.val hzEig),?_⟩
  intro hfix
  have hVmem:z.val∈V:=(actualOrthogonalFixedSpace_mem ρ a _).mpr hfix
  have h0:inner ℝ z.val z.val=0:=z.property z.val hVmem
  rw [real_inner_self_eq_norm_sq] at h0
  change ‖z‖=1 at hz
  have hZ:‖z.val‖=1:=hz
  rw [hZ] at h0
  norm_num at h0

end
end HomogeneousRanders
