import HomogeneousRanders.ActualSphereActionNoSmallSubgroups

/-! A compact group with no small subgroups has a faithful
finite product of any continuous family of representations
which separates the identity. Compactness chooses finitely
many separating kernels away from the no-small-subgroup
neighborhood. This is the finite-selection step of the
Peter--Weyl route, not an assertion of Peter--Weyl itself. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Topology

theorem actualCompactNSS_finiteRepresentations {G I:Type*}
    [Group G] [TopologicalSpace G] [CompactSpace G]
    (R:I→Type*) [∀ i,Group (R i)] [∀ i,TopologicalSpace (R i)] [∀ i,T2Space (R i)]
    (ρ:∀ i:I,G→*R i) (hρ:∀ i,Continuous (ρ i))
    (hSep:∀ g:G,g≠1→∃ i,ρ i g≠1)
    (U:Set G) (hU:IsOpen U) (h1:(1:G)∈U)
    (hNSS:∀ H:Subgroup G,(H:Set G)⊆U→H=⊥):
    ∃ J:Finset I,∃ φ:G→*(∀ i:J,R i.val),Continuous φ ∧ Function.Injective φ :=by
  let V:=fun i:I=>{g:G|ρ i g≠1}
  have hV:∀ i,IsOpen (V i):=fun i=>(isClosed_eq (hρ i) continuous_const).isOpen_compl
  have hCover:Uᶜ⊆⋃ i,V i:=by
    intro g hg
    have hg1:g≠1:=fun h=>hg (h ▸ h1)
    obtain ⟨i,hi⟩:=hSep g hg1
    exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨J,hJ⟩:=hU.isClosed_compl.isCompact.elim_finite_subcover V hV hCover
  let φ:G→*(∀ i:J,R i.val):=
    {toFun:=fun g i=>ρ i.val g
     map_one':=by funext i;exact map_one (ρ i.val)
     map_mul':=by intro a b;funext i;exact map_mul (ρ i.val) a b}
  have hφ:Continuous φ:=continuous_pi fun i=>hρ i.val
  have hKer:((φ.ker):Set G)⊆U:=by
    intro g hg
    by_contra hgu
    have h:=hJ hgu
    obtain ⟨i,hi,hgi⟩:=mem_iUnion₂.mp h
    have H:φ g=1:=hg
    have H':ρ i g=1:=congrFun H ⟨i,hi⟩
    exact hgi H'
  have hk:φ.ker=⊥:=hNSS φ.ker hKer
  refine ⟨J,φ,hφ,?_⟩
  intro x y hxy
  have he : x*y⁻¹ ∈ φ.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,hxy,mul_inv_cancel]
  rw [hk] at he
  exact mul_inv_eq_one.mp he

theorem actualCompactNSS_finiteRepresentations_closedEmbedding {G I:Type*}
    [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    (R:I→Type*) [∀ i,Group (R i)] [∀ i,TopologicalSpace (R i)] [∀ i,T2Space (R i)]
    (ρ:∀ i:I,G→*R i) (hρ:∀ i,Continuous (ρ i))
    (hSep:∀ g:G,g≠1→∃ i,ρ i g≠1)
    (U:Set G) (hU:IsOpen U) (h1:(1:G)∈U)
    (hNSS:∀ H:Subgroup G,(H:Set G)⊆U→H=⊥):
    ∃ J:Finset I,∃ φ:G→*(∀ i:J,R i.val),IsClosedEmbedding φ :=by
  obtain ⟨J,φ,hφ,hI⟩:=actualCompactNSS_finiteRepresentations R ρ hρ hSep U hU h1 hNSS
  exact ⟨J,φ,hφ.isClosedEmbedding hI⟩

end
end HomogeneousRanders
