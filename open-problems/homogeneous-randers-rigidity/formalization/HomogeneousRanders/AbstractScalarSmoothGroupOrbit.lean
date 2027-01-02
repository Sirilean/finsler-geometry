import HomogeneousRanders.AbstractScalarIsometryLocalJetFormula
import HomogeneousRanders.AbstractActualScalarMovingBaseInverse
import HomogeneousRanders.AbstractActualLocalHaarChart
import HomogeneousRanders.ActualStandardOrbitFullRankSection

/-! A continuous compact faithful matrix-parametrized family
of actual Finsler isometries on the complete simply connected
scalar-flag common first-time manifold has smooth orbit maps in true smooth
matrix parameters. The local jet formula is obtained at every
point using a preceding nonzero radial segment; Haar chart
smoothing supplies the smooth orbit without assuming smoothness
in the group parameter. The actual standard orbit full-rank
section then upgrades the equivariant topological sphere model
to a genuine smooth sphere model. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology MeasureTheory
open MeasureTheory.Measure (IsOpenPosMeasure)
open scoped ContDiff
private abbrev orbitScalarSmoothEndMonoid (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Monoid (E→L[ℝ]E) := inferInstance
local instance orbitScalarSmoothEndMonoidInst (m : ℕ) : Monoid (Vec (Fin m)→L[ℝ]Vec (Fin m)) :=
  orbitScalarSmoothEndMonoid (Vec (Fin m))

private abbrev orbitScalarSmoothEndRing (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedRing (E→L[ℝ]E) := inferInstance
local instance orbitScalarSmoothEndRingInst (m : ℕ) : NormedRing (Vec (Fin m)→L[ℝ]Vec (Fin m)) :=
  orbitScalarSmoothEndRing (Vec (Fin m))

private abbrev orbitScalarSmoothEndAlg (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAlgebra ℝ (E→L[ℝ]E) := inferInstance
local instance orbitScalarSmoothEndAlgInst (m : ℕ) : NormedAlgebra ℝ (Vec (Fin m)→L[ℝ]Vec (Fin m)) :=
  orbitScalarSmoothEndAlg (Vec (Fin m))

private abbrev orbitScalarSmoothEndComplete (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    CompleteSpace (E→L[ℝ]E) := inferInstance
local instance orbitScalarSmoothEndCompleteInst (m : ℕ) : CompleteSpace (Vec (Fin m)→L[ℝ]Vec (Fin m)) :=
  orbitScalarSmoothEndComplete (Vec (Fin m))

private abbrev orbitScalarSmoothEndFinite (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    FiniteDimensional ℝ (E→L[ℝ]E) := inferInstance
local instance orbitScalarSmoothEndFiniteInst (m : ℕ) : FiniteDimensional ℝ (Vec (Fin m)→L[ℝ]Vec (Fin m)) :=
  orbitScalarSmoothEndFinite (Vec (Fin m))

universe u v k
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [SimplyConnectedSpace M]
  {I : Type v} (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))
  {K : Type k} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [T2Space K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  [MulAction K M] [ContinuousSMul K M]
  (σ : K→AbstractAtlasIsometry A)
  (hσ : ∀ g x,(σ g).base x=g • x)
variable (φ : K→* (Vec (Fin (n+1))→L[ℝ]Vec (Fin (n+1)))ˣ)
  (hφ : Continuous φ) (hFaith : Injective φ)

include G hσ hφ hFaith in
theorem abstractScalarSmoothGroupOrbit
    (hn : 3≤n) (hK : AbstractAtlasScalarFlag A)
    (τTime : ℝ) (hτPos : 0<τTime)
    (hτAll : ∀ z : AbstractManifoldUnitState A,AbstractAtlasFirstConjugateAt A (fun r=>G.flow r z) τTime)
    (μ : Measure K) [IsFiniteMeasure μ] [IsOpenPosMeasure μ] [μ.IsMulLeftInvariant]
    (x : M) (l : I) (hl : x∈(A.chart l).source)
    (g : Vec (Fin n)→K) (hg0 : g 0=1) (hgC : ContinuousAt g 0)
    (hgS : ContDiffAt ℝ ∞ (fun r=>(φ (g r)).val) 0) :
    ContDiffAt ℝ ∞ (fun r=>A.chart l (g r • x)) 0 := by
  let qx : (A.chart l).target := ⟨A.chart l x,(A.chart l).map_source hl⟩
  let ux := Classical.choice (abstractGaugeUnitNonempty (by omega : 1≤n) (abstractAtlasGauge A l qx))
  let X := abstractChartUnitState A l qx ux
  let d := τTime/2
  have hd : 0<d := by dsimp [d];linarith [hτPos]
  let Y := G.flow (-d) X
  let y := abstractUnitStateBase A Y
  obtain ⟨i,hi⟩ := A.cover y
  let q : (A.chart i).target := ⟨A.chart i y,(A.chart i).map_source hi⟩
  have hy : (A.chart i).symm q.val=y := (A.chart i).left_inv hi
  let u := abstractChartReadUnit A i q Y hy.symm
  have hY : abstractChartUnitState A i q u=Y := abstractChartReadUnitReconstruct A i q Y hy.symm
  let w := d • u.val
  have hu : u.val≠0 := by intro h;have hu':=(u.property);rw [h,(abstractAtlasGauge A i q).zeroN] at hu';norm_num at hu'
  have hw : w≠0 := smul_ne_zero hd.ne' hu
  have hr : (abstractAtlasGauge A i q).N w<τTime := by
    unfold w
    rw [(abstractAtlasGauge A i q).homogeneousN u.val d hd,u.property,mul_one]
    dsimp [d];linarith [hτPos]
  have hExp : abstractActualSignedExp A G i q u 1 w=x := by
    change abstractActualSignedExp A G i q u 1 (d • u.val)=x
    rw [abstractActualSignedExpUnitScale A G i q u 1 d hd u,one_mul,hY]
    unfold Y X
    rw [←G.groupLaw,add_neg_cancel,G.initial,abstractChartUnitStateBase]
    exact (A.chart l).left_inv hl
  let τ := fun g : K=>σ g⁻¹
  have hAct : Continuous (fun p : K×M=>(τ p.1).base p.2) := by
    have he : (fun p : K×M=>(τ p.1).base p.2)=(fun p=>p.1⁻¹ • p.2) :=
      funext (fun p=>hσ p.1⁻¹ p.2)
    rw [he]
    fun_prop
  have ho : (τ 1).base y∈(A.chart i).source := by
    change (σ 1⁻¹).base y∈_
    rw [hσ,inv_one,one_smul]
    exact hi
  have ho' : (τ 1).base x∈(A.chart l).source := by
    change (σ 1⁻¹).base x∈_
    rw [hσ,inv_one,one_smul]
    exact hl
  obtain ⟨θ,hθ,hθOn,F,hF,hFormula⟩ := abstractScalarIsometryLocalJetFormula A G τ hn hK τTime hτPos hτAll hAct 1 y x i i l l q hy hl ho ho' u w hw hr hExp
  let U : Set K := {k | (τ k).base y∈(A.chart i).source}
  have hBase : Continuous (fun k : K=>(τ k).base y) :=
    hAct.comp (show Continuous (fun k : K=>(k,y)) from continuous_id.prodMk continuous_const)
  have hU : IsOpen U := (A.chart i).open_source.preimage hBase
  have hEq : ∀ᶠ p : K×Vec (Fin n) in nhds (1,A.chart l x),
      p.1⁻¹ • (A.chart l).symm p.2∈(A.chart l).source ∧
      A.chart l (p.1⁻¹ • (A.chart l).symm p.2)=F (p.2,θ p.1) := by
    filter_upwards [hFormula] with p hp
    simpa [τ,hσ] using hp
  exact abstractActualLocalHaarOrbitChartSmooth A μ φ hφ hFaith l x hl θ U hU ho hθOn F hF hEq g hg0 hgC hgS

include G hσ hφ hFaith in
theorem abstractScalarTopologicalStandardModelUpgrade
    [MulAction K (RoundSphereType n)] [ContinuousSMul K (RoundSphereType n)]
    (hn : 3≤n) (hK : AbstractAtlasScalarFlag A)
    (τTime : ℝ) (hτPos : 0<τTime)
    (hτAll : ∀ z : AbstractManifoldUnitState A,AbstractAtlasFirstConjugateAt A (fun r=>G.flow r z) τTime)
    (μ : Measure K) [IsFiniteMeasure μ] [IsOpenPosMeasure μ] [μ.IsMulLeftInvariant]
    (C : M≃ₜ RoundSphereType n)
    (hEquiv : ∀ (g : K) (x : M),C (g • x)=g • C x)
    (hφAct : ∀ g x,(g • x : RoundSphereType n).val=(φ g).val x.val)
    (hTrans : ∀ x y : M,∃ g:K,g • x=y) (x₀ : M) :
    ∃ D : AbstractRoundAtlasDiffeomorphism A,D.base=C := by
  let ρ : K→* (Vec (Fin (n+1))→L[ℝ]Vec (Fin (n+1))) :=
    (Units.coeHom (Vec (Fin (n+1))→L[ℝ]Vec (Fin (n+1)))).comp φ
  have hEq : ∀ g x,(C ((σ g).base x)).val=ρ g (C x).val := by
    intro g x
    change (C ((σ g).base x)).val=(φ g).val (C x).val
    rw [hσ,hEquiv]
    exact hφAct g (C x)
  have hTransR : ∀ x y : RoundSphereType n,∃ g:K,g • x=y := by
    intro x y
    obtain ⟨g,hg⟩ := hTrans (C.symm x) (C.symm y)
    exact ⟨g,by rw [←C.apply_symm_apply x,←hEquiv,hg,C.apply_symm_apply]⟩
  obtain ⟨s,hs,g,hg0,hgC,hgS,hTarget,hT,hReg⟩ :=
    actualStandardOrbitFullRankSmoothSection φ hφ hFaith hφAct hTransR (C x₀)
  obtain ⟨i,hi⟩ := A.cover x₀
  have hSource : ∀ᶠ r in nhds (0:Vec (Fin n)),(σ (g r)).base x₀∈(A.chart i).source := by
    have h : ContinuousAt (fun r : Vec (Fin n)=>g r • x₀) 0 :=
      hgC.continuousAt.smul continuousAt_const
    have hNear : ∀ᶠ r : Vec (Fin n) in nhds 0,g r • x₀∈(A.chart i).source := by
      apply h.eventually
      change (A.chart i).source ∈ nhds (g 0 • x₀)
      rw [hg0,one_smul]
      exact (A.chart i).open_source.mem_nhds hi
    filter_upwards [hNear] with r hr
    rw [hσ]
    exact hr
  have hS : ContDiffAt ℝ ∞ (fun r=>A.chart i ((σ (g r)).base x₀)) 0 := by
    simpa only [hσ] using abstractScalarSmoothGroupOrbit A G σ hσ φ hφ hFaith hn hK τTime hτPos hτAll μ x₀ i hi g hg0 hgC.continuousAt hgS.contDiffAt
  exact abstractActualEquivariantSmoothDiffeomorphismFromOrbitSection A σ ρ C hEq
    (fun x y=>by obtain ⟨g,hg⟩:=hTrans x y;exact ⟨g,by rwa [hσ]⟩)
    g x₀ 0 i s hs hSource
    (by simpa only [hφAct] using hTarget) hS hT hReg

end
end HomogeneousRanders
