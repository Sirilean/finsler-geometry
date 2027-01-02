import HomogeneousRanders.ActualFirstTimeLocalConstancy
import HomogeneousRanders.ActualExpNoConjugateContradiction
import Mathlib.Analysis.NormedSpace.Connected

/-! At every actual base point a first conjugate direction exists
by the complete no-conjugacy contradiction. The true normalized
punctured tangent space is connected. A fixed positive first
time is characterized by the actual angle being pi, which
makes its level closed; endpoint equality is closed as well.
The actual local constancy theorem makes their joint level open.
Thus the entire original indicatrix has one first time and point. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology Set

theorem actualBoundaryIndicatrixConnected {n : ℕ} (hn : 2≤n)
    (F : SphereMetric (Fin (n+1))) (hAtlas : HasAtlas (ι:=Fin (n+1)) n)
    (x : Vec (Fin (n+1))) (hx : OnSphere x) :
    ConnectedSpace (BoundaryUnitIndicatrix F x) := by
  obtain ⟨C,q,hq,hxC⟩ := hAtlas x hx
  let S := collapseTangentSubmodule x
  let e := actualChartTangentEquiv C q hq x hxC
  have he := e.finrank_eq
  have hdim : 2≤Module.finrank ℝ S := by
    rw [Module.finrank_pi_fintype,Module.finrank_self] at he
    simp at he
    exact he ▸ hn
  have hRank : 1<Module.rank ℝ S := by
    rw [←Module.finrank_eq_rank]
    exact_mod_cast (show 1<Module.finrank ℝ S by omega)
  let N := fun v : S=>(F.F x v.val)⁻¹ • v.val
  let U := ({0}:Set S)ᶜ
  have hU : IsConnected U := isConnected_compl_singleton_of_one_lt_rank hRank 0
  have hN : ContinuousOn N U := by
    intro v hv
    have hvN : v.val≠0 := by
      intro h
      exact hv (Set.mem_singleton_iff.mpr (Subtype.ext h))
    have hf := actualNormFibreSmooth F x v.val hx v.property hvN
    have hp := F.positive _ _ hx v.property hvN
    have hh := (hf.inv (ne_of_gt hp)).smul contDiffAt_id
    exact hh.continuousAt.comp_continuousWithinAt continuous_subtype_val.continuousWithinAt
  have heq : N '' U={v : Vec (Fin (n+1)) | Tangent x v ∧ F.F x v=1} := by
    ext v
    constructor
    · rintro ⟨w,hw,rfl⟩
      have hwn : w.val≠0 := by intro h;exact hw (Set.mem_singleton_iff.mpr (Subtype.ext h))
      have hp := F.positive _ _ hx w.property hwn
      refine ⟨?_,?_⟩
      · unfold N Tangent
        rw [dotSmulRight,show dot x w.val=0 from w.property,mul_zero]
      · unfold N
        rw [F.posHomogeneous _ _ _ hx w.property (inv_pos.mpr hp),inv_mul_cancel₀ (ne_of_gt hp)]
    · intro hv
      have hvN : v≠0 := by intro h;have hf := hv.2;rw [h,F.zero x hx] at hf;norm_num at hf
      refine ⟨⟨v,hv.1⟩,?_,?_⟩
      · intro h;exact hvN (congrArg Subtype.val (Set.mem_singleton_iff.mp h))
      · simp [N,hv.2]
  have hc := hU.image N hN
  rw [heq] at hc
  exact isConnected_iff_connectedSpace.mp hc

theorem actualFirstConjugateDirectionExists {n : ℕ} (hn : 3≤n)
    (F : SphereMetric (Fin (n+1))) (hflag : ScalarFlag n F)
    (P : ActualUnitFlowFamily F hflag.1) (x : Vec (Fin (n+1))) (hx : OnSphere x) :
    ∃ u : BoundaryUnitIndicatrix F x,∃ T,
      FirstConjugateAt n F (fun r=>(P.flow (x,u.val) r).1) T := by
  obtain ⟨u,T,hT,hconj⟩ := actualPositiveConjugateDirectionExists (by omega : 1<n) P x hx
  let γ := fun r=>(P.flow (x,u.val) r).1
  have hz : (x,u.val)∈finslerUnitTangentLocus F := ⟨hx,u.property.1,u.property.2⟩
  have hγ := (P.geodesic _ hz).1
  obtain ⟨f,fp,g,gp,hf0,hfp0,hg0,hgp0,hf,hfp,hg,hgp,hW,hiff⟩ :=
    actualGeneralScalarFundamental F hflag (by omega) γ hγ
  obtain ⟨s,hs⟩ := actualFirstConjugateFromScalarZero F γ g gp hg hg0 hgp0 hiff T hT hconj
  exact ⟨u,s,hs⟩

theorem actualCommonFirstTimeEndpointAtBase {n : ℕ} (hn : 3≤n)
    (F : SphereMetric (Fin (n+1))) (hflag : ScalarFlag n F)
    (P : ActualUnitFlowFamily F hflag.1) (x : Vec (Fin (n+1))) (hx : OnSphere x) :
    ∃ T>0,∃ z : Vec (Fin (n+1)),OnSphere z ∧
      ∀ u : BoundaryUnitIndicatrix F x,
        FirstConjugateAt n F (fun r=>(P.flow (x,u.val) r).1) T ∧
        (P.flow (x,u.val) T).1=z := by
  letI := actualBoundaryIndicatrixConnected (by omega : 2≤n) F hflag.1 x hx
  obtain ⟨u₀,T,hT⟩ := actualFirstConjugateDirectionExists hn F hflag P x hx
  let z := (P.flow (x,u₀.val) T).1
  have hz : OnSphere z := (P.unitInvariant (x,u₀.val) ⟨hx,u₀.property.1,u₀.property.2⟩ T).1
  let R := T+1
  have hR : 0<R := by unfold R;linarith [hT.1]
  obtain ⟨Θ,hΘ,hFam⟩ := actualScalarAngleFamilyOnWindow F hflag (by omega) P R hR
  let A : Set (BoundaryUnitIndicatrix F x) :=
    {u | FirstConjugateAt n F (fun r=>(P.flow (x,u.val) r).1) T ∧
      (P.flow (x,u.val) T).1=z}
  have hEq : A={u : BoundaryUnitIndicatrix F x | Θ (T,(x,u.val))=Real.pi} ∩
      {u : BoundaryUnitIndicatrix F x | (P.flow (x,u.val) T).1=z} := by
    ext u
    have hu : (x,u.val)∈finslerUnitTangentLocus F := ⟨hx,u.property.1,u.property.2⟩
    obtain ⟨θ,hθ0,hθ,hreg⟩ := hFam (x,u.val) hu
    have hTR : T∈Ioo (-R) R := ⟨by unfold R;linarith [hT.1],by unfold R;linarith⟩
    have hiff := actualFirstConjugateAnglePi F hflag (by omega) _
      (P.geodesic (x,u.val) hu).1 θ hθ0 hθ T
    change (FirstConjugateAt n F (fun r=>(P.flow (x,u.val) r).1) T ∧ _) ↔
      (Θ (T,(x,u.val))=Real.pi ∧ _)
    rw [hiff,hreg T hTR]
    simp [hT.1]
  have hAc : IsClosed A := by
    rw [hEq]
    apply IsClosed.inter
    · exact isClosed_eq (hΘ.continuous.comp (continuous_const.prodMk
        (continuous_const.prodMk continuous_subtype_val))) continuous_const
    · exact isClosed_eq (continuous_fst.comp ((P.initialSmooth T).continuous.comp
        (continuous_const.prodMk continuous_subtype_val))) continuous_const
  have hAo : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    have hh := actualFirstTimeAndEndpointLocallyConstant hn F hflag P x u.val hx
      u.property.1 u.property.2 T hu.1
    have he := continuous_subtype_val.continuousAt.eventually hh
    filter_upwards [he] with v hv
    obtain ⟨hvt,hvz⟩ := hv ⟨hx,v.property.1,v.property.2⟩
    exact ⟨hvt,hvz.trans hu.2⟩
  have hAU : A=Set.univ := by
    rcases isClopen_iff.mp (show IsClopen A from ⟨hAc,hAo⟩) with h|h
    · have hu : u₀∈A := ⟨hT,rfl⟩
      rw [h] at hu
      exact False.elim hu
    · exact h
  refine ⟨T,hT.1,z,hz,?_⟩
  intro u
  have h : u∈A := by rw [hAU];exact mem_univ _
  exact h

end
end HomogeneousRanders
