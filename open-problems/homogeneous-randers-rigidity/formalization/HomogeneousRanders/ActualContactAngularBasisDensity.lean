import HomogeneousRanders.ActualContactAngularWedge

/-! The ordered radial covector is first in the canonical pair order.
Contraction eliminates it, leaving the ordinary signed angular
volume blade, not an abstract density with unspecified normalization. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators ENNReal

theorem contactInteriorVanishingList {M : Type*} [AddCommGroup M] [Module ℝ M]
    (d : Module.Dual ℝ M) (l : List M) (h : ∀ w∈l,d w=0) :
    contactInterior d (l.map contactExteriorInclusion).prod=0 := by
  induction l with
  | nil => simp [contactInterior]
  | cons w l ih =>
    simp only [List.map_cons,List.prod_cons]
    unfold contactInterior contactExteriorInclusion at *
    rw [CliffordAlgebra.contractLeft_ι_mul,h w List.mem_cons_self,zero_smul,
      ih (by intro x hx;exact h x (List.mem_cons_of_mem _ hx)),mul_zero,sub_zero]

theorem contactInteriorFirstList {M : Type*} [AddCommGroup M] [Module ℝ M]
    (d : Module.Dual ℝ M) (a : M) (l : List M) (ha : d a=1) (h : ∀ w∈l,d w=0) :
    contactInterior d ((a::l).map contactExteriorInclusion).prod=
      (l.map contactExteriorInclusion).prod := by
  simp only [List.map_cons,List.prod_cons]
  have hv := contactInteriorVanishingList d l h
  unfold contactInterior contactExteriorInclusion at hv
  unfold contactInterior contactExteriorInclusion
  rw [CliffordAlgebra.contractLeft_ι_mul,ha,one_smul,
    hv,mul_zero,sub_zero]

def contactAngularOrderedBasis (m : ℕ) :
    Module.Basis (Fin ((m+1)*2)) ℝ (PhaseCovector (m+1)) :=
  (contactPhaseBasis (m+1)).dualBasis.reindex (contactInterleavedIndex (m+1)).symm

theorem contactAngularOrderedBasisRead (m : ℕ) (k : Fin ((m+1)*2)) :
    contactRadiusEval (contactAngularOrderedBasis m k)=if k=0 then 1 else 0 := by
  have hz : contactInterleavedIndex (m+1) (0:Fin ((m+1)*2))=Sum.inr 0 := by
    have he : finProdFinEquiv ((0:Fin (m+1)),(0:Fin 2)) = 0 := by apply Fin.ext; simp [finProdFinEquiv]
    rw [←he,contactInterleavedIndexApply,if_pos rfl]
  unfold contactAngularOrderedBasis
  change ((contactPhaseBasis (m+1)).dualBasis.reindex (contactInterleavedIndex (m+1)).symm k) (phaseBasis (Sum.inr 0))=_
  rw [Module.Basis.reindex_apply,Equiv.symm_symm]
  rw [←contactPhaseBasisRead,←hz,Module.Basis.dualBasis_apply]
  by_cases hk : k=0
  · simp [hk]
  · have hne := (contactInterleavedIndex (m+1)).injective.ne hk
    simp [hk,hne]

theorem contactAngularBasisContraction (m : ℕ) :
    contactInterior contactRadiusEval (ExteriorAlgebra.ιMulti ℝ ((m+1)*2)
      (contactAngularOrderedBasis m))=
      ExteriorAlgebra.ιMulti ℝ (m*2+1)
        (fun k=>contactAngularOrderedBasis m
          ⟨k.val+1,by omega⟩) := by
  rw [ExteriorAlgebra.ιMulti_apply,ExteriorAlgebra.ιMulti_apply]
  let e := contactAngularOrderedBasis m
  have he : List.ofFn e=e 0::List.ofFn (fun k : Fin (m*2+1)=>e
      ⟨k.val+1,by omega⟩) := by
    apply List.ext_get
    · simp
      omega
    · intro k hk hl
      cases k with
      | zero => simp
      | succ k => simp only [List.get_eq_getElem,List.getElem_cons_succ,List.getElem_ofFn]
  let l := List.ofFn (fun k : Fin (m*2+1)=>e ⟨k.val+1,by omega⟩)
  have h0 : contactRadiusEval (e 0) = 1 := by simp [e,contactAngularOrderedBasisRead]
  have ht : ∀ w∈l,contactRadiusEval w=0 := by
    intro w hw
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hw
    rw [contactAngularOrderedBasisRead,if_neg]
    intro h
    have hval := congrArg Fin.val h
    simp at hval
  have hc := contactInteriorFirstList contactRadiusEval (e 0) l h0 ht
  unfold l at hc
  rw [←he,List.map_ofFn,List.map_ofFn] at hc
  exact hc

theorem actualContactAngularDensityWedge {ι : Type*} [Fintype ι] {m : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι (m+1)) (s : ℝ) (hs : s*s=1)
    (q : Vec (Fin (m+1))) (u : Vec (Fin m)) (hq : q∈C.U) :
    let v := contactAngularUnit F C s q u
    let A := fderiv ℝ (contactRadialCoordinateMap F C s) (q,Fin.cons 1 u)
    ∃ c : ℝ,
      contactPulledOne (chartEnergy F C) q v A * (contactPulledTwo (chartEnergy F C) q v A)^m=
        c • ExteriorAlgebra.ιMulti ℝ (m*2+1)
          (fun k=>contactAngularOrderedBasis m ⟨k.val+1,by omega⟩) ∧
      ENNReal.ofReal |c|=(m.factorial:ℝ≥0∞)*contactAngularDensity F C s q u := by
  let v := contactAngularUnit F C s q u
  let A := fderiv ℝ (contactRadialCoordinateMap F C s) (q,Fin.cons 1 u)
  let c : ℝ := (m.factorial:ℝ)*(A.det*(gMatrix (chartEnergy F C) q v).det)
  refine ⟨c,?_,?_⟩
  · have h := actualContactAngularWedgeContraction F C s hs q u hq
    dsimp only at h
    rwa [←show contactAngularOrderedBasis m=
      (contactPhaseBasis (m+1)).dualBasis.reindex (contactInterleavedIndex (m+1)).symm from rfl,
      contactAngularBasisContraction] at h
  · have hB : contactRadialCoordinateMap F C s (q,Fin.cons 1 u)=(q,v) := by
      simp [contactRadialCoordinateMap,v]
    unfold contactAngularDensity actualChartSymplecticDensity c
    dsimp only
    rw [hB,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_mul (abs_nonneg _),ENNReal.ofReal_natCast]

end
end HomogeneousRanders
