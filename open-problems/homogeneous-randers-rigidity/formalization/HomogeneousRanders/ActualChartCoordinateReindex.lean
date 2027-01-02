import HomogeneousRanders.ActualCoordinateReindex

/-! Transport every admissible sphere chart through the exact
coordinate permutation. The original chart energy is literally
equal as a function of the same local coordinates, hence all
spray and flag expressions retain their original definitions. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology Set

theorem actualVecReindexSymm {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι≃κ) :
    actualVecReindex e.symm=(actualVecReindex e).symm := by ext x i;rfl

def actualReindexChart {ι κ : Type*} [Fintype ι] [Fintype κ] {n : ℕ}
    (e : ι≃κ) (C : SphereChart ι n) : SphereChart κ n := by
  let A := actualVecReindex e
  have hSphere : ∀ x,OnSphere (A x)↔OnSphere x := by intro x;unfold OnSphere;rw [actualVecReindexDot]
  have hTang : ∀ x y,Tangent (A x) (A y)↔Tangent x y := by intro x y;unfold Tangent;rw [actualVecReindexDot]
  have hDX : ∀ q v,fderiv ℝ (A ∘ C.X) q v=A (fderiv ℝ C.X q v) := by
    intro q v
    rw [actualFderivPostCLE A C.X q]
    rfl
  refine { U:=C.U
           X:=A ∘ C.X
           Y:=C.Y ∘ A.symm
           openU:=C.openU
           sphereImage:=fun q hq=>(hSphere _).mpr (C.sphereImage q hq)
           smoothX:=A.contDiff.comp_contDiffOn C.smoothX
           Ydomain:=A.symm ⁻¹' C.Ydomain
           YdomainOpen:=C.YdomainOpen.preimage A.symm.continuous
           imageInYdomain:=?_
           smoothY:=C.smoothY.comp A.symm.contDiff.contDiffOn (fun x hx=>hx)
           leftInverse:=?_
           rightInverse:=?_
           relativelyOpen:=?_
           tangentImage:=?_
           tangentBijective:=?_ }
  · rintro x ⟨q,hq,rfl⟩
    change A.symm (A (C.X q))∈C.Ydomain
    rw [A.symm_apply_apply]
    exact C.imageInYdomain ⟨q,hq,rfl⟩
  · intro q hq
    change C.Y (A.symm (A (C.X q)))=q
    rw [A.symm_apply_apply,C.leftInverse q hq]
  · rintro x ⟨q,hq,rfl⟩
    change A (C.X (C.Y (A.symm (A (C.X q)))))=A (C.X q)
    rw [A.symm_apply_apply,C.leftInverse q hq]
  · obtain ⟨V,hVo,hV⟩ := C.relativelyOpen
    refine ⟨A.symm ⁻¹' V,hVo.preimage A.symm.continuous,?_⟩
    ext x
    constructor
    · rintro ⟨q,hq,rfl⟩
      have hh : C.X q∈V∩{x | OnSphere x} := by rw [←hV];exact ⟨q,hq,rfl⟩
      exact ⟨by simpa using hh.1,(hSphere _).mpr hh.2⟩
    · intro hx
      have hs : OnSphere (A.symm x) := (hSphere (A.symm x)).mp (by simpa using hx.2)
      have he : A.symm x∈C.X '' C.U := by rw [hV];exact ⟨hx.1,hs⟩
      obtain ⟨q,hq,hqE⟩ := he
      exact ⟨q,hq,by change A (C.X q)=x;rw [hqE,A.apply_symm_apply]⟩
  · intro q hq v
    rw [hDX]
    exact (hTang _ _).mpr (C.tangentImage q hq v)
  · intro q hq w hw
    have hw' : Tangent (C.X q) (A.symm w) := (hTang _ _).mp (by simpa using hw)
    obtain ⟨v,hv,huniq⟩ := C.tangentBijective q hq (A.symm w) hw'
    change fderiv ℝ C.X q v=A.symm w at hv
    refine ⟨v,by change fderiv ℝ (⇑A ∘ C.X) q v=w; rw [hDX,hv,A.apply_symm_apply],?_⟩
    intro u hu
    apply huniq
    change fderiv ℝ (⇑A ∘ C.X) q u=w at hu
    rw [hDX] at hu
    exact A.injective (by simpa using hu)

theorem actualReindexChartEnergy {ι κ : Type*} [Fintype ι] [Fintype κ] {n : ℕ}
    (F : SphereMetric ι) (e : ι≃κ) (C : SphereChart ι n) :
    chartEnergy (actualReindexedMetric F e) (actualReindexChart e C)=chartEnergy F C := by
  funext q v
  let A := actualVecReindex e
  change energy F.F (A.symm (A (C.X q))) (A.symm (fderiv ℝ (A ∘ C.X) q v))=
    energy F.F (C.X q) (fderiv ℝ C.X q v)
  rw [actualFderivPostCLE A C.X q]
  simp

theorem actualReindexChartEnergyBack {ι κ : Type*} [Fintype ι] [Fintype κ] {n : ℕ}
    (F : SphereMetric ι) (e : ι≃κ) (D : SphereChart κ n) :
    chartEnergy F (actualReindexChart e.symm D)=chartEnergy (actualReindexedMetric F e) D := by
  funext q v
  let A := actualVecReindex e
  change energy F.F (actualVecReindex e.symm (D.X q))
    (fderiv ℝ (actualVecReindex e.symm ∘ D.X) q v)=
      energy F.F (A.symm (D.X q)) (A.symm (fderiv ℝ D.X q v))
  rw [actualFderivPostCLE,actualVecReindexSymm]
  rfl

theorem actualReindexAtlas {ι κ : Type*} [Fintype ι] [Fintype κ] {n : ℕ}
    (e : ι≃κ) (hA : HasAtlas (ι:=ι) n) : HasAtlas (ι:=κ) n := by
  intro x hx
  let A := actualVecReindex e
  have hxs : OnSphere (A.symm x) := by
    have h := actualVecReindexDot e (A.symm x) (A.symm x)
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    exact h.symm.trans hx
  obtain ⟨C,q,hq,hqx⟩ := hA _ hxs
  exact ⟨actualReindexChart e C,q,hq,by change A (C.X q)=x;rw [hqx,A.apply_symm_apply]⟩

theorem actualReindexScalarFlag {ι κ : Type*} [Fintype ι] [Fintype κ] {n : ℕ}
    (F : SphereMetric ι) (e : ι≃κ) (hS : ScalarFlag n F) :
    ScalarFlag n (actualReindexedMetric F e) := by
  refine ⟨actualReindexAtlas e hS.1,?_⟩
  intro D q v hq hv
  rw [←actualReindexChartEnergyBack]
  exact hS.2 (actualReindexChart e.symm D) q v hq hv

theorem actualReindexConstantFlag {ι κ : Type*} [Fintype ι] [Fintype κ] {n : ℕ}
    (F : SphereMetric ι) (e : ι≃κ) (c : ℝ) (hK : ConstantFlag n F c) :
    ConstantFlag n (actualReindexedMetric F e) c := by
  refine ⟨actualReindexAtlas e hK.1,?_⟩
  intro D q v hq hv
  rw [←actualReindexChartEnergyBack]
  exact hK.2 (actualReindexChart e.symm D) q v hq hv

end
end HomogeneousRanders
