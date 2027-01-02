import HomogeneousRanders.AbstractActualRoundPulledChart

/-! The transferred chart is a genuine original SphereChart, with
ambient inverse defined by a stereographic extension on an open
neighbourhood. Its energy is the original actual atlas energy on its
whole open coordinate domain. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I) (D : AbstractRoundAtlasDiffeomorphism A)
  (i : I) (s : ℝ) (hs : s*s=1)
local notation "V" => Vec (Fin (n+1))

def abstractRoundPulledYdomain : Set V :=
  {x∈actualStereoDomain s |
    D.base.symm (actualStereoPointMap s hs (actualStereoY s x))∈(A.chart i).source}

def abstractRoundPulledY (x : V) : Vec (Fin n) :=
  abstractRoundAtlasCoordinate A D.base.symm s hs i (actualStereoY s x)

set_option linter.unusedSectionVars false in
theorem abstractRoundPulledYdomainOpen :
    IsOpen (abstractRoundPulledYdomain A D i s hs) := by
  refine isOpen_iff_mem_nhds.mpr (fun x hx=>?_ )
  have hc := D.base.symm.continuous.continuousAt.comp
    ((actualStereoPointMap_openEmbedding s hs).continuous.continuousAt.comp
      (actualStereoYSmoothAt s x hx.1).continuousAt)
  exact Filter.inter_mem ((actualStereoDomainOpen s).mem_nhds hx.1)
    (hc.eventually ((A.chart i).open_source.mem_nhds hx.2))

set_option linter.unusedSectionVars false in
theorem abstractRoundPulledYsmooth (x : V) (hx : x∈abstractRoundPulledYdomain A D i s hs) :
    ContDiffAt ℝ ∞ (abstractRoundPulledY A D i s hs) x :=
  (D.smoothInv s hs i (actualStereoY s x) hx.2).comp x (actualStereoYSmoothAt s x hx.1)

theorem abstractRoundPulledImage :
    abstractRoundPulledX A D i s '' abstractRoundPulledDomain A D i s =
      abstractRoundPulledYdomain A D i s hs ∩ {x : V | OnSphere x} := by
  ext x
  constructor
  · rintro ⟨q,hq,rfl⟩
    let r := abstractRoundPulledCoord A D i s q
    have hx : actualStereoPointMap s hs r=D.base ((A.chart i).symm q) :=
      Subtype.ext (abstractRoundPulledXFormula A D i s hs q hq)
    refine ⟨⟨actualStereoXDomain s hs r,?_⟩,actualStereoXUnit s hs r⟩
    change D.base.symm (actualStereoPointMap s hs (actualStereoY s (actualStereoX s r)))∈(A.chart i).source
    rw [actualStereoLeftInverse s hs,hx,D.base.symm_apply_apply]
    exact (A.chart i).map_target hq.1
  · rintro ⟨hx,hunit⟩
    let z : RoundSphereType n := ⟨x,hunit⟩
    have hX : actualStereoPointMap s hs (actualStereoY s x)=z :=
      Subtype.ext (actualStereoRightInverse s hs x hunit hx.1)
    let q := A.chart i (D.base.symm z)
    have hi : D.base.symm z∈(A.chart i).source := by
      simpa only [hX] using hx.2
    have hq : q∈abstractRoundPulledDomain A D i s :=
      ⟨(A.chart i).map_source hi,by
        change (D.base ((A.chart i).symm (A.chart i (D.base.symm z)))).val∈_
        rw [(A.chart i).left_inv hi,D.base.apply_symm_apply]
        exact hx.1⟩
    refine ⟨q,hq,?_⟩
    rw [abstractRoundPulledXFormula A D i s hs q hq]
    change (D.base ((A.chart i).symm (A.chart i (D.base.symm z)))).val=x
    rw [(A.chart i).left_inv hi,D.base.apply_symm_apply]

theorem abstractRoundPulledLeftInverse (q : Vec (Fin n))
    (hq : q∈abstractRoundPulledDomain A D i s) :
    abstractRoundPulledY A D i s hs (abstractRoundPulledX A D i s q)=q := by
  unfold abstractRoundPulledY abstractRoundPulledX
  rw [actualStereoLeftInverse s hs]
  exact abstractRoundPulledCoordinateInverse A D i s hs q hq

def abstractRoundPulledSphereChart : SphereChart (Fin (n+1)) n where
  U := abstractRoundPulledDomain A D i s
  X := abstractRoundPulledX A D i s
  Y := abstractRoundPulledY A D i s hs
  openU := abstractRoundPulledDomainOpen A D i s
  sphereImage := fun q _=>actualStereoXUnit s hs (abstractRoundPulledCoord A D i s q)
  smoothX := fun q hq=>((actualStereoXSmooth s).contDiffAt.comp q
    (abstractRoundPulledCoordSmooth A D i s hs q hq)).contDiffWithinAt
  Ydomain := abstractRoundPulledYdomain A D i s hs
  YdomainOpen := abstractRoundPulledYdomainOpen A D i s hs
  imageInYdomain := by
    intro x hx
    rw [abstractRoundPulledImage A D i s hs] at hx
    exact hx.1
  smoothY := fun x hx=>(abstractRoundPulledYsmooth A D i s hs x hx).contDiffWithinAt
  leftInverse := abstractRoundPulledLeftInverse A D i s hs
  rightInverse := by
    rintro x ⟨q,hq,rfl⟩
    rw [abstractRoundPulledLeftInverse A D i s hs q hq]
  relativelyOpen := ⟨abstractRoundPulledYdomain A D i s hs,abstractRoundPulledYdomainOpen A D i s hs,
    abstractRoundPulledImage A D i s hs⟩
  tangentImage := by
    intro q hq w
    rw [abstractRoundPulledXDerivative A D i s hs q w hq]
    exact actualStereoXTangent s hs _ _
  tangentBijective := by
    intro q hq w hw
    let r := abstractRoundPulledCoord A D i s q
    let L := fderiv ℝ (abstractRoundPulledCoord A D i s) q
    let a := fderiv ℝ (actualStereoY s) (actualStereoX s r) w
    obtain ⟨z,hz⟩ := (abstractRoundPulledCoordinateDerivativeBijective A D i s hs q hq).2 a
    have he : fderiv ℝ (abstractRoundPulledX A D i s) q z=w := by
      rw [abstractRoundPulledXDerivative A D i s hs q z hq,hz]
      exact actualStereoDifferentialRightInverse s hs r w hw
    refine ⟨z,he,?_⟩
    intro v hv
    apply (abstractRoundPulledCoordinateDerivativeBijective A D i s hs q hq).1
    have h := congrArg (fderiv ℝ (actualStereoY s) (actualStereoX s r)) (hv.trans he.symm)
    rw [abstractRoundPulledXDerivative A D i s hs q v hq,
      abstractRoundPulledXDerivative A D i s hs q z hq,
      actualStereoDifferentialLeftInverse s hs,actualStereoDifferentialLeftInverse s hs] at h
    exact h

theorem abstractRoundPulledChartEnergy (q w : Vec (Fin n))
    (hq : q∈abstractRoundPulledDomain A D i s) :
    chartEnergy (abstractActualRoundSphereMetric A D) (abstractRoundPulledSphereChart A D i s hs) q w=
      abstractAtlasEnergy A i q w := by
  change (energy (abstractActualRoundSphereMetric A D).F (abstractRoundPulledX A D i s q)
    (fderiv ℝ (abstractRoundPulledX A D i s) q w))=(A.norm i q w)^2/2
  unfold energy
  rw [abstractRoundPulledGauge A D i s hs q w hq]

theorem abstractRoundPulledChartFlag (q w : Vec (Fin n))
    (hq : q∈abstractRoundPulledDomain A D i s) (κ : ℝ) :
    FlagEquation (chartEnergy (abstractActualRoundSphereMetric A D)
      (abstractRoundPulledSphereChart A D i s hs)) q w κ ↔
        FlagEquation (abstractAtlasEnergy A i) q w κ :=
  actualLocalEnergyEqFlag _ _ _ (abstractRoundPulledDomainOpen A D i s)
    (fun p hp v=>abstractRoundPulledChartEnergy A D i s hs p v hp) q w hq κ

theorem abstractRoundPulledChartCover (x : RoundSphereType n) :
    ∃ i : I,∃ s : ℝ,∃ hs : s*s=1, x.val∈
      (abstractRoundPulledSphereChart A D i s hs).X '' (abstractRoundPulledSphereChart A D i s hs).U := by
  obtain ⟨i,hi⟩ := A.cover (D.base.symm x)
  obtain ⟨s,hs,hxs⟩ := actualStereoTwoCover x
  let q := A.chart i (D.base.symm x)
  have hq : q∈abstractRoundPulledDomain A D i s :=
    ⟨(A.chart i).map_source hi,by
      change (D.base ((A.chart i).symm (A.chart i (D.base.symm x)))).val∈_
      rw [(A.chart i).left_inv hi,D.base.apply_symm_apply]
      exact hxs⟩
  refine ⟨i,s,hs,q,hq,?_⟩
  change abstractRoundPulledX A D i s q=x.val
  rw [abstractRoundPulledXFormula A D i s hs q hq]
  change (D.base ((A.chart i).symm (A.chart i (D.base.symm x)))).val=x.val
  rw [(A.chart i).left_inv hi,D.base.apply_symm_apply]

end
end HomogeneousRanders
