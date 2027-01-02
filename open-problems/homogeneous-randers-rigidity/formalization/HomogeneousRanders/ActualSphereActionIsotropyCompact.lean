import HomogeneousRanders.ActualSphereActionIsotropyLinear

/-! The stabilizer's faithful derivative matrices are compact
and closed in finite-dimensional matrix space. The ambient
coordinate matrix fixes the radial line and restricts to the
actual tangent automorphism. Its compactness is a direct image
of the closed fixed-point locus in the actual jet closure. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped BigOperators ContDiff

def sphereIsotropyJetLocus {n:ℕ} (F:SphereMetric (Fin (n+1))) (x:RoundSphereType n):
    Set (SphereJetField n):=
  actualIsometryJetClosure F ∩ {J|sphereJetValue J x=x.val}

theorem sphereIsotropyJetLocus_compact {n:ℕ} (hn:1<n)
    (F:SphereMetric (Fin (n+1))) (x:RoundSphereType n):
    IsCompact (sphereIsotropyJetLocus F x):=
  (actualIsometryJetClosureCompact hn F).inter_right (isClosed_eq (sphereJetValue_continuous x) continuous_const)

def sphereIsotropyJetColumns {n:ℕ} (x:RoundSphereType n) (J:SphereJetField n):
    Fin (n+1)→Vec (Fin (n+1)):=
  fun i=>(J x).2 i+x.val i • x.val

theorem sphereIsotropyJetColumns_continuous {n:ℕ} (x:RoundSphereType n):
    Continuous (sphereIsotropyJetColumns x):=by
  apply continuous_pi
  intro i
  exact ((continuous_apply i).comp (continuous_snd.comp (continuous_apply x))).add continuous_const

def actualSphereIsotropyColumns {n:ℕ} {F:SphereMetric (Fin (n+1))} {x:RoundSphereType n}
    (A:actualSphereIsotropy F x):Fin (n+1)→Vec (Fin (n+1)):=
  sphereIsotropyJetColumns x (actualIsometryJetField A.val)

theorem actualSphereIsotropyColumns_apply {n:ℕ} {F:SphereMetric (Fin (n+1))} {x:RoundSphereType n}
    (A:actualSphereIsotropy F x) (i:Fin (n+1)):
    actualSphereIsotropyColumns A i=
      fderiv ℝ (actualIsometryRepresentative A.val).f x.val (tangentProjection x.val (localBasis i))+
        x.val i • x.val:=rfl

theorem sphereIsotropyJetLocus_realizes {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F)
    (x:RoundSphereType n):
    sphereIsotropyJetLocus F x=Set.range (fun A:actualSphereIsotropy F x=>actualIsometryJetField A.val):=by
  ext J
  constructor
  · intro hJ
    obtain ⟨A,hA⟩:=actualIsometryJetClosure_realizes hn P hShort J hJ.1
    have hAx:A.val x=x:=by
      apply Subtype.ext
      rw [←actualIsometryJetField_value A x,hA]
      exact hJ.2
    exact ⟨⟨A,hAx⟩,hA⟩
  · rintro ⟨A,rfl⟩
    exact ⟨subset_closure ⟨A.val,rfl⟩,congrArg Subtype.val A.property⟩

theorem actualSphereIsotropyColumns_compact {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F)
    (x:RoundSphereType n):
    IsCompact (Set.range (actualSphereIsotropyColumns (F:=F) (x:=x))):=by
  have h:= (sphereIsotropyJetLocus_compact hn F x).image (sphereIsotropyJetColumns_continuous x)
  rw [sphereIsotropyJetLocus_realizes hn P hShort x,←Set.range_comp] at h
  exact h

theorem actualSphereIsotropyColumns_closed {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F)
    (x:RoundSphereType n):
    IsClosed (Set.range (actualSphereIsotropyColumns (F:=F) (x:=x))):=
  (actualSphereIsotropyColumns_compact hn P hShort x).isClosed

theorem actualSphereIsotropyColumns_injective {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} (hAtlas:HasAtlas (ι:=Fin (n+1)) n) (x:RoundSphereType n):
    Function.Injective (actualSphereIsotropyColumns (F:=F) (x:=x)):=by
  intro A B h
  have he:actualJetCoordinateMap x A.val=actualJetCoordinateMap x B.val:=by
    apply Prod.ext
    · exact congrArg Subtype.val (A.property.trans B.property.symm)
    · funext i
      have H:=congrFun h i
      unfold actualSphereIsotropyColumns sphereIsotropyJetColumns actualIsometryJetField at H
      exact add_right_cancel H
  have hAB:=actualJetCoordinateMap_injective hn F hAtlas x he
  exact Subtype.ext hAB

end
end HomogeneousRanders
