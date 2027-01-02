import HomogeneousRanders.IntrinsicAmbientVectorField

/-! Actual local integral curves in the compact F-unit tangent
locus, with the single intrinsic ambient field. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

theorem actualLocalAmbientIntegralCurve {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hAtlas : HasAtlas (ι:=ι) n)
    (z : Vec ι × Vec ι) (hz : z∈finslerUnitTangentLocus F) :
    ∃ u : ℝ → Vec ι × Vec ι, u 0=z ∧ ∃ ε>0,
      ∀ t∈Set.Ioo (-ε) ε, u t∈finslerUnitTangentLocus F ∧
        HasDerivAt u (intrinsicAmbientField F hAtlas (u t)) t := by
  obtain ⟨C,q,hq,hx⟩ := hAtlas z.1 hz.1
  obtain ⟨Q,V,hQ0,hV0,ε,hε,hcurve⟩ :=
    actualLocalUnitGeodesic F C q z.1 z.2 hq hx hz.2.1 hz.2.2
  let u := fun r => (C.X (Q r),fderiv ℝ C.X (Q r) (V r))
  refine ⟨u,?_,ε,hε,?_⟩
  · change (C.X (Q 0),fderiv ℝ C.X (Q 0) (V 0))=z
    rw [hQ0,hx,hV0]
  · intro t ht
    obtain ⟨hqt,hvt,hqd,hvd,hu,hud⟩ := hcurve t ht
    refine ⟨hu,?_⟩
    have hvel := chartAmbientVelocityDerivative F C Q V t hqt hqd hvd
    have h := hud.prodMk hvel
    have hchart : (u t).1∈C.X '' C.U := ⟨Q t,hqt,rfl⟩
    rw [intrinsicAmbientFieldOnChart F hAtlas C (u t) hu hchart]
    unfold chartAmbientSprayExtension
    change HasDerivAt u (fderiv ℝ C.X (Q t) (V t),
      chartAmbientAcceleration F C (C.Y (C.X (Q t)))
        (fderiv ℝ C.Y (C.X (Q t)) (fderiv ℝ C.X (Q t) (V t)))) t
    rw [C.leftInverse (Q t) hqt,chartDifferentialLeftInverse C (Q t) (V t) hqt]
    exact h

end
end HomogeneousRanders
