import HomogeneousRanders.ActualSpherePullbackMetric
import HomogeneousRanders.ActualArbitraryIsometryJacobi

/-! Coordinate transport between two genuine metrics via an
arbitrary smooth sphere diffeomorphism. Equality of actual
coordinate energies on an open chart gives equality of all
derivative terms in the canonical curvature, so geodesic and
scalar/constant flag transport are proved directly. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff BigOperators
open Filter Topology Set Function
variable {ι : Type*} [Fintype ι] {n : ℕ}

def ActualMetricIsometryBetween (G F : SphereMetric ι)
    (D : SphereDiffeomorphism ι) : Prop :=
  ∀ x u,OnSphere x→Tangent x u→
    F.F (D.f x) (fderiv ℝ D.f x u)=G.F x u

theorem actualPullbackMetricIsometry (F : SphereMetric ι) (D : SphereDiffeomorphism ι) :
    ActualMetricIsometryBetween (actualSpherePullbackMetric F D) F D := by
  intro x u hx hu
  exact (actualSpherePullbackExtensionAtTangent F D x u hx hu).symm

theorem actualMetricBetweenInverse (G F : SphereMetric ι) (D : SphereDiffeomorphism ι)
    (hD : ActualMetricIsometryBetween G F D) :
    ActualMetricIsometryBetween F G (actualSphereDiffeomorphismInverse D) := by
  intro x u hx hu
  let y := D.inv x
  have hy := D.invIntoSphere x hx
  have hDy : D.f y=x := D.rightInverse x hx
  have ht := actualSphereDiffeomorphismDerivativeTangent (actualSphereDiffeomorphismInverse D) x u hx hu
  have h := hD y (fderiv ℝ D.inv x u) hy ht
  have he := actualSphereDiffeomorphismDerivativeRightInverse D y u hy (by rwa [hDy])
  rw [hDy] at he h
  rw [he] at h
  exact h.symm

theorem actualMetricBetweenPulledChartEnergy (G F : SphereMetric ι) (D : SphereDiffeomorphism ι)
    (hD : ActualMetricIsometryBetween G F D)
    (C : SphereChart ι n) (q w : Vec (Fin n)) (hq : q∈C.U) :
    chartEnergy G (actualSpherePulledChart D C) q w=chartEnergy F C q w := by
  let x := C.X q
  let y := D.inv x
  let v := fderiv ℝ C.X q w
  have hx : OnSphere x := C.sphereImage q hq
  have hy : OnSphere y := D.invIntoSphere x hx
  have hDy : D.f y=x := D.rightInverse x hx
  have hv : Tangent x v := C.tangentImage q hq w
  have htan := actualSphereDiffeomorphismDerivativeTangent (actualSphereDiffeomorphismInverse D) x v hx hv
  have he := actualSphereDiffeomorphismDerivativeRightInverse D y v hy (by rwa [hDy])
  rw [hDy] at he
  have h := hD y (fderiv ℝ D.inv x v) hy htan
  rw [hDy,he] at h
  change energy G.F y (fderiv ℝ (fun p=>D.inv (C.X p)) q w)=energy F.F x v
  rw [actualSpherePulledChartDerivative D C q w hq]
  unfold energy
  exact congrArg (fun a : ℝ=>a^2/2) h.symm

theorem actualLocalEnergyEqCurvature {d : ℕ} (L M : LocalL d)
    (U : Set (Vec (Fin d))) (hU : IsOpen U)
    (h : ∀ q∈U,∀ v,L q v=M q v) (q v : Vec (Fin d)) (hq : q∈U) :
    curvatureMatrix L q v=curvatureMatrix M q v := by
  have hS (p : Vec (Fin d)) (hp : p∈U) (w : Vec (Fin d)) :
      spray L p w=spray M p w :=
    actualLocalEnergyEqSpray L M U hU h p w hp
  have hY (p : Vec (Fin d)) (hp : p∈U) (w : Vec (Fin d)) (i j : Fin d) :
      dY (sprayComp L i) p w j=dY (sprayComp M i) p w j := by
    unfold dY sprayComp
    rw [show (fun z=>spray L p z i)=(fun z=>spray M p z i) from funext (fun z=>congrFun (hS p hp z) i)]
  have hX (i j : Fin d) :
      dX (sprayComp L i) q v j=dX (sprayComp M i) q v j := by
    unfold dX sprayComp
    have he : (fun p=>spray L p v i)=ᶠ[nhds q](fun p=>spray M p v i) :=
      Filter.Eventually.mono (hU.mem_nhds hq) (fun p hp=>congrFun (hS p hp v) i)
    rw [he.fderiv_eq]
  have hXY (i j k : Fin d) :
      dX (fun p w=>dY (sprayComp L i) p w j) q v k=
      dX (fun p w=>dY (sprayComp M i) p w j) q v k := by
    unfold dX
    have he : (fun p=>dY (sprayComp L i) p v j)=ᶠ[nhds q](fun p=>dY (sprayComp M i) p v j) :=
      Filter.Eventually.mono (hU.mem_nhds hq) (fun p hp=>hY p hp v i j)
    rw [he.fderiv_eq]
  have hYY (i j k : Fin d) :
      dY (fun p w=>dY (sprayComp L i) p w j) q v k=
      dY (fun p w=>dY (sprayComp M i) p w j) q v k := by
    simp only [dY] at hY ⊢
    rw [show (fun w=>fderiv ℝ (sprayComp L i q) w (localBasis j))=(fun w=>fderiv ℝ (sprayComp M i q) w (localBasis j)) from
      funext (fun w=>hY q hq w i j)]
  ext i j
  unfold curvatureMatrix
  simp only [hX,hXY,hYY,hY q hq,hS q hq]

theorem actualLocalEnergyEqFlag {d : ℕ} (L M : LocalL d)
    (U : Set (Vec (Fin d))) (hU : IsOpen U)
    (h : ∀ q∈U,∀ v,L q v=M q v) (q v : Vec (Fin d)) (hq : q∈U) (κ : ℝ) :
    FlagEquation L q v κ ↔ FlagEquation M q v κ := by
  have hG : gMatrix L q v=gMatrix M q v := by
    have hf : L q=M q := funext (h q hq)
    ext i j
    unfold gMatrix dY
    rw [hf]
  have hR := actualLocalEnergyEqCurvature L M U hU h q v hq
  unfold FlagEquation
  rw [hG,hR,h q hq v]

theorem actualMetricBetweenFlagAtPulledChart (G F : SphereMetric ι)
    (D : SphereDiffeomorphism ι) (hD : ActualMetricIsometryBetween G F D)
    (C : SphereChart ι n) (q v : Vec (Fin n)) (hq : q∈C.U) (κ : ℝ) :
    FlagEquation (chartEnergy G (actualSpherePulledChart D C)) q v κ ↔
      FlagEquation (chartEnergy F C) q v κ :=
  actualLocalEnergyEqFlag _ _ C.U C.openU
    (fun p hp w=>actualMetricBetweenPulledChartEnergy G F D hD C p w hp) q v hq κ

theorem actualMetricBetweenAtlas (D : SphereDiffeomorphism ι)
    (hA : HasAtlas (ι:=ι) n) : HasAtlas (ι:=ι) n := by
  intro x hx
  obtain ⟨C,q,hq,hC⟩ := hA (D.f x) (D.intoSphere x hx)
  refine ⟨actualSpherePulledChart D C,q,hq,?_⟩
  change D.inv (C.X q)=x
  rw [hC,D.leftInverse x hx]

theorem actualMetricBetweenConstantFlag (G F : SphereMetric ι)
    (D : SphereDiffeomorphism ι) (hD : ActualMetricIsometryBetween G F D) (κ : ℝ) :
    ConstantFlag n G κ→ConstantFlag n F κ := by
  intro h
  refine ⟨actualMetricBetweenAtlas (actualSphereDiffeomorphismInverse D) h.1,?_⟩
  intro C q v hq hv
  exact (actualMetricBetweenFlagAtPulledChart G F D hD C q v hq κ).1
    (h.2 (actualSpherePulledChart D C) q v hq hv)

theorem actualMetricBetweenScalarFlag (G F : SphereMetric ι)
    (D : SphereDiffeomorphism ι) (hD : ActualMetricIsometryBetween G F D) :
    ScalarFlag n G→ScalarFlag n F := by
  intro h
  refine ⟨actualMetricBetweenAtlas (actualSphereDiffeomorphismInverse D) h.1,?_⟩
  intro C q v hq hv
  obtain ⟨κ,hκ⟩ := h.2 (actualSpherePulledChart D C) q v hq hv
  exact ⟨κ,(actualMetricBetweenFlagAtPulledChart G F D hD C q v hq κ).1 hκ⟩

theorem actualMetricBetweenUnitGeodesic (G F : SphereMetric ι)
    (D : SphereDiffeomorphism ι) (hD : ActualMetricIsometryBetween G F D)
    (γ : ℝ→Vec ι) (hγ : UnitGeodesic n G γ) :
    UnitGeodesic n F (fun t=>D.f (γ t)) := by
  let δ := fun t=>D.f (γ t)
  have hd (t : ℝ) : deriv δ t=fderiv ℝ D.f (γ t) (deriv γ t) :=
    (((D.smoothF.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t
      ((hγ.1.differentiable (by simp) t).hasDerivAt))).deriv
  refine ⟨D.smoothF.comp hγ.1,?_,?_⟩
  · intro t
    obtain ⟨hx,hy,hu⟩ := hγ.2.1 t
    rw [show deriv (fun t=>D.f (γ t)) t=deriv δ t from rfl,hd]
    exact ⟨D.intoSphere _ hx,actualSphereDiffeomorphismDerivativeTangent D _ _ hx hy,
      (hD _ _ hx hy).trans hu⟩
  · intro C t ht
    let C' := actualSpherePulledChart D C
    have hx := (hγ.2.1 t).1
    have ht' : γ t∈C'.X '' C'.U := actualPulledChartSourceMem D C (γ t) hx ht
    have h := hγ.2.2 C' t ht'
    let q := fun r=>C.Y (δ r)
    have hq : q t∈C.U := chartInverseInDomain C _ ht
    change deriv (deriv q) t=(-2:ℝ) • spray (chartEnergy F C) (q t) (deriv q t)
    change deriv (deriv q) t=(-2:ℝ) • spray (chartEnergy G C') (q t) (deriv q t) at h
    have hs := actualLocalEnergyEqSpray (chartEnergy G C') (chartEnergy F C) C.U C.openU
      (fun p hp w=>actualMetricBetweenPulledChartEnergy G F D hD C p w hp) (q t) (deriv q t) hq
    rw [hs] at h
    exact h

theorem actualPullbackConstantFlagIff (F : SphereMetric ι) (D : SphereDiffeomorphism ι) (κ : ℝ) :
    ConstantFlag n (actualSpherePullbackMetric F D) κ ↔ ConstantFlag n F κ := by
  exact ⟨actualMetricBetweenConstantFlag _ _ D (actualPullbackMetricIsometry F D) κ,
    actualMetricBetweenConstantFlag _ _ (actualSphereDiffeomorphismInverse D)
      (actualMetricBetweenInverse _ _ D (actualPullbackMetricIsometry F D)) κ⟩

theorem actualPullbackScalarFlagIff (F : SphereMetric ι) (D : SphereDiffeomorphism ι) :
    ScalarFlag n (actualSpherePullbackMetric F D) ↔ ScalarFlag n F := by
  exact ⟨actualMetricBetweenScalarFlag _ _ D (actualPullbackMetricIsometry F D),
    actualMetricBetweenScalarFlag _ _ (actualSphereDiffeomorphismInverse D)
      (actualMetricBetweenInverse _ _ D (actualPullbackMetricIsometry F D))⟩

theorem actualPullbackUnitGeodesicIff (F : SphereMetric ι) (D : SphereDiffeomorphism ι)
    (γ : ℝ→Vec ι) (hγS : ∀ t,OnSphere (γ t)) :
    UnitGeodesic n (actualSpherePullbackMetric F D) γ↔
      UnitGeodesic n F (fun t=>D.f (γ t)) := by
  constructor
  · exact actualMetricBetweenUnitGeodesic _ _ D (actualPullbackMetricIsometry F D) γ
  · intro h
    have hh := actualMetricBetweenUnitGeodesic _ _ (actualSphereDiffeomorphismInverse D)
      (actualMetricBetweenInverse _ _ D (actualPullbackMetricIsometry F D)) (fun t=>D.f (γ t)) h
    have he : (fun t=>D.inv (D.f (γ t)))=γ := funext (fun t=>D.leftInverse _ (hγS t))
    exact he ▸ hh

end
end HomogeneousRanders
