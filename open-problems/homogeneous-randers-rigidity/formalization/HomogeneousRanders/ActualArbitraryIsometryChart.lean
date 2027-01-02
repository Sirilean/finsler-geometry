import HomogeneousRanders.ActualNavigationIsometryGeometry
import HomogeneousRanders.ActualMetricRescaling

/-! A genuine arbitrary sphere F-isometry preserves the original
geodesic equation. Pull each target chart back by the actual
inverse diffeomorphism; this supplies an honest source chart,
not a global coordinate chart falsely assumed invariant. Its
coordinate Finsler energy agrees pointwise on its open base
domain, and all canonical derivative and spray data agree there.
The original geodesic equation therefore transfers in every
target chart directly. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Set Filter Topology Function

theorem actualSpherePulledChartDerivative {ι : Type*} [Fintype ι] {n : ℕ}
    (D : SphereDiffeomorphism ι) (C : SphereChart ι n) (q w : Vec (Fin n)) (hq : q∈C.U) :
    fderiv ℝ (fun p=>D.inv (C.X p)) q w=
      fderiv ℝ D.inv (C.X q) (fderiv ℝ C.X q w) := by
  exact congrArg (fun B : Vec (Fin n)→L[ℝ]Vec ι=>B w)
    (((D.smoothInv.differentiable (by simp) (C.X q)).hasFDerivAt.comp q
       ((C.smoothX.contDiffAt (C.openU.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt).fderiv)

/-- Source chart of an arbitrary diffeomorphism, derived using
its true inverses on the sphere and inverse tangent derivatives.
The ambient Y-domain is the actual open preimage under D.f. -/
def actualSpherePulledChart {ι : Type*} [Fintype ι] {n : ℕ}
    (D : SphereDiffeomorphism ι) (C : SphereChart ι n) : SphereChart ι n := by
  let X := fun q=>D.inv (C.X q)
  let Y := fun x=>C.Y (D.f x)
  refine {
    U:=C.U
    X:=X
    Y:=Y
    openU:=C.openU
    sphereImage:=fun q hq=>D.invIntoSphere _ (C.sphereImage q hq)
    smoothX:=D.smoothInv.comp_contDiffOn C.smoothX
    Ydomain:=D.f ⁻¹' C.Ydomain
    YdomainOpen:=C.YdomainOpen.preimage D.smoothF.continuous
    imageInYdomain:=?_
    smoothY:=C.smoothY.comp D.smoothF.contDiffOn (fun _ h=>h)
    leftInverse:=?_
    rightInverse:=?_
    relativelyOpen:=?_
    tangentImage:=?_
    tangentBijective:=?_ }
  · rintro _ ⟨q,hq,rfl⟩
    change D.f (D.inv (C.X q))∈C.Ydomain
    rw [D.rightInverse _ (C.sphereImage q hq)]
    exact C.imageInYdomain ⟨q,hq,rfl⟩
  · intro q hq
    change C.Y (D.f (D.inv (C.X q)))=q
    rw [D.rightInverse _ (C.sphereImage q hq),C.leftInverse _ hq]
  · rintro _ ⟨q,hq,rfl⟩
    change D.inv (C.X (C.Y (D.f (D.inv (C.X q)))))=D.inv (C.X q)
    rw [D.rightInverse _ (C.sphereImage q hq),C.leftInverse _ hq]
  · obtain ⟨V,hV,hCV⟩ := C.relativelyOpen
    refine ⟨D.f ⁻¹' V,hV.preimage D.smoothF.continuous,?_⟩
    ext x
    constructor
    · rintro ⟨q,hq,rfl⟩
      have h : C.X q∈V := by have he : C.X q∈C.X '' C.U := ⟨q,hq,rfl⟩;rw [hCV] at he;exact he.1
      exact ⟨by change D.f (D.inv (C.X q))∈V
                rwa [D.rightInverse _ (C.sphereImage q hq)],
        D.invIntoSphere _ (C.sphereImage q hq)⟩
    · rintro ⟨hv,hx⟩
      have hDx : D.f x∈C.X '' C.U := by rw [hCV];exact ⟨hv,D.intoSphere x hx⟩
      obtain ⟨q,hq,he⟩ := hDx
      exact ⟨q,hq,by change D.inv (C.X q)=x;rw [he,D.leftInverse x hx]⟩
  · intro q hq w
    change Tangent (D.inv (C.X q)) (fderiv ℝ (fun p=>D.inv (C.X p)) q w)
    rw [actualSpherePulledChartDerivative D C q w hq]
    exact actualSphereDiffeomorphismDerivativeTangent (actualSphereDiffeomorphismInverse D)
      (C.X q) _ (C.sphereImage q hq) (C.tangentImage q hq w)
  · intro q hq w hw
    let x := C.X q
    have hx : OnSphere x := C.sphereImage q hq
    let y := D.inv x
    have hy : OnSphere y := D.invIntoSphere x hx
    have hDy : D.f y=x := D.rightInverse x hx
    have hwt : Tangent y w := hw
    have hDwt : Tangent x (fderiv ℝ D.f y w) := by
      rw [←hDy]
      exact actualSphereDiffeomorphismDerivativeTangent D y w hy hwt
    obtain ⟨v,hv,huniq⟩ := C.tangentBijective q hq (fderiv ℝ D.f y w) hDwt
    refine ⟨v,?_,?_⟩
    · change fderiv ℝ X q v=w
      rw [actualSpherePulledChartDerivative D C q v hq,hv,show C.X q=D.f y from hDy.symm]
      exact actualSphereDiffeomorphismDerivativeLeftInverse D y w hy hwt
    · intro u hu
      apply huniq u
      change fderiv ℝ X q u=w at hu
      rw [actualSpherePulledChartDerivative D C q u hq] at hu
      rw [←hu]
      have h := actualSphereDiffeomorphismDerivativeRightInverse D y (fderiv ℝ C.X q u) hy
        (by rw [hDy];exact C.tangentImage q hq u)
      rw [hDy] at h; exact h.symm

theorem actualPulledChartSourceMem {ι : Type*} [Fintype ι] {n : ℕ}
    (D : SphereDiffeomorphism ι) (C : SphereChart ι n) (x : Vec ι)
    (hx : OnSphere x) (ht : D.f x∈C.X '' C.U) :
    x∈(actualSpherePulledChart D C).X '' (actualSpherePulledChart D C).U := by
  obtain ⟨q,hq,he⟩ := ht
  exact ⟨q,hq,by change D.inv (C.X q)=x;rw [he,D.leftInverse x hx]⟩

theorem actualPulledChartEnergyEq {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (D : SphereDiffeomorphism ι) (hD : MetricIsometry F D)
    (C : SphereChart ι n) (q w : Vec (Fin n)) (hq : q∈C.U) :
    chartEnergy F (actualSpherePulledChart D C) q w=chartEnergy F C q w := by
  let x := C.X q
  let y := D.inv x
  let v := fderiv ℝ C.X q w
  have hx : OnSphere x := C.sphereImage q hq
  have hy : OnSphere y := D.invIntoSphere x hx
  have hDy : D.f y=x := D.rightInverse x hx
  have hv : Tangent x v := C.tangentImage q hq w
  have h := actualSphereMetricInverseDerivative F D hD y v hy (by rwa [hDy])
  rw [hDy] at h
  change energy F.F y (fderiv ℝ (fun p=>D.inv (C.X p)) q w)=energy F.F x v
  rw [actualSpherePulledChartDerivative D C q w hq]
  unfold energy
  exact congrArg (fun r : ℝ=>r^2/2) h

/-- Coordinate energies which agree throughout an open base
domain and for all velocities have equal canonical spray there.
This includes the actual partial derivatives rather than a
stipulated transformation law. -/
theorem actualLocalEnergyEqSpray {n : ℕ} (L M : LocalL n)
    (U : Set (Vec (Fin n))) (hU : IsOpen U)
    (h : ∀ q∈U,∀ v,L q v=M q v) (q v : Vec (Fin n)) (hq : q∈U) :
    spray L q v=spray M q v := by
  have hY (p : Vec (Fin n)) (hp : p∈U) (w : Vec (Fin n)) (i : Fin n) :
      dY L p w i=dY M p w i := by
    unfold dY
    rw [funext (h p hp)]
  have hX (i : Fin n) : dX L q v i=dX M q v i := by
    have he : (fun p=>L p v)=ᶠ[nhds q](fun p=>M p v) :=
      Filter.Eventually.mono (hU.mem_nhds hq) (fun p hp=>h p hp v)
    unfold dX
    rw [he.fderiv_eq]
  have hG : gMatrix L q v=gMatrix M q v := by
    ext i j
    unfold gMatrix
    rw [funext (fun w=>hY q hq w i)]
  have hXY (i j : Fin n) : mixedXY L q v i j=mixedXY M q v i j := by
    have he : (fun p=>dY L p v i)=ᶠ[nhds q](fun p=>dY M p v i) :=
      Filter.Eventually.mono (hU.mem_nhds hq) (fun p hp=>hY p hp v i)
    unfold mixedXY
    rw [he.fderiv_eq]
  have hForce : elForce L q v=elForce M q v := by
    funext i
    unfold elForce
    simp only [hX,hXY]
  unfold spray
  rw [hG,hForce]

theorem actualPulledChartSprayEq {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (D : SphereDiffeomorphism ι) (hD : MetricIsometry F D)
    (C : SphereChart ι n) (q v : Vec (Fin n)) (hq : q∈C.U) :
    spray (chartEnergy F (actualSpherePulledChart D C)) q v=spray (chartEnergy F C) q v :=
  actualLocalEnergyEqSpray _ _ C.U C.openU
    (fun p hp v=>actualPulledChartEnergyEq F D hD C p v hp) q v hq

theorem actualPulledChartSprayBaseDerivativeEq {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (D : SphereDiffeomorphism ι) (hD : MetricIsometry F D)
    (C : SphereChart ι n) (q v : Vec (Fin n)) (hq : q∈C.U) :
    fderiv ℝ (fun p=>spray (chartEnergy F (actualSpherePulledChart D C)) p v) q=
      fderiv ℝ (fun p=>spray (chartEnergy F C) p v) q := by
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [C.openU.mem_nhds hq] with p hp
  exact actualPulledChartSprayEq F D hD C p v hp

theorem actualPulledChartSprayVelocityDerivativeEq {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (D : SphereDiffeomorphism ι) (hD : MetricIsometry F D)
    (C : SphereChart ι n) (q v : Vec (Fin n)) (hq : q∈C.U) :
    fderiv ℝ (spray (chartEnergy F (actualSpherePulledChart D C)) q) v=
      fderiv ℝ (spray (chartEnergy F C) q) v := by
  rw [funext (fun w=>actualPulledChartSprayEq F D hD C q w hq)]

/-- An arbitrary original F-isometry maps every actual unit
geodesic to an actual unit geodesic. No constant curvature or
linearity of the isometry is assumed. -/
theorem actualArbitraryIsometryUnitGeodesic {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (D : SphereDiffeomorphism ι) (hD : MetricIsometry F D)
    (γ : ℝ→Vec ι) (hγ : UnitGeodesic n F γ) :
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
    change deriv (deriv q) t=(-2:ℝ) • spray (chartEnergy F C') (q t) (deriv q t) at h
    rw [actualPulledChartSprayEq F D hD C _ _ hq] at h
    exact h

theorem actualArbitraryMetricIsometryInverse {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (D : SphereDiffeomorphism ι) (hD : MetricIsometry F D) :
    MetricIsometry F (actualSphereDiffeomorphismInverse D) := by
  intro x u hx hu
  let y := D.inv x
  have hy := D.invIntoSphere x hx
  have he : D.f y=x := D.rightInverse x hx
  have h := actualSphereMetricInverseDerivative F D hD y u hy (by rwa [he])
  rw [he] at h
  exact h

end
end HomogeneousRanders
