import HomogeneousRanders.ActualSphereMetricTransport

/-! The actual chart-linearized normal Jacobi equation and both
positive conjugacy predicates transfer between genuine metrics
related by the sphere pullback. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Set Filter Topology

theorem actualMetricBetweenPulledChartHessian {ι : Type*} [Fintype ι] {n : ℕ}
    (G F : SphereMetric ι) (D : SphereDiffeomorphism ι) (hD : ActualMetricIsometryBetween G F D)
    (C : SphereChart ι n) (q v : Vec (Fin n)) (hq : q∈C.U) :
    gMatrix (chartEnergy G (actualSpherePulledChart D C)) q v=gMatrix (chartEnergy F C) q v := by
  let L := chartEnergy G (actualSpherePulledChart D C)
  let M := chartEnergy F C
  have h : L q=M q := funext (fun w=>actualMetricBetweenPulledChartEnergy G F D hD C q w hq)
  ext i j
  change fderiv ℝ (fun w=>fderiv ℝ (L q) w (localBasis i)) v (localBasis j)=
    fderiv ℝ (fun w=>fderiv ℝ (M q) w (localBasis i)) v (localBasis j)
  rw [h]

/-- The actual fibre Hessian is preserved by the actual tangent
derivative of an arbitrary F-isometry. This follows from the
actual matching coordinate Hessians of a true target/source
chart pair, not an assumed tensor transformation formula. -/
theorem actualMetricBetweenFibreHessian {ι : Type*} [Fintype ι] {n : ℕ}
    (G F : SphereMetric ι) (hAtlas : HasAtlas (ι:=ι) n)
    (D : SphereDiffeomorphism ι) (hD : ActualMetricIsometryBetween G F D)
    (x y u w : Vec ι) (hx : OnSphere x) (hy : Tangent x y) (hyn : y≠0)
    (hu : Tangent x u) (hw : Tangent x w) :
    fibreHessian F.F (D.f x) (fderiv ℝ D.f x y) (fderiv ℝ D.f x u) (fderiv ℝ D.f x w)=
      fibreHessian G.F x y u w := by
  let A := fderiv ℝ D.f x
  obtain ⟨C,q,hq,hxq⟩ := hAtlas (D.f x) (D.intoSphere x hx)
  let C' := actualSpherePulledChart D C
  have hC'x : C'.X q=x := by
    change D.inv (C.X q)=x
    rw [hxq,D.leftInverse x hx]
  have ht (z : Vec ι) (hz : Tangent x z) : Tangent (C.X q) (A z) := by
    rw [hxq]
    exact actualSphereDiffeomorphismDerivativeTangent D x z hx hz
  obtain ⟨v,hv,_⟩ := C.tangentBijective q hq (A y) (ht y hy)
  obtain ⟨a,ha,_⟩ := C.tangentBijective q hq (A u) (ht u hu)
  obtain ⟨b,hb,_⟩ := C.tangentBijective q hq (A w) (ht w hw)
  have hvn : v≠0 := by
    intro h
    rw [h,map_zero] at hv
    have hi := actualSphereDiffeomorphismDerivativeLeftInverse D x y hx hy
    change fderiv ℝ D.inv (D.f x) (A y)=y at hi
    rw [←hv,map_zero] at hi
    exact hyn hi.symm
  have hsource (c : Vec (Fin n)) (z : Vec ι) (hz : Tangent x z)
      (hc : fderiv ℝ C.X q c=A z) : fderiv ℝ C'.X q c=z := by
    change fderiv ℝ (fun p=>D.inv (C.X p)) q c=z
    rw [actualSpherePulledChartDerivative D C q c hq,hxq,hc]
    exact actualSphereDiffeomorphismDerivativeLeftInverse D x z hx hz
  have htarget := actualChartBilinearHessian F C q v a b hq hvn
  rw [hxq,hv,ha,hb] at htarget
  have hsrc := actualChartBilinearHessian G C' q v a b hq hvn
  rw [hC'x,hsource v y hy hv,hsource a u hu ha,hsource b w hw hb] at hsrc
  rw [actualMetricBetweenPulledChartHessian G F D hD C q v hq] at hsrc
  exact htarget.symm.trans hsrc

/-- Direction fields are transported by the actual differential,
with the genuine smoothness and chart-linearized equation. -/
theorem actualMetricBetweenNormalJacobi {ι : Type*} [Fintype ι] {n : ℕ}
    (G F : SphereMetric ι) (hAtlas : HasAtlas (ι:=ι) n)
    (D : SphereDiffeomorphism ι) (hD : ActualMetricIsometryBetween G F D)
    (γ J : ℝ→Vec ι) (hγ : UnitGeodesic n G γ) (hJ : NormalJacobi n G γ J) :
    NormalJacobi n F (fun t=>D.f (γ t)) (fun t=>fderiv ℝ D.f (γ t) (J t)) := by
  let δ := fun t=>D.f (γ t)
  let K := fun t=>fderiv ℝ D.f (γ t) (J t)
  have hδ := actualMetricBetweenUnitGeodesic G F D hD γ hγ
  have hd (t : ℝ) : deriv δ t=fderiv ℝ D.f (γ t) (deriv γ t) :=
    (((D.smoothF.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t
      ((hγ.1.differentiable (by simp) t).hasDerivAt))).deriv
  have hKs : ContDiff ℝ ∞ K :=
    ((D.smoothF.fderiv_right (by simp)).comp hγ.1).clm_apply hJ.1
  refine ⟨hKs,?_,?_⟩
  · intro t
    obtain ⟨hx,hy,hu⟩ := hγ.2.1 t
    obtain ⟨ht,hn⟩ := hJ.2.1 t
    have hyn : deriv γ t≠0 := by
      intro h;rw [h,G.zero _ hx] at hu;norm_num at hu
    refine ⟨actualSphereDiffeomorphismDerivativeTangent D _ _ hx ht,?_⟩
    change fibreHessian F.F (δ t) (deriv δ t) (deriv δ t) (K t)=0
    rw [hd]
    exact (actualMetricBetweenFibreHessian G F hAtlas D hD (γ t) (deriv γ t)
      (deriv γ t) (J t) hx hy hyn hy ht).trans hn
  · intro C t ht
    let C' := actualSpherePulledChart D C
    let q := fun r=>C.Y (δ r)
    let j := fun r=>fderiv ℝ C.Y (δ r) (K r)
    let j' := fun r=>fderiv ℝ C'.Y (γ r) (J r)
    have hx := (hγ.2.1 t).1
    have ht' : γ t∈C'.X '' C'.U := actualPulledChartSourceMem D C (γ t) hx ht
    have hq : q t∈C.U := chartInverseInDomain C _ ht
    obtain ⟨V,hV,himage⟩ := C.relativelyOpen
    have htV : δ t∈V := by rw [himage] at ht;exact ht.1
    have hnear : ∀ᶠ r in nhds t,δ r∈C.X '' C.U := by
      have hC := D.smoothF.continuous.comp hγ.1.continuous
      filter_upwards [hC.continuousAt.eventually (hV.mem_nhds htV)] with r hr
      rw [himage]
      exact ⟨hr,(hδ.2.1 r).1⟩
    have he : j'=ᶠ[nhds t] j := by
      filter_upwards [hnear] with r hr
      have hY := (C.smoothY.contDiffAt (C.YdomainOpen.mem_nhds (C.imageInYdomain hr))).differentiableAt (by simp)
      have hA := (D.smoothF.differentiable (by simp) (γ r)).hasFDerivAt
      have hh := (hY.hasFDerivAt.comp (γ r) hA).fderiv
      exact congrArg (fun B : Vec ι→L[ℝ]Vec (Fin n)=>B (J r)) hh
    have hfirst : deriv j'=ᶠ[nhds t] deriv j := by
      filter_upwards [he.eventuallyEq_nhds] with r hr
      exact hr.deriv_eq
    have hEq := hJ.2.2 C' t ht'
    change deriv (deriv j') t=(-2:ℝ) •
      (fderiv ℝ (fun p=>spray (chartEnergy G C') p (deriv q t)) (q t) (j' t)+
        fderiv ℝ (spray (chartEnergy G C') (q t)) (deriv q t) (deriv j' t)) at hEq
    have hs (p : Vec (Fin n)) (hp : p∈C.U) (w : Vec (Fin n)) :
        spray (chartEnergy G C') p w=spray (chartEnergy F C) p w :=
      actualLocalEnergyEqSpray _ _ C.U C.openU
        (fun r hr v=>actualMetricBetweenPulledChartEnergy G F D hD C r v hr) p w hp
    have hbase : fderiv ℝ (fun p=>spray (chartEnergy G C') p (deriv q t)) (q t)=
        fderiv ℝ (fun p=>spray (chartEnergy F C) p (deriv q t)) (q t) := by
      apply Filter.EventuallyEq.fderiv_eq
      filter_upwards [C.openU.mem_nhds hq] with p hp
      exact hs p hp _
    have hvel : fderiv ℝ (spray (chartEnergy G C') (q t)) (deriv q t)=
        fderiv ℝ (spray (chartEnergy F C) (q t)) (deriv q t) := by
      rw [funext (fun w=>hs (q t) hq w)]
    rw [hfirst.deriv_eq,he.deriv_eq,he.eq_of_nhds,hbase,hvel] at hEq
    exact hEq

theorem actualMetricBetweenConjugate {ι : Type*} [Fintype ι] {n : ℕ}
    (G F : SphereMetric ι) (hAtlas : HasAtlas (ι:=ι) n)
    (D : SphereDiffeomorphism ι) (hD : ActualMetricIsometryBetween G F D)
    (γ : ℝ→Vec ι) (hγ : UnitGeodesic n G γ) (T : ℝ) (h : ConjugateAt n G γ T) :
    ConjugateAt n F (fun t=>D.f (γ t)) T := by
  obtain ⟨J,hJ,hJ0,hJT,hJd⟩ := h
  refine ⟨fun t=>fderiv ℝ D.f (γ t) (J t),
    actualMetricBetweenNormalJacobi G F hAtlas D hD γ J hγ hJ,?_,?_,?_⟩
  · dsimp only; rw [hJ0,map_zero]
  · dsimp only; rw [hJT,map_zero]
  · have hγd := hγ.1.differentiable (by simp) 0
    have hJd' := hJ.1.differentiable (by simp) 0
    have htan := actualTangentFieldDerivativeAtZero γ J 0 hγd hJd' (fun r=>(hJ.2.1 r).1) hJ0
    rw [actualArbitraryIsometryFieldDerivativeAtZero D γ J 0 hγd hJd' hJ0]
    intro hzero
    have h := actualSphereDiffeomorphismDerivativeLeftInverse D (γ 0) (deriv J 0) (hγ.2.1 0).1 htan
    rw [hzero,map_zero] at h
    exact hJd h.symm

theorem actualMetricBetweenConjugateIff {ι : Type*} [Fintype ι] {n : ℕ}
    (G F : SphereMetric ι) (hAtlas : HasAtlas (ι:=ι) n)
    (D : SphereDiffeomorphism ι) (hD : ActualMetricIsometryBetween G F D)
    (γ : ℝ→Vec ι) (hγ : UnitGeodesic n G γ) (T : ℝ) :
    ConjugateAt n F (fun t=>D.f (γ t)) T↔ConjugateAt n G γ T := by
  constructor
  · intro h
    have h' := actualMetricBetweenConjugate F G hAtlas (actualSphereDiffeomorphismInverse D)
      (actualMetricBetweenInverse G F D hD) _ (actualMetricBetweenUnitGeodesic G F D hD γ hγ) T h
    have he : (fun t=>(actualSphereDiffeomorphismInverse D).f (D.f (γ t)))=γ :=
      funext (fun t=>D.leftInverse _ (hγ.2.1 t).1)
    rwa [he] at h'
  · exact actualMetricBetweenConjugate G F hAtlas D hD γ hγ T

theorem actualMetricBetweenFirstConjugateIff {ι : Type*} [Fintype ι] {n : ℕ}
    (G F : SphereMetric ι) (hAtlas : HasAtlas (ι:=ι) n)
    (D : SphereDiffeomorphism ι) (hD : ActualMetricIsometryBetween G F D)
    (γ : ℝ→Vec ι) (hγ : UnitGeodesic n G γ) (T : ℝ) :
    FirstConjugateAt n F (fun t=>D.f (γ t)) T↔FirstConjugateAt n G γ T := by
  unfold FirstConjugateAt
  simp only [actualMetricBetweenConjugateIff G F hAtlas D hD γ hγ]

theorem actualMetricBetweenNormalJacobiIff {ι : Type*} [Fintype ι] {n : ℕ}
    (G F : SphereMetric ι) (hAtlas : HasAtlas (ι:=ι) n)
    (D : SphereDiffeomorphism ι) (hD : ActualMetricIsometryBetween G F D)
    (γ J : ℝ→Vec ι) (hγ : UnitGeodesic n G γ)
    (hJt : ∀ t,Tangent (γ t) (J t)) :
    NormalJacobi n F (fun t=>D.f (γ t)) (fun t=>fderiv ℝ D.f (γ t) (J t))↔
      NormalJacobi n G γ J := by
  constructor
  · intro h
    have h' := actualMetricBetweenNormalJacobi F G hAtlas
      (actualSphereDiffeomorphismInverse D) (actualMetricBetweenInverse G F D hD)
      _ _ (actualMetricBetweenUnitGeodesic G F D hD γ hγ) h
    have he : (fun t=>D.inv (D.f (γ t)))=γ :=
      funext (fun t=>D.leftInverse _ (hγ.2.1 t).1)
    have hJ : (fun t=>fderiv ℝ D.inv (D.f (γ t)) (fderiv ℝ D.f (γ t) (J t)))=J :=
      funext (fun t=>actualSphereDiffeomorphismDerivativeLeftInverse D (γ t) (J t) (hγ.2.1 t).1 (hJt t))
    change NormalJacobi n G (fun t=>D.inv (D.f (γ t)))
      (fun t=>fderiv ℝ D.inv (D.f (γ t)) (fderiv ℝ D.f (γ t) (J t))) at h'
    rwa [he,hJ] at h'
  · exact actualMetricBetweenNormalJacobi G F hAtlas D hD γ J hγ


end
end HomogeneousRanders
