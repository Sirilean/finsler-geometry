import HomogeneousRanders.AbstractCanonicalHomogeneity
import HomogeneousRanders.ActualCurvatureSymmetry
import HomogeneousRanders.CanonicalRadialCurvature

/-! General Finsler chart curvature: the genuine local Euler--Lagrange
and spray coefficient identities imply metric compatibility,
curvature self-adjointness and the radial kernel. The derivations
are the existing canonical local calculations, using the actual
abstract Finsler atlas energy regularity and strong convexity. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff BigOperators
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)

theorem abstractAtlasSprayMetricForce (c : I)
    (q v : Vec (Fin n)) (hq : q∈(A.chart c).target) (hv : v≠0) :
    (2:ℝ) • matrixAct (gMatrix (abstractAtlasEnergy A c) q v) (spray (abstractAtlasEnergy A c) q v)=
      elForce (abstractAtlasEnergy A c) q v := by
  have _baseHausdorff : T2Space M := inferInstance
  let L := abstractAtlasEnergy A c
  have h := sprayForceIdentity L q v (abstractAtlasHessianDet A c q v hq hv)
  rw [matrixActSmulVector] at h
  funext i
  have he := congrFun h i
  change (-2:ℝ)*matrixAct (gMatrix L q v) (spray L q v) i= -elForce L q v i at he
  change (2:ℝ)*matrixAct (gMatrix L q v) (spray L q v) i=elForce L q v i
  linarith


theorem abstractAtlasConnectionMetricIdentity (c : I)
    (q v : Vec (Fin n)) (hq : q∈(A.chart c).target) (hv : v≠0) :
    (2:ℝ) • (gMatrix (abstractAtlasEnergy A c) q v*sprayVerticalMatrix (abstractAtlasEnergy A c) q v)=
      chartMetricRate (abstractAtlasEnergy A c) q v+
      chartMixedMatrix (abstractAtlasEnergy A c) q v-
      (chartMixedMatrix (abstractAtlasEnergy A c) q v).transpose := by
  let L := abstractAtlasEnergy A c
  have hL := abstractAtlasEnergySmooth A c q v hq hv
  have hSpray := abstractAtlasSpraySmooth A c q v hq hv
  ext i j
  let w := fun t : ℝ => v+t • localBasis j
  have hline := affineHasDerivAt v (localBasis j) 0
  have hhold : ∀ f : LocalL n, ContDiffAt ℝ ∞ (Function.uncurry f) (q,v) →
      HasDerivAt (fun t : ℝ => f q (w t)) (dY f q v j) 0 := by
    intro f hf
    have hmap : ContDiffAt ℝ ∞ (fun a : Vec (Fin n) => (q,a)) v := by fun_prop
    have hd := ((hf.comp v hmap).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hline (by simp)
    simpa [w,dY] using hd
  have hg : ∀ k, HasDerivAt (fun t : ℝ => gMatrix L q (w t) i k)
      (dY (fun a b => gMatrix L a b i k) q v j) 0 :=
    fun k => hhold (fun a b => gMatrix L a b i k) (localGMatrixEntriesSmooth L q v hL i k)
  have hs : ∀ k, HasDerivAt (fun t : ℝ => spray L q (w t) k)
      (dY (sprayComp L k) q v j) 0 :=
    fun k => hhold (sprayComp L k) ((contDiffAt_pi.1 hSpray) k)
  have hsum := (HasDerivAt.fun_sum (u:=Finset.univ) (fun k _ => (hg k).mul (hs k))).const_mul 2
  have hforce := actualForceVelocityDerivative L q v hL i j
  have hnear : ∀ᶠ t : ℝ in nhds 0, w t≠0 := by
    have hc : Continuous w := by unfold w; fun_prop
    exact hc.continuousAt.eventually (isOpen_compl_singleton.mem_nhds (by simpa [w] using hv))
  have hevent : (fun t : ℝ => elForce L q (w t) i) =ᶠ[nhds 0]
      (fun t => 2*∑ k, gMatrix L q (w t) i k*spray L q (w t) k) := by
    filter_upwards [hnear] with t ht
    have h := congrFun (abstractAtlasSprayMetricForce A c q (w t) hq ht) i
    exact h.symm
  have he := hsum.unique (hforce.congr_of_eventuallyEq hevent.symm)
  simp only [w,zero_smul,add_zero,Finset.sum_add_distrib] at he
  have he' : (∑ k, dY (fun a b => gMatrix L a b i k) q v j*spray L q v k)=
      ∑ k, dY (fun a b => gMatrix L a b i j) q v k*spray L q v k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [(actualGDerivativeSymmetry L q v hL i j k).2]
  rw [he'] at he
  change 2*(∑ k, gMatrix L q v i k*dY (sprayComp L k) q v j)=
    ((∑ k, dX (fun a b => gMatrix L a b i j) q v k*v k)-
      ∑ k, 2*dY (fun a b => gMatrix L a b i j) q v k*spray L q v k)+
      mixedXY L q v i j-mixedXY L q v j i
  have h2 : (∑ k, 2*dY (fun a b => gMatrix L a b i j) q v k*spray L q v k)=
      2*∑ k, dY (fun a b => gMatrix L a b i j) q v k*spray L q v k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [h2]
  linarith

theorem abstractAtlasMetricSymmetric (c : I)
    (q v : Vec (Fin n)) (hq : q∈(A.chart c).target) (hv : v≠0) :
    (gMatrix (abstractAtlasEnergy A c) q v).transpose=gMatrix (abstractAtlasEnergy A c) q v := by
  have _baseHausdorff : T2Space M := inferInstance
  ext i j
  exact localVelocityHessianSymm (abstractAtlasEnergy A c) q v j i
    (abstractAtlasEnergySmooth A c q v hq hv)

theorem abstractAtlasMetricRateSymmetric (c : I)
    (q v : ℝ → Vec (Fin n)) (t : ℝ)
    (hqt : q t∈(A.chart c).target) (hvt : v t≠0)
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v ((-2:ℝ) • spray (abstractAtlasEnergy A c) (q t) (v t)) t) :
    (chartMetricRate (abstractAtlasEnergy A c) (q t) (v t)).transpose=
      chartMetricRate (abstractAtlasEnergy A c) (q t) (v t) := by
  have _baseHausdorff : T2Space M := inferInstance
  let L := abstractAtlasEnergy A c
  have hL := abstractAtlasEnergySmooth A c (q t) (v t) hqt hvt
  have hnearQ : ∀ᶠ s in nhds t, q s∈(A.chart c).target :=
    hq.continuousAt.eventually ((A.chart c).open_target.mem_nhds hqt)
  have hnearV : ∀ᶠ s in nhds t, v s≠0 :=
    hv.continuousAt.eventually (isOpen_compl_singleton.mem_nhds hvt)
  ext i j
  have h1 := chartMetricEntryAlongGeodesic L q v t i j hq hv hL
  have h2 := chartMetricEntryAlongGeodesic L q v t j i hq hv hL
  have he : (fun s => gMatrix L (q s) (v s) i j)=ᶠ[nhds t]
      (fun s => gMatrix L (q s) (v s) j i) := by
    filter_upwards [hnearQ,hnearV] with s hsQ hsV
    exact localVelocityHessianSymm L (q s) (v s) i j
      (abstractAtlasEnergySmooth A c (q s) (v s) hsQ hsV)
  exact h2.unique (h1.congr_of_eventuallyEq he.symm)

theorem abstractAtlasMetricAlongGeodesic (c : I)
    (q v : ℝ → Vec (Fin n)) (t : ℝ)
    (hqt : q t∈(A.chart c).target) (hvt : v t≠0)
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v ((-2:ℝ) • spray (abstractAtlasEnergy A c) (q t) (v t)) t) :
    let L := abstractAtlasEnergy A c
    let G := gMatrix L (q t) (v t)
    let N := sprayVerticalMatrix L (q t) (v t)
    N.transpose*G+G*N=chartMetricRate L (q t) (v t) := by
  exact metricCompatibilityFromLinearizedEL _ _ _ _
    (abstractAtlasMetricSymmetric A c (q t) (v t) hqt hvt)
    (abstractAtlasMetricRateSymmetric A c q v t hqt hvt hq hv)
    (abstractAtlasConnectionMetricIdentity A c (q t) (v t) hqt hvt)

theorem abstractAtlasBaseCoefficient (c : I)
    (q v : Vec (Fin n)) (hq : q∈(A.chart c).target) (hv : v≠0) :
    (2:ℝ) • (gMatrix (abstractAtlasEnergy A c) q v*sprayBaseMatrix (abstractAtlasEnergy A c) q v)=
      chartMixedRate (abstractAtlasEnergy A c) q v-chartBaseHessian (abstractAtlasEnergy A c) q v := by
  let L := abstractAtlasEnergy A c
  have hL := abstractAtlasEnergySmooth A c q v hq hv
  have hSpray := abstractAtlasSpraySmooth A c q v hq hv
  ext i j
  let a := fun t : ℝ => q+t • localBasis j
  have hline := affineHasDerivAt q (localBasis j) 0
  have hhold : ∀ f : LocalL n, ContDiffAt ℝ ∞ (Function.uncurry f) (q,v) →
      HasDerivAt (fun t : ℝ => f (a t) v) (dX f q v j) 0 := by
    intro f hf
    have hmap : ContDiffAt ℝ ∞ (fun w : Vec (Fin n) => (w,v)) q := by fun_prop
    have hd := ((hf.comp q hmap).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hline (by simp)
    simpa [a,dX] using hd
  have hg : ∀ k, HasDerivAt (fun t : ℝ => gMatrix L (a t) v i k)
      (dX (fun a b => gMatrix L a b i k) q v j) 0 :=
    fun k => hhold (fun a b => gMatrix L a b i k) (localGMatrixEntriesSmooth L q v hL i k)
  have hs : ∀ k, HasDerivAt (fun t : ℝ => spray L (a t) v k)
      (dX (sprayComp L k) q v j) 0 :=
    fun k => hhold (sprayComp L k) ((contDiffAt_pi.1 hSpray) k)
  have hsum := (HasDerivAt.fun_sum (u:=Finset.univ) (fun k _ => (hg k).mul (hs k))).const_mul 2
  have hforce := chartForceBaseDerivative L q v hL i j
  have hnear : ∀ᶠ t : ℝ in nhds 0, a t∈(A.chart c).target := by
    have hc : Continuous a := by unfold a; fun_prop
    exact hc.continuousAt.eventually ((A.chart c).open_target.mem_nhds (by simpa [a] using hq))
  have hevent : (fun t : ℝ => elForce L (a t) v i) =ᶠ[nhds 0]
      (fun t => 2*∑ k, gMatrix L (a t) v i k*spray L (a t) v k) := by
    filter_upwards [hnear] with t ht
    exact (congrFun (abstractAtlasSprayMetricForce A c (a t) v ht hv) i).symm
  have he := hsum.unique (hforce.congr_of_eventuallyEq hevent.symm)
  simp only [a,zero_smul,add_zero,Finset.sum_add_distrib] at he
  have hmix : (∑ k, dX (fun a b => gMatrix L a b i k) q v j*spray L q v k)=
      ∑ k, dY (fun a b => mixedXY L a b i j) q v k*spray L q v k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [←(actualGDerivativeSymmetry L q v hL i k j).1]
  rw [hmix] at he
  change 2*(∑ k, gMatrix L q v i k*dX (sprayComp L k) q v j)=
    ((∑ k, dX (fun a b => mixedXY L a b i j) q v k*v k)-
      ∑ k, 2*dY (fun a b => mixedXY L a b i j) q v k*spray L q v k)-
      chartBaseHessian L q v i j
  have h2 : (∑ k, 2*dY (fun a b => mixedXY L a b i j) q v k*spray L q v k)=
    2*∑ k, dY (fun a b => mixedXY L a b i j) q v k*spray L q v k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [h2]
  linarith


theorem abstractAtlasSkewConnection (c : I) (q v : Vec (Fin n))
    (hq : q∈(A.chart c).target) (hv : v≠0) :
    let L := abstractAtlasEnergy A c
    let G := gMatrix L q v
    let N := sprayVerticalMatrix L q v
    let S := chartMixedMatrix L q v
    G*N-N.transpose*G=S-S.transpose := by
  let L := abstractAtlasEnergy A c
  let G := gMatrix L q v
  let N := sprayVerticalMatrix L q v
  let S := chartMixedMatrix L q v
  let Gd := chartMetricRate L q v
  have h := abstractAtlasConnectionMetricIdentity A c q v hq hv
  have hG := abstractAtlasMetricSymmetric A c q v hq hv
  have hGd : Gd.transpose=Gd := by
    -- Entry symmetry of the Hessian persists locally in both chart
    -- variables, so its directional rate is symmetric.
    let qcurve := fun t : ℝ => q+t • v
    let vcurve := fun t : ℝ => v+t • ((-2:ℝ) • spray L q v)
    have hq' := affineHasDerivAt q v 0
    have hv' := affineHasDerivAt v ((-2:ℝ) • spray L q v) 0
    have hq0 : qcurve 0=q := by simp [qcurve]
    have hv0 : vcurve 0=v := by simp [vcurve]
    have hs : (chartMetricRate L (qcurve 0) (vcurve 0)).transpose=
        chartMetricRate L (qcurve 0) (vcurve 0) :=
      abstractAtlasMetricRateSymmetric A c qcurve vcurve 0
        (by rwa [hq0]) (by rwa [hv0])
        (by simpa [qcurve,hv0] using hq')
        (by simpa [vcurve,hq0,hv0] using hv')
    simpa [hq0,hv0] using hs
  have hm := metricCompatibilityFromLinearizedEL G Gd S N hG hGd h
  change G*N-N.transpose*G=S-S.transpose
  change (2:ℝ) • (G*N) = Gd + S - S.transpose at h
  rw [←hm] at h
  ext i j
  have he := congrArg (fun X : Matrix (Fin n) (Fin n) ℝ => X i j) h
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.sub_apply] at he ⊢
  linarith

theorem abstractAtlasCurvatureSelfAdjointAlongGeodesic (c : I)
    (q v : ℝ → Vec (Fin n)) (t : ℝ)
    (hqt : q t∈(A.chart c).target) (hvt : v t≠0)
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v ((-2:ℝ) • spray (abstractAtlasEnergy A c) (q t) (v t)) t) :
    let L := abstractAtlasEnergy A c
    let G := gMatrix L (q t) (v t)
    let R := curvatureMatrix L (q t) (v t)
    (G*R).transpose=G*R := by
  let L := abstractAtlasEnergy A c
  let G := fun s => gMatrix L (q s) (v s)
  let N := fun s => sprayVerticalMatrix L (q s) (v s)
  let S := fun s => chartMixedMatrix L (q s) (v s)
  let Gd := chartMetricRate L (q t) (v t)
  let Nd := sprayVerticalRate L (q t) (v t)
  let Sd := chartMixedRate L (q t) (v t)
  let T := chartBaseHessian L (q t) (v t)
  let R := curvatureMatrix L (q t) (v t)
  have hL := abstractAtlasEnergySmooth A c (q t) (v t) hqt hvt
  have hSpr := abstractAtlasSpraySmooth A c (q t) (v t) hqt hvt
  have hG := abstractAtlasMetricSymmetric A c (q t) (v t) hqt hvt
  have hGd := abstractAtlasMetricRateSymmetric A c q v t hqt hvt hq hv
  have hT : T.transpose=T := by ext i j; exact localBaseHessianSymm L (q t) (v t) j i hL
  have hmetric := abstractAtlasMetricAlongGeodesic A c q v t hqt hvt hq hv
  have hGder : ∀ i j, HasDerivAt (fun s => G s i j) (Gd i j) t :=
    fun i j => chartMetricEntryAlongGeodesic L q v t i j hq hv hL
  have hNder : ∀ i j, HasDerivAt (fun s => N s i j) (Nd i j) t := by
    intro i j
    exact verticalEntryDerivativeAlongGeodesic L q v t i j hq hv
      ((localSmoothPartialY (sprayComp L i) (q t) (v t) ((contDiffAt_pi.1 hSpr) i) j).differentiableAt (by simp))
  have hSder : ∀ i j, HasDerivAt (fun s => S s i j) (Sd i j) t :=
    fun i j => mixedMatrixEntryAlongGeodesic L q v t i j hq hv hL
  have hnearQ : ∀ᶠ s in nhds t, q s∈(A.chart c).target :=
    hq.continuousAt.eventually ((A.chart c).open_target.mem_nhds hqt)
  have hnearV : ∀ᶠ s in nhds t, v s≠0 :=
    hv.continuousAt.eventually (isOpen_compl_singleton.mem_nhds hvt)
  have hskewd : Gd*N t+G t*Nd-(Nd.transpose*G t+(N t).transpose*Gd)=Sd-Sd.transpose := by
    ext i j
    have h1 := HasDerivAt.fun_sum (u:=Finset.univ) (fun k _ => (hGder i k).mul (hNder k j))
    have h2 := HasDerivAt.fun_sum (u:=Finset.univ) (fun k _ => (hNder k i).mul (hGder k j))
    have hright := (hSder i j).sub (hSder j i)
    have he : (fun s => (S s) i j-(S s) j i) =ᶠ[nhds t]
        (fun s => ∑ k, G s i k*N s k j-∑ k, N s k i*G s k j) := by
      filter_upwards [hnearQ,hnearV] with s hQs hVs
      have h := abstractAtlasSkewConnection A c (q s) (v s) hQs hVs
      exact (congrFun (congrFun h i) j).symm
    have h := (h1.sub h2).unique (hright.congr_of_eventuallyEq he.symm)
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_add_distrib] at h ⊢
    exact h
  have hR : G t*R=Sd-T-G t*Nd-G t*N t*N t := by
    have hb := abstractAtlasBaseCoefficient A c (q t) (v t) hqt hvt
    unfold R
    rw [actualCanonicalCurvatureDecomposition]
    change G t*((2:ℝ) • sprayBaseMatrix L (q t) (v t)-Nd-N t*N t)=_
    rw [Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_smul,←Matrix.mul_assoc,hb]
  exact curvatureSymmetryFromCanonicalCoefficients (G t) Gd (N t) Nd (S t) Sd T R
    hG hGd hT hmetric.symm hskewd hR

theorem abstractAtlasSprayEntryAlongGeodesic (c : I)
    (q v : ℝ → Vec (Fin n)) (t : ℝ) (i : Fin n)
    (hqt : q t∈(A.chart c).target) (hvt : v t≠0)
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v ((-2:ℝ) • spray (abstractAtlasEnergy A c) (q t) (v t)) t) :
    let L := abstractAtlasEnergy A c
    HasDerivAt (fun s => spray L (q s) (v s) i)
      (matrixAct (sprayBaseMatrix L (q t) (v t)) (v t) i+
        matrixAct (sprayVerticalMatrix L (q t) (v t))
          ((-2:ℝ) • spray L (q t) (v t)) i) t := by
  have _baseHausdorff : T2Space M := inferInstance
  let L := abstractAtlasEnergy A c
  let f := fun z : Vec (Fin n) × Vec (Fin n) => spray L z.1 z.2 i
  have hs := (contDiffAt_pi.1 (abstractAtlasSpraySmooth A c (q t) (v t) hqt hvt)) i
  have hf : DifferentiableAt ℝ f (q t,v t) := hs.differentiableAt (by simp)
  have hd := hf.hasFDerivAt.comp_hasDerivAt t (hq.prodMk hv)
  rw [splitProductDerivative f (q t) (v t) _ _ hf,
    derivativeCoordinateExpansion,derivativeCoordinateExpansion] at hd
  convert hd using 1
  unfold f sprayBaseMatrix sprayVerticalMatrix matrixAct dX dY sprayComp
  apply congrArg₂ (·+·) <;> apply Finset.sum_congr rfl <;> intro j hj <;> ring

theorem abstractAtlasRadialCurvatureAlongGeodesic (c : I)
    (q v : ℝ → Vec (Fin n)) (t : ℝ)
    (hqt : q t∈(A.chart c).target) (hvt : v t≠0)
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v ((-2:ℝ) • spray (abstractAtlasEnergy A c) (q t) (v t)) t) :
    matrixAct (curvatureMatrix (abstractAtlasEnergy A c) (q t) (v t)) (v t)=0 := by
  let L := abstractAtlasEnergy A c
  let N := fun s => sprayVerticalMatrix L (q s) (v s)
  let G := fun s => spray L (q s) (v s)
  let Nd := sprayVerticalRate L (q t) (v t)
  let B := sprayBaseMatrix L (q t) (v t)
  have hs := abstractAtlasSpraySmooth A c (q t) (v t) hqt hvt
  have hN : ∀ i j, HasDerivAt (fun s => N s i j) (Nd i j) t :=
    fun i j => verticalEntryDerivativeAlongGeodesic L q v t i j hq hv
      ((localSmoothPartialY (sprayComp L i) (q t) (v t) ((contDiffAt_pi.1 hs) i) j).differentiableAt (by simp))
  have hG : ∀ i, HasDerivAt (fun s => G s i)
      (matrixAct B (v t) i+matrixAct (N t) ((-2:ℝ) • G t) i) t :=
    fun i => abstractAtlasSprayEntryAlongGeodesic A c q v t i hqt hvt hq hv
  have hvi : ∀ j, HasDerivAt (fun s => v s j) (((-2:ℝ) • G t) j) t :=
    fun j => (ContinuousLinearMap.proj j : Vec (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hv
  have hnearQ : ∀ᶠ s in nhds t, q s∈(A.chart c).target :=
    hq.continuousAt.eventually ((A.chart c).open_target.mem_nhds hqt)
  have hnearV : ∀ᶠ s in nhds t, v s≠0 :=
    hv.continuousAt.eventually (isOpen_compl_singleton.mem_nhds hvt)
  have hEq : ∀ i, (fun s => 2*G s i) =ᶠ[nhds t]
      (fun s => ∑ j, N s i j*v s j) := by
    intro i
    filter_upwards [hnearQ,hnearV] with s hQs hVs
    exact (congrFun (abstractAtlasSprayEuler A c (q s) (v s) hQs hVs) i).symm
  have hNdv : matrixAct Nd (v t)+matrixAct (N t) ((-2:ℝ) • G t)=
      (2:ℝ) • (matrixAct B (v t)+matrixAct (N t) ((-2:ℝ) • G t)) := by
    funext i
    have hsum := HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ => (hN i j).mul (hvi j))
    have hright := (hG i).const_mul 2
    have he := hsum.unique (hright.congr_of_eventuallyEq (hEq i).symm)
    simpa [matrixAct,Finset.sum_add_distrib] using he
  have hNv : matrixAct (N t) (v t)=(2:ℝ) • G t :=
    abstractAtlasSprayEuler A c (q t) (v t) hqt hvt
  rw [actualCanonicalCurvatureDecomposition,matrixActSubActual,matrixActSubActual,
    matrixActSmulActual,matrixActMulActual,hNv,matrixActSmulVector]
  change (2:ℝ) • matrixAct B (v t)-matrixAct Nd (v t)-
    (2:ℝ) • matrixAct (N t) (G t)=0
  rw [matrixActSmulVector,smul_add,smul_smul] at hNdv
  funext i
  have he := congrFun hNdv i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at he
  simp only [Pi.sub_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
  linarith



end
end HomogeneousRanders
