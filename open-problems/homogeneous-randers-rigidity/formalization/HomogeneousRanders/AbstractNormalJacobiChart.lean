import HomogeneousRanders.AbstractCanonicalCurvature
import HomogeneousRanders.ActualCovariantJacobiDerivative
import HomogeneousRanders.ActualConstantJacobiMetricRates

/-! The normal Jacobi field of the genuine abstract-chart canonical
spray. Its linearized ODE is derived from the actual variational
equation, and the scalar flag equation gives the actual normal
curvature operator through the canonical self-adjoint/radial identities. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff BigOperators
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)

def AbstractAtlasConstantFlag (κ : ℝ) : Prop :=
  ∀ i q v,q∈(A.chart i).target→v≠0→FlagEquation (abstractAtlasEnergy A i) q v κ

theorem abstractAtlasNormalCurvature
    (i : I) (q v : ℝ→Vec (Fin n)) (t : ℝ)
    (hqt : q t∈(A.chart i).target) (hvt : v t≠0)
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v ((-2:ℝ) • spray (abstractAtlasEnergy A i) (q t) (v t)) t)
    (hunit : A.norm i (q t) (v t)=1)
    (κ : ℝ) (hK : AbstractAtlasConstantFlag A κ) :
    ∀ u,bilinear (gMatrix (abstractAtlasEnergy A i) (q t) (v t)) (v t) u=0→
      matrixAct (curvatureMatrix (abstractAtlasEnergy A i) (q t) (v t)) u=κ • u := by
  let L := abstractAtlasEnergy A i
  let G := gMatrix L (q t) (v t)
  let R := curvatureMatrix L (q t) (v t)
  let y := v t
  have hG : G.transpose=G := abstractAtlasMetricSymmetric A i (q t) (v t) hqt hvt
  have hGR : (G*R).transpose=G*R :=
    abstractAtlasCurvatureSelfAdjointAlongGeodesic A i q v t hqt hvt hq hv
  have hRy : matrixAct R y=0 :=
    abstractAtlasRadialCurvatureAlongGeodesic A i q v t hqt hvt hq hv
  have hself : ∀ u w,bilinear G (matrixAct R u) w=bilinear G u (matrixAct R w) := by
    intro u w
    rw [bilinearSymmetric G hG (matrixAct R u) w,bilinearMatrixPairing,bilinearMatrixPairing,
      ←matrixActMulActual,←matrixActMulActual]
    rw [←bilinearMatrixPairing,←bilinearMatrixPairing]
    exact bilinearSymmetric (G*R) hGR _ _
  have hn : ∀ u,bilinear G y u=0→bilinear G y (matrixAct R u)=0 := by
    intro u _hu
    rw [←hself y u,hRy]
    simp [bilinear]
  have hpos : ∀ u,u≠0→0<bilinear G u u :=
    fun u hu=>A.strongConvex i (q t) (v t) u hqt hvt hu
  have hflag := hK i (q t) (v t) hqt hvt
  have hL : 2*L (q t) y=1 := by
    change 2*((A.norm i (q t) (v t))^2/2)=1
    rw [hunit];norm_num
  exact scalarNormalOperator G R y κ hG hpos hself hn
    (fun u hu=>by have h:=hflag u hu;rw [hL,mul_one] at h;exact h)

theorem abstractAtlasPhaseLinearization (i : I) (z a : AbstractChartPhase n)
    (hz : z∈abstractChartSlit A i) :
    fderiv ℝ (abstractChartPhaseField A i) z a=
      (a.2,(-2:ℝ) • (matrixAct (sprayBaseMatrix (abstractAtlasEnergy A i) z.1 z.2) a.1+
        matrixAct (sprayVerticalMatrix (abstractAtlasEnergy A i) z.1 z.2) a.2)) := by
  let L := abstractAtlasEnergy A i
  have _baseHausdorff : T2Space M := inferInstance
  let V := fun w : AbstractChartPhase n=>spray L w.1 w.2
  have hV := abstractAtlasSpraySmooth A i z.1 z.2 hz.1 hz.2
  have h1 := (ContinuousLinearMap.snd ℝ (Vec (Fin n)) (Vec (Fin n))).hasFDerivAt (x:=z)
  have h2 := (hV.differentiableAt (by simp)).hasFDerivAt.const_smul (-2:ℝ)
  have h := h1.prodMk h2
  change HasFDerivAt (abstractChartPhaseField A i) _ z at h
  rw [h.fderiv]
  apply Prod.ext
  · rfl
  · change (-2:ℝ) • fderiv ℝ V z a=_
    congr 1
    funext j
    let f := fun w : AbstractChartPhase n=>V w j
    have hf := ((contDiffAt_pi.1 hV) j).differentiableAt (by simp)
    have he := (ContinuousLinearMap.proj j : Vec (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp z (hV.differentiableAt (by simp)).hasFDerivAt
    have hcoord := congrArg (fun D : AbstractChartPhase n→L[ℝ]ℝ=>D a) he.fderiv
    change fderiv ℝ f z a=(fderiv ℝ V z a) j at hcoord
    rw [←hcoord,splitProductDerivative f z.1 z.2 a.1 a.2 hf,
      derivativeCoordinateExpansion,derivativeCoordinateExpansion]
    simp [f,V,L,sprayComp,sprayBaseMatrix,sprayVerticalMatrix,matrixAct,dX,dY,mul_comm,Pi.add_apply]
    rfl

theorem abstractAtlasActualVariationJacobi (i : I) (z : ℝ→AbstractChartPhase n)
    (a : ℝ→AbstractChartPhase n) (t : ℝ)
    (hz : z t∈abstractChartSlit A i)
    (ha : HasDerivAt a (fderiv ℝ (abstractChartPhaseField A i) (z t) (a t)) t) :
    HasDerivAt (fun r=>(a r).1) (a t).2 t ∧
    HasDerivAt (fun r=>(a r).2)
      ((-2:ℝ) • (matrixAct (sprayBaseMatrix (abstractAtlasEnergy A i) (z t).1 (z t).2) (a t).1+
      matrixAct (sprayVerticalMatrix (abstractAtlasEnergy A i) (z t).1 (z t).2) (a t).2)) t := by
  rw [abstractAtlasPhaseLinearization A i (z t) (a t) hz] at ha
  exact ⟨ha.fst,ha.snd⟩

theorem abstractAtlasJacobiCovariantDerivative (i : I)
    (q v J K : ℝ→Vec (Fin n)) (t : ℝ)
    (hqt : q t∈(A.chart i).target) (hvt : v t≠0)
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v ((-2:ℝ) • spray (abstractAtlasEnergy A i) (q t) (v t)) t)
    (hJ : HasDerivAt J (K t) t)
    (hK : HasDerivAt K ((-2:ℝ) •
      (matrixAct (sprayBaseMatrix (abstractAtlasEnergy A i) (q t) (v t)) (J t)+
        matrixAct (sprayVerticalMatrix (abstractAtlasEnergy A i) (q t) (v t)) (K t))) t) :
    let L := abstractAtlasEnergy A i
    let N := fun r=>sprayVerticalMatrix L (q r) (v r)
    let D := fun r=>K r+matrixAct (N r) (J r)
    HasDerivAt D (-matrixAct (N t) (D t)-
      matrixAct (curvatureMatrix L (q t) (v t)) (J t)) t := by
  have _baseHausdorff : T2Space M := inferInstance
  let L := abstractAtlasEnergy A i
  let N := fun r=>sprayVerticalMatrix L (q r) (v r)
  let D := fun r=>K r+matrixAct (N r) (J r)
  have hN : ∀ j k,HasDerivAt (fun r=>N r j k)
      (sprayVerticalRate L (q t) (v t) j k) t := by
    intro j k
    have hs := (contDiffAt_pi.1 (abstractAtlasSpraySmooth A i (q t) (v t) hqt hvt)) j
    have hn := localSmoothPartialY (sprayComp L j) (q t) (v t) hs k
    exact verticalEntryDerivativeAlongGeodesic L q v t j k hq hv (hn.differentiableAt (by simp))
  have hreduce := canonicalJacobiReduction L (q t) (v t) (J t) (K t) _ rfl
  have hder := hK.add (matrixActCurveDerivative N J t _ _ hN hJ)
  convert hder using 1
  dsimp only
  rw [matrixActAddActual]
  funext j
  have he := congrArg (fun z : Vec (Fin n)=>z j) hreduce
  simp only [Pi.add_apply,Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] at he ⊢
  linarith

end
end HomogeneousRanders
