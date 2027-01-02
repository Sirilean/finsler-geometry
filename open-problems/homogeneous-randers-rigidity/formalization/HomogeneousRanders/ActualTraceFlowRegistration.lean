import HomogeneousRanders.ActualGeodesicTraceIndex
import HomogeneousRanders.ActualSphereActionJointSmoothFlow

/-! The UnitFlow in the original trace criterion is not assumed
jointly measurable by fiat. It is identified with the actual
complete unit geodesic ODE, and hence inherits true joint
continuity. The per-state trace inequality is registered on
this same flow. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set MeasureTheory
open scoped BigOperators Interval ContDiff

theorem actualUnitFlowCanonicalEquality {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (hAtlas : HasAtlas (ι:=Fin (n+1)) n)
    (fl : UnitFlow n F) (z : UnitTangent F) (t : ℝ) :
    (fl.flow t z).val=(actualUnitFlowFamily F hAtlas).flow z.val t := by
  let P := actualUnitFlowFamily F hAtlas
  let γ := fun t=>(fl.flow t z).val.1
  have hγ := fl.actualGeodesic z
  have h0 : (γ 0,deriv γ 0)=z.val := by
    rw [fl.actualVelocity z 0]
    unfold γ
    rw [fl.initial]
  have h := actualGeodesicIdentifiedWithUnitFlow F hAtlas P γ hγ t
  rw [h0,fl.actualVelocity z t] at h
  exact h.symm

theorem actualUnitFlowJointContinuous {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (hAtlas : HasAtlas (ι:=Fin (n+1)) n)
    (fl : UnitFlow n F) : Continuous (fun p : UnitTangent F×ℝ=>fl.flow p.2 p.1) := by
  let P := actualUnitFlowFamily F hAtlas
  have h := actualSphereActionJointSmoothFlow P.A P.smoothA P.compactA P.flow P.initial P.solution
  have hC : Continuous (fun p : UnitTangent F×ℝ=>P.flow p.1.val p.2) :=
    h.continuous.comp (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
  apply Continuous.subtype_mk
  have he : (fun p : UnitTangent F×ℝ=>(fl.flow p.2 p.1).val)=(fun p=>P.flow p.1.val p.2) := by
    funext p
    exact actualUnitFlowCanonicalEquality F hAtlas fl p.1 p.2
  rwa [he]

theorem actualUnitFlowTraceIndex {n : ℕ} (hn : 1<n)
    (F : SphereMetric (Fin (n+1))) (hAtlas : HasAtlas (ι:=Fin (n+1)) n)
    (fl : UnitFlow n F) (Ψ : SphereDiffeomorphism (Fin (n+1)))
    (hEnd : ∀ z,(fl.flow Real.pi z).val.1=Ψ.f z.val.1)
    (hNC : ∀ z t,0<t→t<Real.pi→¬ConjugateAt n F (fun r=>(fl.flow r z).val.1) t)
    (z : UnitTangent F) :
    let I := fun t=>((n-1:ℕ):ℝ)*Real.cos t^2-stateRicci F (fl.flow t z)*Real.sin t^2
    (0≤∫ t in 0..Real.pi,I t) ∧
      ((∫ t in 0..Real.pi,I t)=0→∀ t∈Ioo 0 Real.pi,∀ C : SphereChart (Fin (n+1)) n,
        (fl.flow t z).val.1∈C.X '' C.U→
        FlagEquation (chartEnergy F C) (C.Y (fl.flow t z).val.1)
          (deriv (fun r=>C.Y (fl.flow r z).val.1) t) 1) := by
  let P := actualUnitFlowFamily F hAtlas
  let x := z.val.1
  let y := z.val.2
  have hz : z.val∈finslerUnitTangentLocus F := z.property
  have hE : ∀ v,(x,v)∈finslerUnitTangentLocus F→(P.flow (x,v) Real.pi).1=Ψ.f x := by
    intro v hv
    let a : UnitTangent F:=⟨(x,v),hv⟩
    have h := congrArg Prod.fst (actualUnitFlowCanonicalEquality F hAtlas fl a Real.pi)
    exact h.symm.trans (hEnd a)
  have hFlow : (fun t=>(P.flow (x,y) t).1)=(fun t=>(fl.flow t z).val.1) := by
    funext t
    exact (congrArg Prod.fst (actualUnitFlowCanonicalEquality F hAtlas fl z t)).symm
  have hN : ∀ t,0<t→t<Real.pi→¬ConjugateAt n F (fun r=>(P.flow (x,y) r).1) t := by
    rw [hFlow]
    exact hNC z
  have h := actualGeodesicTraceIndex hn F hAtlas P x y hz.1 hz.2.1 hz.2.2 (Ψ.f x) hE hN
  have hRic : ∀ t,(⟨P.flow (x,y) t,P.unitInvariant (x,y) hz t⟩ : UnitTangent F)=fl.flow t z := by
    intro t
    apply Subtype.ext
    exact (actualUnitFlowCanonicalEquality F hAtlas fl z t).symm
  have hp : ∀ r, (P.flow (x,y) r).1 = (fl.flow r z).val.1 := fun r => congrFun hFlow r
  simpa only [hRic,hp] using h

theorem actualUnitFlagAllToConstant {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (hAtlas : HasAtlas (ι:=Fin (n+1)) n)
    (hUnit : ∀ C : SphereChart (Fin (n+1)) n,∀ q v,q∈C.U→
      F.F (C.X q) (fderiv ℝ C.X q v)=1→FlagEquation (chartEnergy F C) q v 1) :
    ConstantFlag n F 1 := by
  refine ⟨hAtlas,?_⟩
  intro C q v hq hv
  let y := fderiv ℝ C.X q v
  let r := F.F (C.X q) y
  have hy := C.tangentImage q hq v
  have hr : 0<r := F.positive _ _ (C.sphereImage q hq) hy (chartTangentNonzero C q v hq hv)
  let w := r⁻¹ • v
  have hw : w≠0 := smul_ne_zero (inv_ne_zero hr.ne') hv
  have huv : F.F (C.X q) (fderiv ℝ C.X q w)=1 := by
    dsimp [w,y,r]
    rw [map_smul,F.posHomogeneous _ _ _ (C.sphereImage q hq) hy (inv_pos.mpr hr),inv_mul_cancel₀ hr.ne']
  have hvw : r • w=v := by dsimp [w];rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  have hU := hUnit C q w hq huv
  have hG := chartGScale F C q w hq hw r hr
  have hR := actualNavigationCurvatureVelocityScale F C q w hq hw r hr
  have hE := chartEnergyScale F C q w hq r hr
  rw [hvw] at hG hR hE
  intro u hnormal
  rw [hG,←hvw,bilinearSmulFirst] at hnormal
  have hn : bilinear (gMatrix (chartEnergy F C) q w) w u=0 :=
    (mul_eq_zero.mp hnormal).resolve_left hr.ne'
  have h := hU u hn
  rw [hG,hR,hE,matrixActSmulActual,bilinearSmulFirst,h]
  ring

theorem actualAllFlowInteriorFlagToConstant {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (hAtlas : HasAtlas (ι:=Fin (n+1)) n)
    (fl : UnitFlow n F)
    (hK : ∀ z t,t∈Ioo 0 Real.pi→∀ C : SphereChart (Fin (n+1)) n,
      (fl.flow t z).val.1∈C.X '' C.U→
      FlagEquation (chartEnergy F C) (C.Y (fl.flow t z).val.1)
        (deriv (fun r=>C.Y (fl.flow r z).val.1) t) 1) :
    ConstantFlag n F 1 := by
  apply actualUnitFlagAllToConstant F hAtlas
  intro C q v hq hunit
  let z : UnitTangent F:=⟨(C.X q,fderiv ℝ C.X q v),C.sphereImage q hq,C.tangentImage q hq v,hunit⟩
  let t := Real.pi/2
  let z₀ := fl.flow (-t) z
  have hz : fl.flow t z₀=z := by
    unfold z₀
    rw [←fl.groupLaw,add_neg_cancel,fl.initial]
  have ht : t∈Ioo 0 Real.pi := ⟨by unfold t;positivity,by unfold t;linarith [Real.pi_pos]⟩
  have hC : (fl.flow t z₀).val.1∈C.X '' C.U := by rw [hz];exact ⟨q,hq,rfl⟩
  have hh := hK z₀ t ht C hC
  have hq' : C.Y (fl.flow t z₀).val.1=q := by rw [hz];exact C.leftInverse q hq
  have hv' := (geodesicChartVelocity F C (fun r=>(fl.flow r z₀).val.1) (fl.actualGeodesic z₀) t hC).2.2.1
  dsimp only at hv'
  rw [hq',fl.actualVelocity z₀ t,hz] at hv'
  have hv := chartTangentInjective C q hq hv'
  rwa [hq',hv] at hh

end
end HomogeneousRanders
