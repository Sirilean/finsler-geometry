import HomogeneousRanders.AbstractFinslerUnitBundle
import HomogeneousRanders.ActualCrossChartSpray

/-! Canonical spray and Euler--Lagrange dynamics on the genuine
general Finsler atlas. All formulas use the existing canonical
LocalL energy, Hessian, force and spray; no arbitrary curvature
or flow is added to the metric. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff BigOperators
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)

def abstractAtlasEnergy (i : I) : LocalL n := abstractCoordinateEnergy (A.norm i)

theorem abstractAtlasEnergySmooth (i : I) (q w : Vec (Fin n))
    (hq : q∈(A.chart i).target) (hw : w≠0) :
    ContDiffAt ℝ ∞ (Function.uncurry (abstractAtlasEnergy A i)) (q,w) := by
  have h := (A.normSlitSmooth i q w hq hw).pow 2
  exact h.div_const 2

theorem abstractAtlasHessianDet (i : I) (q w : Vec (Fin n))
    (hq : q∈(A.chart i).target) (hw : w≠0) :
    (gMatrix (abstractAtlasEnergy A i) q w).det≠0 :=
  positiveMatrixDet _ (fun z hz=>A.strongConvex i q w z hq hw hz)

theorem abstractAtlasSpraySmooth (i : I) (q w : Vec (Fin n))
    (hq : q∈(A.chart i).target) (hw : w≠0) :
    ContDiffAt ℝ ∞ (Function.uncurry (spray (abstractAtlasEnergy A i))) (q,w) := by
  let L := abstractAtlasEnergy A i
  have hL := abstractAtlasEnergySmooth A i q w hq hw
  let G := fun z : Vec (Fin n)×Vec (Fin n)=>gMatrix L z.1 z.2
  have hg : ∀ a b,ContDiffAt ℝ ∞ (fun z=>G z a b) (q,w) :=
    localGMatrixEntriesSmooth L q w hL
  have hdet : (G (q,w)).det≠0 := abstractAtlasHessianDet A i q w hq hw
  have hinv := smoothMatrixInverseEntries G (q,w) hg hdet
  have hforce : ∀ a,ContDiffAt ℝ ∞ (fun z : Vec (Fin n)×Vec (Fin n)=>
      elForce L z.1 z.2 a) (q,w) := by
    intro a
    have hm : ∀ b,ContDiffAt ℝ ∞ (fun z : Vec (Fin n)×Vec (Fin n)=>
        mixedXY L z.1 z.2 a b) (q,w) :=
      fun b=>localSmoothPartialX (fun c d=>dY L c d a) q w
        (localSmoothPartialY L q w hL a) b
    have hx := localSmoothPartialX L q w hL a
    unfold elForce
    refine ContDiffAt.sub ?_ hx
    apply ContDiffAt.sum;intro j _
    apply ContDiffAt.mul (hm j);fun_prop
  apply contDiffAt_pi.2
  intro a
  unfold Function.uncurry spray
  apply ContDiffAt.mul contDiffAt_const
  apply ContDiffAt.sum;intro j _;exact (hinv a j).mul (hforce j)

theorem abstractAtlasEnergyEuler (i : I) (q w : Vec (Fin n))
    (hq : q∈(A.chart i).target) (hw : w≠0) :
    (∑ j,dY (abstractAtlasEnergy A i) q w j*w j)=2*abstractAtlasEnergy A i q w := by
  let L := abstractAtlasEnergy A i
  have hf : DifferentiableAt ℝ (L q) w := by
    have h := (abstractAtlasEnergySmooth A i q w hq hw).comp w
      (by fun_prop : ContDiffAt ℝ ∞ (fun z : Vec (Fin n)=>(q,z)) w)
    exact h.differentiableAt (by simp)
  have hLine : HasDerivAt (fun r : ℝ=>r • w) w 1 := by
    simpa using (hasDerivAt_id (1:ℝ)).smul_const w
  have hd0 : HasFDerivAt (L q) (fderiv ℝ (L q) w) ((1:ℝ) • w) := by rw [one_smul];exact hf.hasFDerivAt
  have hd := hd0.comp_hasDerivAt 1 hLine
  have he : (fun r : ℝ=>L q (r • w))=ᶠ[nhds 1](fun r=>r^2*L q w) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0:ℝ)<1)] with r hr
    change (A.norm i q (r • w))^2/2=r^2*((A.norm i q w)^2/2)
    rw [A.normHomogeneous i q w r hq hr]
    ring
  have hD : HasDerivAt (fun r : ℝ=>L q (r • w)) (2*L q w) 1 := by
    have h := ((hasDerivAt_id (1:ℝ)).pow 2).mul_const (L q w)
    convert h.congr_of_eventuallyEq he using 1; norm_num
  have h := hd.unique hD
  rw [derivativeCoordinateExpansion] at h
  simpa [dY,L,mul_comm] using h

theorem abstractAtlasEulerLagrange (i : I) (q w : ℝ→Vec (Fin n)) (t : ℝ)
    (hq : q t∈(A.chart i).target) (hw : w t≠0)
    (hqd : HasDerivAt q (w t) t)
    (hwd : HasDerivAt w ((-2:ℝ) • spray (abstractAtlasEnergy A i) (q t) (w t)) t) :
    ∀ j,HasDerivAt (fun r=>dY (abstractAtlasEnergy A i) (q r) (w r) j)
      (dX (abstractAtlasEnergy A i) (q t) (w t) j) t := by
  intro j
  let L := abstractAtlasEnergy A i
  have hL := abstractAtlasEnergySmooth A i (q t) (w t) hq hw
  have hd := chartMomentumEntryDerivative L q w t j hqd
    (by simpa only [hwd.deriv] using hwd) hL
  have he := congrFun (sprayForceIdentity L (q t) (w t)
    (abstractAtlasHessianDet A i (q t) (w t) hq hw)) j
  rw [hwd.deriv] at hd
  change HasDerivAt (fun r=>dY L (q r) (w r) j)
    ((∑ k,mixedXY L (q t) (w t) j k*w t k)+
      matrixAct (gMatrix L (q t) (w t)) ((-2:ℝ) • spray L (q t) (w t)) j) t at hd
  rw [he] at hd
  unfold elForce at hd
  convert hd using 1; simp only [Pi.neg_apply]; unfold L; ring

theorem abstractAtlasEulerLagrangeImpliesSpray (i : I)
    (q w : ℝ→Vec (Fin n)) (t : ℝ)
    (hq : q t∈(A.chart i).target) (hw : w t≠0)
    (hqd : HasDerivAt q (w t) t) (hwd : HasDerivAt w (deriv w t) t)
    (hEL : HasDerivAt (fun r=>localMomentum (abstractAtlasEnergy A i) (q r) (w r))
      (localBaseDerivative (abstractAtlasEnergy A i) (q t) (w t)) t) :
    deriv w t=(-2:ℝ) • spray (abstractAtlasEnergy A i) (q t) (w t) := by
  let L := abstractAtlasEnergy A i
  let G := gMatrix L (q t) (w t)
  have hL := abstractAtlasEnergySmooth A i (q t) (w t) hq hw
  have hdet := abstractAtlasHessianDet A i (q t) (w t) hq hw
  have hforce := sprayForceIdentity L (q t) (w t) hdet
  have he : matrixAct G (deriv w t)= -elForce L (q t) (w t) := by
    funext j
    have h := chartMomentumEntryDerivative L q w t j hqd hwd hL
    have hELj := hEL.clm_apply (hasDerivAt_const t (localBasis j))
    have hh := h.unique hELj
    rw [map_zero,add_zero] at hh
    change ((∑ k,mixedXY L (q t) (w t) j k*w t k)+matrixAct G (deriv w t) j)=
      dX L (q t) (w t) j at hh
    change matrixAct G (deriv w t) j= -elForce L (q t) (w t) j
    unfold elForce
    linarith
  have hinj : Function.Injective G.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det G).mpr (isUnit_iff_ne_zero.mpr hdet))
  exact hinj (he.trans hforce.symm)

theorem abstractAtlasEnergyDerivativeZero (i : I) (q w : ℝ→Vec (Fin n)) (t : ℝ)
    (hq : q t∈(A.chart i).target) (hw : w t≠0)
    (hqd : HasDerivAt q (w t) t)
    (hwd : HasDerivAt w ((-2:ℝ) • spray (abstractAtlasEnergy A i) (q t) (w t)) t) :
    HasDerivAt (fun r=>abstractAtlasEnergy A i (q r) (w r)) 0 t := by
  let L := abstractAtlasEnergy A i
  let E := fun r=>L (q r) (w r)
  let a := (-2:ℝ) • spray L (q t) (w t)
  let b := (∑ j,w t j*dX L (q t) (w t) j)+(∑ j,a j*dY L (q t) (w t) j)
  have hL := (abstractAtlasEnergySmooth A i (q t) (w t) hq hw).differentiableAt (by simp)
  have hE := hL.hasFDerivAt.comp_hasDerivAt t (hqd.prodMk hwd)
  rw [splitProductDerivative _ (q t) (w t) _ _ hL,
    derivativeCoordinateExpansion,derivativeCoordinateExpansion] at hE
  have hE' : HasDerivAt E b t := hE
  have hEL := abstractAtlasEulerLagrange A i q w t hq hw hqd hwd
  have hwi : ∀ j,HasDerivAt (fun r=>w r j) (a j) t :=
    hasDerivAt_pi.mp hwd
  have hsum := HasDerivAt.fun_sum (u:=Finset.univ) (fun j _=>(hEL j).mul (hwi j))
  have hsum' : HasDerivAt (fun r=>∑ j,dY L (q r) (w r) j*w r j) b t := by
    convert hsum using 1
    unfold b
    rw [Finset.sum_add_distrib]
    simp only [L,mul_comm]
  have he : (fun r=>∑ j,dY L (q r) (w r) j*w r j)=ᶠ[nhds t](fun r=>2*E r) := by
    filter_upwards [hqd.continuousAt.eventually ((A.chart i).open_target.mem_nhds hq),
      hwd.continuousAt.eventually_ne hw] with r hr hwr
    exact abstractAtlasEnergyEuler A i (q r) (w r) hr hwr
  have hb := (hsum'.congr_of_eventuallyEq he.symm).unique (hE'.const_mul 2)
  have hb0 : b=0 := by linarith
  rwa [hb0] at hE'

end
end HomogeneousRanders
