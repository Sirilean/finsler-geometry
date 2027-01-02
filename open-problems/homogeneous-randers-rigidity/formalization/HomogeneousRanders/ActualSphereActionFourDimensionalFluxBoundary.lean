import HomogeneousRanders.ActualSphereActionFourDimensionalFluxDivergence
import HomogeneousRanders.HamiltonianDerivative

/-! Exact radial boundary flux. If a smooth map into S³ agrees
near a point with x/|x|, its determinant flux is x/|x|⁴.
The projection terms are cancelled by literal alternating
determinant algebra. This gives strictly positive outward
normal flux on every face of an exterior cube. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff

def actualRadialFour (x:ActualV4):ActualV4:=(roundLength x)⁻¹ • x

theorem actualRadialFour_lineDerivative (x w:ActualV4) (hx:x≠0):
    HasDerivAt (fun t:ℝ=>actualRadialFour (x+t • w))
      ((roundLength x)⁻¹ • w-
        (((roundLength x)^2)⁻¹*((roundLength x)⁻¹*dot x w)) • x) 0:=by
  have hR:=roundLengthDirectionalDerivative x w hx
  have hW:HasDerivAt (fun t:ℝ=>x+t • w) w 0:=by
    simpa only [zero_add,one_smul] using (hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id 0).smul_const w)
  have hN:roundLength (x+(0:ℝ) • w)≠0:=by
    simpa using (roundLengthPositive x hx).ne'
  have hd:=(hR.inv hN).smul hW
  convert hd using 1
  simp only [Pi.inv_apply,zero_smul,add_zero,sub_eq_add_neg,← neg_smul]
  congr 2
  ring

theorem actualRadialFluxJet (x:ActualV4) (r:ℝ) (c:Fin 4→ℝ):
    ![actualDet4 (r • x) (r • localBasis 1+c 1 • x) (r • localBasis 2+c 2 • x)
        (r • localBasis 3+c 3 • x),
      -actualDet4 (r • x) (r • localBasis 0+c 0 • x) (r • localBasis 2+c 2 • x)
        (r • localBasis 3+c 3 • x),
      actualDet4 (r • x) (r • localBasis 0+c 0 • x) (r • localBasis 1+c 1 • x)
        (r • localBasis 3+c 3 • x),
      -actualDet4 (r • x) (r • localBasis 0+c 0 • x) (r • localBasis 1+c 1 • x)
        (r • localBasis 2+c 2 • x)]=(r^4) • x:=by
  funext i
  fin_cases i <;>
    simp [actualDet4,actualDet3Rows,localBasis,Pi.smul_apply,Pi.add_apply,smul_eq_mul] <;> ring

theorem actualSphereFluxField_radialNear (F:ActualV4→ActualV4)
    (hF:ContDiff ℝ 2 F) (x:ActualV4) (hx:x≠0)
    (hNear:F=ᶠ[nhds x] actualRadialFour):
    actualSphereFluxField F x=((roundLength x)⁻¹)^4 • x:=by
  have hVal:F x=actualRadialFour x:=hNear.self_of_nhds
  let r:ℝ:=(roundLength x)⁻¹
  let c:=fun i:Fin 4=> -(((roundLength x)^2)⁻¹*(r*dot x (localBasis i)))
  have hD:∀ i,actualFluxD F x i=r • localBasis i+c i • x:=by
    intro i
    let line:=fun t:ℝ=>x+t • localBasis i
    have hline:Continuous line:=by unfold line;fun_prop
    have hline0:line 0=x:=by simp [line]
    have hEq:(F∘line)=ᶠ[nhds 0] (actualRadialFour∘line):=by
      have ht:Tendsto line (nhds (0:ℝ)) (nhds x):=by
        rw [←hline0]
        exact hline.continuousAt
      exact ht.eventually hNear
    have hD:=actualSphereFlux_DLine F hF x i
    have hR:=actualRadialFour_lineDerivative x (localBasis i) hx
    have hDR:=hD.congr_of_eventuallyEq hEq.symm
    simpa [r,c,sub_eq_add_neg,neg_smul] using hDR.unique hR
  unfold actualSphereFluxField
  rw [hVal]
  simp only [hD,actualRadialFour]
  exact actualRadialFluxJet x r c

theorem actualSphereFlux_outward_positive (F:ActualV4→ActualV4) (hF:ContDiff ℝ 2 F)
    (x:ActualV4) (i:Fin 4) (hxi:x i≠0)
    (hNear:F=ᶠ[nhds x] actualRadialFour):
    0<x i*actualSphereFluxField F x i:=by
  have hx:x≠0:=fun h=>hxi (by rw [h];rfl)
  rw [actualSphereFluxField_radialNear F hF x hx hNear]
  simp only [Pi.smul_apply,smul_eq_mul]
  have hr:0<(roundLength x)⁻¹:=inv_pos.mpr (roundLengthPositive x hx)
  rw [show x i*((roundLength x)⁻¹^4*x i)=(roundLength x)⁻¹^4*(x i)^2 by ring]
  exact mul_pos (pow_pos hr 4) (sq_pos_of_ne_zero hxi)

end
end HomogeneousRanders
