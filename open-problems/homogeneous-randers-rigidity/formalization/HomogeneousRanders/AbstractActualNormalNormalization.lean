import HomogeneousRanders.AbstractActualFirstTimeRankObstruction
import HomogeneousRanders.ActualNormalParallelFrame

/-! The derivative of the actual positive radial normalization at
an original unit tangent fixes every true fundamental-tensor-normal
angular direction. The required two independent normals are built
from the actual positive definite local Hessian. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)

theorem abstractActualNormNormalDerivative (i : I) (q v w : Vec (Fin n))
    (hq : q∈(A.chart i).target) (hv : v≠0) (hunit : A.norm i q v=1)
    (hw : bilinear (gMatrix (abstractAtlasEnergy A i) q v) v w=0) :
    HasDerivAt (fun s : ℝ=>A.norm i q (v+s • w)) 0 0 := by
  let ν := fun s : ℝ=>A.norm i q (v+s • w)
  let L := abstractAtlasEnergy A i
  have hν0 : ν 0=1 := by simpa [ν] using hunit
  have hline := affineHasDerivAt v w 0
  have hmap : DifferentiableAt ℝ (fun y : Vec (Fin n)=>(q,y)) v := by fun_prop
  have hν : DifferentiableAt ℝ (A.norm i q) v :=
    ((A.normSlitSmooth i q v hq hv).differentiableAt (by simp)).comp v hmap
  have hY : DifferentiableAt ℝ (L q) v :=
    ((abstractAtlasEnergySmooth A i q v hq hv).differentiableAt (by simp)).comp v hmap
  have hpoint : v = (fun s : ℝ => v+s • w) 0 := by simp
  have hνchain := hν.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hpoint
  have hνd : HasDerivAt ν (deriv ν 0) 0 := hνchain.differentiableAt.hasDerivAt
  have hLd : HasDerivAt (fun s : ℝ => L q (v+s • w)) (localMomentum L q v w) 0 :=
    hY.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hpoint
  rw [←abstractAtlasEnergyHessianEuler A i q v w hq hv,hw] at hLd
  have hD := (hνd.pow 2).div_const 2
  change HasDerivAt (fun s=>L q (v+s • w)) _ 0 at hD
  have he := hD.unique hLd
  rw [hν0] at he
  have hzero : deriv ν 0=0 := by linarith
  rwa [hzero] at hνd

theorem abstractActualNormalNormalizationDerivative (i : I) (q v w : Vec (Fin n))
    (hq : q∈(A.chart i).target) (hv : v≠0) (hunit : A.norm i q v=1)
    (hw : bilinear (gMatrix (abstractAtlasEnergy A i) q v) v w=0) :
    HasDerivAt (fun s : ℝ=>(A.norm i q (v+s • w))⁻¹ • (v+s • w)) w 0 := by
  have hν := abstractActualNormNormalDerivative A i q v w hq hv hunit hw
  have h0 : A.norm i q (v+(0:ℝ) • w) ≠ 0 := by simp [hunit]
  have hi := hν.fun_inv h0
  have h := hi.fun_smul (affineHasDerivAt v w 0)
  have hval : (A.norm i q (v+(0:ℝ) • w))⁻¹ • w +
      (-(0:ℝ) / (A.norm i q (v+(0:ℝ) • w))^2) • (v+(0:ℝ) • w) = w := by
    simp [hunit]
  rw [hval] at h
  exact h

set_option linter.unusedSectionVars false in
theorem abstractActualSecondNormalDirection (hn : 3≤n) (i : I) (q v a : Vec (Fin n))
    (hq : q∈(A.chart i).target) (hv : v≠0) (ha : a≠0)
    (haN : bilinear (gMatrix (abstractAtlasEnergy A i) q v) v a=0) :
    ∃ b, bilinear (gMatrix (abstractAtlasEnergy A i) q v) v b=0 ∧
      Function.Injective (fun x : ℝ×ℝ=>x.1 • a+x.2 • b) := by
  have _ := haN
  let G := gMatrix (abstractAtlasEnergy A i) q v
  have hpos : ∀ x,x≠0→0<bilinear G x x := fun x hx=>A.strongConvex i q v x hq hv hx
  obtain ⟨b,hbb,hvb,hab⟩ := actualGNormalNewDirection G v (fun _ : Fin 1=>a) (by omega) hpos
  have hba : bilinear G a b=0 := hab 0
  refine ⟨b,hvb,?_⟩
  intro x y he
  change x.1 • a+x.2 • b=y.1 • a+y.2 • b at he
  have h1 : bilinear G a (x.1 • a+x.2 • b)=bilinear G a (y.1 • a+y.2 • b) :=
    congrArg (fun u=>bilinear G a u) he
  simp only [bilinearAddSecond,bilinearSmulSecondActual,hba,mul_zero,add_zero] at h1
  have hxa : x.1=y.1 := mul_right_cancel₀ (hpos a ha).ne' h1
  rw [hxa] at he
  have h2 : x.2 • b=y.2 • b := add_left_cancel he
  have h2b : bilinear G b (x.2 • b)=bilinear G b (y.2 • b) :=
    congrArg (fun u=>bilinear G b u) h2
  have hxb : x.2=y.2 := by
    simpa only [bilinearSmulSecondActual,hbb,mul_one] using h2b
  exact Prod.ext hxa hxb

end
end HomogeneousRanders
