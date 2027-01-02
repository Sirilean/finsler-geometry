import HomogeneousRanders.AbstractActualAngularFirstTimeDerivativeZero

/-! An actual differentiable curve of original unit directions has
its derivative in the genuine fundamental-tensor normal plane.
This is the differentiated energy identity at the actual unit tangent. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)

theorem abstractActualUnitCurveDerivativeNormal
    (i : I) (q : Vec (Fin n)) (hq : q∈(A.chart i).target)
    (w : ℝ→Vec (Fin n)) (t : ℝ) (u : Vec (Fin n))
    (hD : HasDerivAt w u t) (hwn : w t≠0)
    (hunit : ∀ᶠ s in nhds t,A.norm i q (w s)=1) :
    bilinear (gMatrix (abstractAtlasEnergy A i) q (w t)) (w t) u=0 := by
  let L := abstractAtlasEnergy A i
  have hmap : DifferentiableAt ℝ (fun y : Vec (Fin n)=>(q,y)) (w t) := by fun_prop
  have hL := ((abstractAtlasEnergySmooth A i q (w t) hq hwn).differentiableAt (by simp)).comp (w t) hmap
  have he := hL.hasFDerivAt.comp_hasDerivAt t hD
  change HasDerivAt (fun s=>L q (w s)) (localMomentum L q (w t) u) t at he
  have hc : (fun _ : ℝ=>(1:ℝ)/2)=ᶠ[nhds t](fun s=>L q (w s)) := by
    filter_upwards [hunit] with s hs
    change (1:ℝ)/2=(A.norm i q (w s))^2/2
    rw [hs];norm_num
  have hz := (hasDerivAt_const t ((1:ℝ)/2)).congr_of_eventuallyEq hc.symm
  rw [abstractAtlasEnergyHessianEuler A i q (w t) u hq hwn]
  exact he.unique hz

end
end HomogeneousRanders
