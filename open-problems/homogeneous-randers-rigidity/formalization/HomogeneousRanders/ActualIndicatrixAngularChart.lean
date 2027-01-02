import HomogeneousRanders.ActualCommonFirstTimeEndpoint

/-! A genuine smooth angular chart of the original F-unit indicatrix.
The angular space is the kernel of the original momentum pairing
on the actual tangent plane. Normalizing y+w parametrizes the
positive half-indicatrix; inverse scales to the affine hyperplane
with the same original pairing as y. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology Set
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

def actualAngularFunctional {n : ℕ} (F : SphereMetric (Fin (n+1)))
    (x y : Vec (Fin (n+1))) : collapseTangentSubmodule x→L[ℝ]ℝ :=
  ((fderiv ℝ (fderiv ℝ (energy F.F x)) y) y).comp (actualBoundaryInclusion x)

abbrev actualAngularSubmodule {n : ℕ} (F : SphereMetric (Fin (n+1)))
    (x y : Vec (Fin (n+1))) : Submodule ℝ (collapseTangentSubmodule x) :=
  LinearMap.ker (actualAngularFunctional F x y).toLinearMap
local instance angularNormedSpace {n : ℕ} (F : SphereMetric (Fin (n+1))) (x y : Vec (Fin (n+1))) : NormedSpace ℝ (actualAngularSubmodule F x y) :=
  Submodule.normedSpace (𝕜:=ℝ) (actualAngularSubmodule F x y)

def actualAngularInclusion {n : ℕ} (F : SphereMetric (Fin (n+1))) (x y : Vec (Fin (n+1))) :
    actualAngularSubmodule F x y→L[ℝ]Vec (Fin (n+1)) :=
  (actualBoundaryInclusion x).comp (actualAngularSubmodule F x y).subtypeL

theorem actualAngularFunctionalPos {n : ℕ} (F : SphereMetric (Fin (n+1)))
    (x : Vec (Fin (n+1))) (hx : OnSphere x) (y : BoundaryUnitIndicatrix F x) :
    0<actualAngularFunctional F x y.val ⟨y.val,y.property.1⟩ := by
  have hyN : y.val≠0 := by intro h;have hF := y.property.2;rw [h,F.zero x hx] at hF;norm_num at hF
  exact F.strongConvex _ _ _ hx y.property.1 hyN y.property.1 hyN

def actualAngularProjection {n : ℕ} (F : SphereMetric (Fin (n+1)))
    (x : Vec (Fin (n+1))) (hx : OnSphere x) (y : BoundaryUnitIndicatrix F x) :
    Vec (Fin (n+1))→L[ℝ]actualAngularSubmodule F x y.val := by
  let S := collapseTangentSubmodule x
  let L := actualAngularFunctional F x y.val
  let Y : S := ⟨y.val,y.property.1⟩
  let M := fun v : S=>v-(L v/L Y) • Y
  have hM : ∀ v,L (M v)=0 := by
    intro v
    unfold M
    rw [map_sub,map_smul,smul_eq_mul]
    rw [div_mul_cancel₀ _ (show L Y≠0 from ne_of_gt (actualAngularFunctionalPos F x hx y)), sub_self]
  let Q : S→ₗ[ℝ]actualAngularSubmodule F x y.val :=
    { toFun:=fun v=>⟨M v,hM v⟩
      map_add':=by intro a b;apply Subtype.ext;change M (a+b) = M a + M b;unfold M;rw [map_add,add_div,add_smul];abel
      map_smul':=by intro r a;apply Subtype.ext;change M (r • a) = r • M a;unfold M;rw [map_smul,smul_eq_mul,mul_div_assoc,smul_sub,smul_smul] }
  let Qc : S →L[ℝ] actualAngularSubmodule F x y.val := { toLinearMap := Q, cont := by apply Continuous.subtype_mk; change Continuous M; unfold M; fun_prop }
  exact Qc.comp (actualBoundaryProjection x hx)

theorem actualAngularProjectionAtCenter {n : ℕ} (F : SphereMetric (Fin (n+1)))
    (x : Vec (Fin (n+1))) (hx : OnSphere x) (y : BoundaryUnitIndicatrix F x) :
    actualAngularProjection F x hx y y.val=0 := by
  have hY := actualBoundaryProjectionInclusion x hx ⟨y.val,y.property.1⟩
  change actualBoundaryProjection x hx y.val = ⟨y.val,y.property.1⟩ at hY
  apply Subtype.ext
  change actualBoundaryProjection x hx y.val-
    (actualAngularFunctional F x y.val (actualBoundaryProjection x hx y.val)/
      actualAngularFunctional F x y.val ⟨y.val,y.property.1⟩) • ⟨y.val,y.property.1⟩=0
  rw [hY,div_self (ne_of_gt (actualAngularFunctionalPos F x hx y)),one_smul,sub_self]

theorem actualAngularProjectionInclusion {n : ℕ} (F : SphereMetric (Fin (n+1)))
    (x : Vec (Fin (n+1))) (hx : OnSphere x) (y : BoundaryUnitIndicatrix F x)
    (w : actualAngularSubmodule F x y.val) :
    actualAngularProjection F x hx y (actualAngularInclusion F x y.val w)=w := by
  apply Subtype.ext
  change actualBoundaryProjection x hx (actualBoundaryInclusion x w.val)-
    (actualAngularFunctional F x y.val (actualBoundaryProjection x hx (actualBoundaryInclusion x w.val))/
      actualAngularFunctional F x y.val ⟨y.val,y.property.1⟩) • ⟨y.val,y.property.1⟩=w.val
  rw [actualBoundaryProjectionInclusion]
  have hw : actualAngularFunctional F x y.val w.val=0 := w.property
  rw [hw,zero_div,zero_smul,sub_zero]

def actualAngularChartRaw {n : ℕ} (F : SphereMetric (Fin (n+1)))
    (x : Vec (Fin (n+1))) (y : BoundaryUnitIndicatrix F x)
    (w : actualAngularSubmodule F x y.val) : Vec (Fin (n+1)) :=
  let v := y.val+actualAngularInclusion F x y.val w
  (F.F x v)⁻¹ • v

def actualAngularChartInv {n : ℕ} (F : SphereMetric (Fin (n+1)))
    (x : Vec (Fin (n+1))) (hx : OnSphere x) (y : BoundaryUnitIndicatrix F x)
    (v : Vec (Fin (n+1))) : actualAngularSubmodule F x y.val :=
  (actualAngularFunctional F x y.val ⟨y.val,y.property.1⟩/
    actualAngularFunctional F x y.val (actualBoundaryProjection x hx v)) •
      actualAngularProjection F x hx y v

theorem actualAngularChartRawUnit {n : ℕ} (F : SphereMetric (Fin (n+1)))
    (x : Vec (Fin (n+1))) (hx : OnSphere x) (y : BoundaryUnitIndicatrix F x)
    (w : actualAngularSubmodule F x y.val) :
    (x,actualAngularChartRaw F x y w)∈finslerUnitTangentLocus F := by
  let Y : collapseTangentSubmodule x:=⟨y.val,y.property.1⟩
  let v := Y+w.val
  let L := actualAngularFunctional F x y.val
  have hvL : L v=L Y := by unfold v;rw [map_add,show L w.val=0 from w.property,add_zero]
  have hV : v.val≠0 := by
    intro h
    have he : v=0 := Subtype.ext h
    rw [he,map_zero] at hvL
    exact (ne_of_gt (actualAngularFunctionalPos F x hx y)) hvL.symm
  have hp := F.positive _ _ hx v.property hV
  refine ⟨hx,?_,?_⟩
  · change Tangent x ((F.F x v.val)⁻¹ • v.val)
    unfold Tangent
    rw [dotSmulRight,show dot x v.val=0 from v.property,mul_zero]
  · change F.F x ((F.F x v.val)⁻¹ • v.val)=1
    rw [F.posHomogeneous _ _ _ hx v.property (inv_pos.mpr hp),inv_mul_cancel₀ (ne_of_gt hp)]

theorem actualAngularChartRawSmooth {n : ℕ} (F : SphereMetric (Fin (n+1)))
    (x : Vec (Fin (n+1))) (hx : OnSphere x) (y : BoundaryUnitIndicatrix F x) :
    ContDiff ℝ ∞ (actualAngularChartRaw F x y) := by
  let Y : collapseTangentSubmodule x:=⟨y.val,y.property.1⟩
  let L := actualAngularFunctional F x y.val
  let I := actualAngularInclusion F x y.val
  apply contDiff_iff_contDiffAt.mpr
  intro w
  let v := Y+w.val
  have hvL : L v=L Y := by unfold v;rw [map_add,show L w.val=0 from w.property,add_zero]
  have hvN : v.val≠0 := by
    intro h
    have he : v=0 := Subtype.ext h
    rw [he,map_zero] at hvL
    exact (ne_of_gt (actualAngularFunctionalPos F x hx y)) hvL.symm
  have hp := F.positive _ _ hx v.property hvN
  have hd := actualNormFibreSmooth F x v.val hx v.property hvN
  have hI : ContDiffAt ℝ ∞ (fun w=>y.val+I w) w := by fun_prop
  have hF := hd.comp w hI
  exact (hF.inv (ne_of_gt hp)).smul hI

theorem actualAngularChartCenter {n : ℕ} (F : SphereMetric (Fin (n+1)))
    (x : Vec (Fin (n+1))) (y : BoundaryUnitIndicatrix F x) :
    actualAngularChartRaw F x y 0=y.val := by simp [actualAngularChartRaw,y.property.2]

theorem actualAngularChartDerivative {n : ℕ} (F : SphereMetric (Fin (n+1)))
    (x : Vec (Fin (n+1))) (hx : OnSphere x) (y : BoundaryUnitIndicatrix F x) :
    fderiv ℝ (actualAngularChartRaw F x y) 0=actualAngularInclusion F x y.val := by
  apply ContinuousLinearMap.ext; intro w
  let I := actualAngularInclusion F x y.val
  have hw : Tangent x (I w) := w.val.property
  have hN : fibreHessian F.F x y.val y.val (I w)=0 := w.property
  obtain ⟨_,hD,_⟩ := actualAngularCurveSpec F x y.val (I w) hx y.property.1 hw y.property.2 hN
  have hline : HasDerivAt (fun t : ℝ=>t • w) w 0 := by simpa using (hasDerivAt_id (0:ℝ)).smul_const w
  have hd : HasFDerivAt (actualAngularChartRaw F x y) (fderiv ℝ (actualAngularChartRaw F x y) 0) ((0:ℝ) • w) := by
    rw [zero_smul];exact ((actualAngularChartRawSmooth F x hx y).differentiable (by simp) 0).hasFDerivAt
  have h := HasFDerivAt.comp_hasDerivAt (F:=↥(actualAngularSubmodule F x y.val)) (E:=Vec (Fin (n+1))) (f:=fun t : ℝ => t • w) (0:ℝ) hd hline
  have he : (fun t=>actualAngularChartRaw F x y (t • w))=actualAngularCurve F x y.val (I w) := by
    funext t
    simp [actualAngularChartRaw,actualAngularCurve,I,map_smul]
  change HasDerivAt (fun t : ℝ => actualAngularChartRaw F x y (t • w)) (fderiv ℝ (actualAngularChartRaw F x y) 0 w) 0 at h
  rw [he] at h
  exact h.unique hD


theorem actualAngularChartInvCenter {n : ℕ} (F : SphereMetric (Fin (n+1)))
    (x : Vec (Fin (n+1))) (hx : OnSphere x) (y : BoundaryUnitIndicatrix F x) :
    actualAngularChartInv F x hx y y.val=0 := by
  unfold actualAngularChartInv
  rw [actualAngularProjectionAtCenter,smul_zero]

theorem actualAngularChartInvDerivative {n : ℕ} (F : SphereMetric (Fin (n+1)))
    (x : Vec (Fin (n+1))) (hx : OnSphere x) (y : BoundaryUnitIndicatrix F x) :
    HasFDerivAt (actualAngularChartInv F x hx y) (actualAngularProjection F x hx y) y.val := by
  let L := actualAngularFunctional F x y.val
  let Y : collapseTangentSubmodule x:=⟨y.val,y.property.1⟩
  let P := actualBoundaryProjection x hx
  let Q := actualAngularProjection F x hx y
  have hPY : P y.val=Y := actualBoundaryProjectionInclusion x hx Y
  have hQY : Q y.val=0 := actualAngularProjectionAtCenter F x hx y
  have hpos : 0<L Y := actualAngularFunctionalPos F x hx y
  have hN : L (P y.val)≠0 := by rw [hPY];exact ne_of_gt hpos
  let f := fun v => L Y / L (P v)
  have hf : DifferentiableAt ℝ f y.val := by
    have hd : ContDiffAt ℝ 1 (fun v => L (P v)) y.val := (L.comp P).contDiff.contDiffAt
    have hconst : ContDiffAt ℝ 1 (fun _ : Vec (Fin (n+1)) => L Y) y.val := contDiffAt_const
    exact (hconst.div hd hN).differentiableAt le_rfl
  have hq : HasFDerivAt (fun v => Q v) Q y.val := ContinuousLinearMap.hasFDerivAt (𝕜:=ℝ) (E:=Vec (Fin (n+1))) (F:=↥(actualAngularSubmodule F x y.val)) Q
  have h := hf.hasFDerivAt.fun_smul (F:=↥(actualAngularSubmodule F x y.val)) hq
  have hf1 : f y.val=1 := by unfold f;rw [hPY,div_self hpos.ne']
  rw [hQY,hf1] at h
  have hz : (fderiv ℝ f y.val).smulRight (0 : actualAngularSubmodule F x y.val) = 0 := by
    apply ContinuousLinearMap.ext; intro v; simp
  rw [one_smul,hz,add_zero] at h
  exact h

theorem actualAngularChartInvContinuousAt {n : ℕ} (F : SphereMetric (Fin (n+1)))
    (x : Vec (Fin (n+1))) (hx : OnSphere x) (y : BoundaryUnitIndicatrix F x) :
    ContinuousAt (actualAngularChartInv F x hx y) y.val :=
  HasFDerivAt.continuousAt (𝕜:=ℝ) (E:=Vec (Fin (n+1))) (F:=↥(actualAngularSubmodule F x y.val)) (actualAngularChartInvDerivative F x hx y)

theorem actualAngularChartRawInv {n : ℕ} (F : SphereMetric (Fin (n+1)))
    (x : Vec (Fin (n+1))) (hx : OnSphere x) (y : BoundaryUnitIndicatrix F x)
    (v : BoundaryUnitIndicatrix F x)
    (hv : 0<actualAngularFunctional F x y.val ⟨v.val,v.property.1⟩) :
    actualAngularChartRaw F x y (actualAngularChartInv F x hx y v.val)=v.val := by
  let L := actualAngularFunctional F x y.val
  let Y : collapseTangentSubmodule x:=⟨y.val,y.property.1⟩
  let V : collapseTangentSubmodule x:=⟨v.val,v.property.1⟩
  let c := L Y/L V
  have hc : 0<c := div_pos (actualAngularFunctionalPos F x hx y) hv
  have hPV : actualBoundaryProjection x hx v.val=V := actualBoundaryProjectionInclusion x hx V
  have hQ : (actualAngularProjection F x hx y v.val).val=V-(L V/L Y) • Y := by
    change actualBoundaryProjection x hx v.val-
      (L (actualBoundaryProjection x hx v.val)/L Y) • Y=_
    rw [hPV]
  have hInv : (actualAngularChartInv F x hx y v.val).val=c • (V-(L V/L Y) • Y) := by
    unfold actualAngularChartInv
    change (L Y/L (actualBoundaryProjection x hx v.val)) • (actualAngularProjection F x hx y v.val).val=_
    rw [hPV,hQ]
  have hEq : Y+(actualAngularChartInv F x hx y v.val).val=c • V := by
    rw [hInv,smul_sub,smul_smul]
    have hh : c*(L V/L Y)=1 := by unfold c;rw [div_mul_div_cancel₀ (show L V≠0 from ne_of_gt hv),div_self (show L Y≠0 from ne_of_gt (actualAngularFunctionalPos F x hx y))]
    rw [hh,one_smul]
    abel
  have hVec := congrArg Subtype.val hEq
  unfold actualAngularChartRaw
  change (F.F x (Y+(actualAngularChartInv F x hx y v.val).val).val)⁻¹ • (Y+(actualAngularChartInv F x hx y v.val).val).val=v.val
  rw [hVec]
  change (F.F x (c • v.val))⁻¹ • (c • v.val)=v.val
  rw [F.posHomogeneous _ _ _ hx v.property.1 hc,v.property.2,mul_one,smul_smul,
    inv_mul_cancel₀ (ne_of_gt hc),one_smul]

theorem actualAngularFinrank {n : ℕ} (F : SphereMetric (Fin (n+1)))
    (hAtlas : HasAtlas (ι:=Fin (n+1)) n) (x : Vec (Fin (n+1))) (hx : OnSphere x)
    (y : BoundaryUnitIndicatrix F x) :
    Module.finrank ℝ (actualAngularSubmodule F x y.val)+1=n := by
  obtain ⟨C,q,hq,hxC⟩ := hAtlas x hx
  let E := actualChartTangentEquiv C q hq x hxC
  have hdim := E.finrank_eq
  rw [Module.finrank_pi_fintype,Module.finrank_self] at hdim
  simp only [Finset.card_univ, Fintype.card_fin,Finset.sum_const, nsmul_eq_mul,mul_one] at hdim
  let L := (actualAngularFunctional F x y.val).toLinearMap
  let Y : collapseTangentSubmodule x:=⟨y.val,y.property.1⟩
  have hL : Function.Surjective L := by
    intro a
    refine ⟨(a/L Y) • Y,?_⟩
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ (show L Y≠0 from ne_of_gt (actualAngularFunctionalPos F x hx y))]
  have hr : LinearMap.range L=⊤ := LinearMap.range_eq_top.mpr hL
  have he := LinearMap.finrank_range_add_finrank_ker L
  rw [hr,finrank_top,Module.finrank_self] at he
  change 1+Module.finrank ℝ (actualAngularSubmodule F x y.val)=Module.finrank ℝ (collapseTangentSubmodule x) at he
  rw [add_comm,he];exact hdim.symm

end
end HomogeneousRanders
