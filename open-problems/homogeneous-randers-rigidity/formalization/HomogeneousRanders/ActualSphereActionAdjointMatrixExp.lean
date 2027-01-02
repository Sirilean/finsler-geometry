import HomogeneousRanders.ActualSphereActionCompactRankOneClassification
import HomogeneousRanders.ActualSphereActionFiniteHilbertUnits

/-! The actual adjoint representation of the compact group is
a continuous unit-valued representation of its matrix
direction space. Its group exponential acts by the genuine
Banach-algebra exponential of ad_x, proved by a differential
equation and explicit integrating factor. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

private abbrev adjEndInst0 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : NormedRing (E →L[ℝ] E) := inferInstance
local instance adjMatInst0 (D : ActualFiniteMatrixEmbedding G) : NormedRing (actualMatrixGroupDirections D →L[ℝ] actualMatrixGroupDirections D) := adjEndInst0 (actualMatrixGroupDirections D)

private abbrev adjEndInst1 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : NormedAlgebra ℝ (E →L[ℝ] E) := inferInstance
local instance adjMatInst1 (D : ActualFiniteMatrixEmbedding G) : NormedAlgebra ℝ (actualMatrixGroupDirections D →L[ℝ] actualMatrixGroupDirections D) := adjEndInst1 (actualMatrixGroupDirections D)

private abbrev adjEndInst2 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Monoid (E →L[ℝ] E) := inferInstance
local instance adjMatInst2 (D : ActualFiniteMatrixEmbedding G) : Monoid (actualMatrixGroupDirections D →L[ℝ] actualMatrixGroupDirections D) := adjEndInst2 (actualMatrixGroupDirections D)

private abbrev adjEndInst3 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : NonUnitalSeminormedRing (E →L[ℝ] E) := inferInstance
local instance adjMatInst3 (D : ActualFiniteMatrixEmbedding G) : NonUnitalSeminormedRing (actualMatrixGroupDirections D →L[ℝ] actualMatrixGroupDirections D) := adjEndInst3 (actualMatrixGroupDirections D)

private abbrev adjEndInst4 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : IsTopologicalRing (E →L[ℝ] E) := inferInstance
local instance adjMatInst4 (D : ActualFiniteMatrixEmbedding G) : IsTopologicalRing (actualMatrixGroupDirections D →L[ℝ] actualMatrixGroupDirections D) := adjEndInst4 (actualMatrixGroupDirections D)

def actualMatrixAdjointUnit (D:ActualFiniteMatrixEmbedding G):
    G→*(actualMatrixGroupDirections D→L[ℝ]actualMatrixGroupDirections D)ˣ where
  toFun g:=
    {val:=(actualMatrixGroupAd D g).toContinuousLinearMap
     inv:=(actualMatrixGroupAd D g⁻¹).toContinuousLinearMap
     val_inv:=by
       apply ContinuousLinearMap.ext; intro x
       change actualMatrixGroupAd D g (actualMatrixGroupAd D g⁻¹ x)=x
       simpa only [inv_inv] using actualMatrixGroupAd_inv_cancel D g⁻¹ x
     inv_val:=by apply ContinuousLinearMap.ext; intro x;exact actualMatrixGroupAd_inv_cancel D g x}
  map_one':=by
    apply Units.ext
    apply ContinuousLinearMap.ext; intro x
    change actualMatrixGroupAd D 1 x=x
    rw [actualMatrixGroupAd_one];rfl
  map_mul' g h:=by
    apply Units.ext
    apply ContinuousLinearMap.ext; intro x
    change actualMatrixGroupAd D (g*h) x=actualMatrixGroupAd D g (actualMatrixGroupAd D h x)
    rw [actualMatrixGroupAd_mul];rfl

theorem actualMatrixAdjointUnit_continuous [T2Space G] [MeasurableSpace G] [BorelSpace G] (D:ActualFiniteMatrixEmbedding G):
    Continuous (actualMatrixAdjointUnit D):=by
  apply Units.continuous_iff.mpr
  have hc:Continuous (fun g:G=>(actualMatrixGroupAd D g).toContinuousLinearMap):=
    actualFiniteEndomorphism_continuous _ (actualMatrixGroupAd_continuous D)
  exact ⟨hc,hc.comp continuous_inv⟩

variable [T2Space G] [MeasurableSpace G] [BorelSpace G]

theorem actualMatrixGroupAd_exp_derivative_all (D:ActualFiniteMatrixEmbedding G)
    (x y:actualMatrixGroupDirections D) (t:ℝ):
    HasDerivAt (fun s:ℝ=>actualMatrixGroupAd D (actualMatrixGroupExp D (s • x)) y)
      (actualMatrixGroupBracket D x (actualMatrixGroupAd D (actualMatrixGroupExp D (t • x)) y)) t:=by
  let z:=actualMatrixGroupAd D (actualMatrixGroupExp D (t • x)) y
  let f:=fun s:ℝ=>actualMatrixGroupAd D (actualMatrixGroupExp D (s • x)) z
  have hf:HasDerivAt f (actualMatrixGroupBracket D x z) 0:=actualMatrixGroupAd_exp_derivative_subtype D x z
  have hShift:HasDerivAt (fun s:ℝ=>f (s-t)) (actualMatrixGroupBracket D x z) t:=by
    have hd:HasDerivAt (fun s:ℝ=>s-t) 1 t:=(hasDerivAt_id t).sub_const t
    have hh:HasDerivAt f (actualMatrixGroupBracket D x z) (t-t):=by simpa using hf
    simpa only [one_smul] using hh.scomp (h:=fun s:ℝ=>s-t) t hd
  have he:(fun s:ℝ=>f (s-t))=
      (fun s:ℝ=>actualMatrixGroupAd D (actualMatrixGroupExp D (s • x)) y):=by
    funext s
    change actualMatrixGroupAd D (actualMatrixGroupExp D ((s-t) • x))
      (actualMatrixGroupAd D (actualMatrixGroupExp D (t • x)) y)=_
    rw [←LinearMap.comp_apply,←actualMatrixGroupAd_mul,
      ←actualMatrixGroupExp_smul_add D x (s-t) t,show s-t+t=s by ring]
  rwa [he] at hShift

theorem actualMatrixAdjointExp_value (D:ActualFiniteMatrixEmbedding G)
    (x:actualMatrixGroupDirections D) (t:ℝ):
    (actualMatrixAdjointUnit D (actualMatrixGroupExp D (t • x))).val=
      NormedSpace.exp ℝ (t • (actualMatrixBracketMap D x).toContinuousLinearMap):=by
  let L:=actualMatrixGroupDirections D
  let A: L→L[ℝ]L:=(actualMatrixBracketMap D x).toContinuousLinearMap
  let M:=fun s:ℝ=>NormedSpace.exp ℝ (s • (-A))
  have hM:∀ s,HasDerivAt M (M s*(-A)) s:=fun s=>hasDerivAt_exp_smul_const (-A) s
  apply ContinuousLinearMap.ext; intro y
  let Y:=fun s:ℝ=>actualMatrixGroupAd D (actualMatrixGroupExp D (s • x)) y
  have hY:∀ s,HasDerivAt Y (A (Y s)) s:=fun s=>actualMatrixGroupAd_exp_derivative_all D x y s
  let c:=fun s:ℝ=>M s (Y s)
  have hc:∀ s,HasDerivAt c 0 s:=by
    intro s
    simpa only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.neg_apply,map_neg,neg_add_cancel]
      using (hM s).clm_apply (hY s)
  have hc0:c 0=y:=by
    simp [c,M,Y,actualMatrixGroupExp_zero,actualMatrixGroupAd_one,NormedSpace.exp_zero]
  have he:M t (Y t)=y:=(actualDerivativeZero_curve_constant c hc t).trans hc0
  let E:=NormedSpace.exp ℝ (t • A)
  have cancel (R:Type _) [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] (a:R) :
      NormedSpace.exp ℝ (t • a)*NormedSpace.exp ℝ (t • (-a))=1 := by
    rw [←NormedSpace.exp_add_of_commute (((Commute.refl a).smul_left t).neg_right.smul_right t)]
    simp [smul_neg,NormedSpace.exp_zero]
  have hE:E*M t=1:=cancel (L→L[ℝ]L) A
  change Y t=E y
  calc
    Y t=(E*M t) (Y t):=by rw [hE];rfl
    _=E (M t (Y t)):=rfl
    _=E y:=by rw [he]

end
end HomogeneousRanders
