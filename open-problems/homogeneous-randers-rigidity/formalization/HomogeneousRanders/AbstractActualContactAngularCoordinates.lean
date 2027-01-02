import HomogeneousRanders.AbstractActualContactProbability
import HomogeneousRanders.ActualContactRadialChart

/-! Actual angular/radial coordinates of the arbitrary local
Finsler gauge. No spherical base is used; stereographic
coordinates parametrize the ordinary Euclidean velocity directions
inside the chart tangent space. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v
variable {m : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas (m+1) M I)

def abstractContactAngularUnit
    (i : I) (s : ℝ)
    (q : Vec (Fin (m+1))) (u : Vec (Fin m)) : Vec (Fin (m+1)) :=
  let w := actualStereoX s u
  (A.norm i q w)⁻¹ • w

def abstractContactRadialCoordinateMap
    (i : I) (s : ℝ)
    (z : ChartPhase (m+1)) : ChartPhase (m+1) :=
  (z.1,z.2 0 • abstractContactAngularUnit A i s z.1 (fun i=>z.2 i.succ))

def abstractContactRadialCoordinateInverse
    (i : I) (s : ℝ)
    (z : ChartPhase (m+1)) : ChartPhase (m+1) :=
  (z.1,Fin.cons (A.norm i z.1 z.2)
    (actualStereoY s (contactRoundDirection z.2)))

set_option linter.unusedSectionVars false in
theorem abstractContactAngularUnitNorm
    (i : I) (s : ℝ) (hs : s*s=1)
    (q : Vec (Fin (m+1))) (u : Vec (Fin m)) (hq : q∈(A.chart i).target) :
    A.norm i q (abstractContactAngularUnit A i s q u)=1 := by
  let w := actualStereoX s u
  have hw : OnSphere w := actualStereoXUnit s hs u
  have hwn : w≠0 := by
    intro h
    rw [h] at hw
    simp [OnSphere,dot] at hw
  have hr := A.normPositive i q w hq hwn
  unfold abstractContactAngularUnit
  rw [A.normHomogeneous i q w _ hq (inv_pos.mpr hr),inv_mul_cancel₀ hr.ne']

set_option linter.unusedSectionVars false in
theorem abstractContactAngularRoundDirection
    (i : I) (s : ℝ) (hs : s*s=1)
    (q : Vec (Fin (m+1))) (u : Vec (Fin m)) (hq : q∈(A.chart i).target) :
    contactRoundDirection (abstractContactAngularUnit A i s q u)=actualStereoX s u := by
  let w := actualStereoX s u
  have hw : OnSphere w := actualStereoXUnit s hs u
  have hwn : w≠0 := by intro h;rw [h] at hw;simp [OnSphere,dot] at hw
  have hr := A.normPositive i q w hq hwn
  unfold abstractContactAngularUnit
  rw [contactRoundDirectionScale w hwn _ (inv_pos.mpr hr)]
  simp [contactRoundDirection,roundLength,show dot w w=1 from hw]
  rfl

theorem abstractContactRadialCoordinateLeftInverse
    (i : I) (s : ℝ) (hs : s*s=1)
    (z : ChartPhase (m+1)) (hq : z.1∈(A.chart i).target) (hr : 0<z.2 0) :
    abstractContactRadialCoordinateInverse A i s (abstractContactRadialCoordinateMap A i s z)=z := by
  let u := fun i : Fin m=>z.2 i.succ
  let a := abstractContactAngularUnit A i s z.1 u
  have ha := abstractContactAngularUnitNorm A i s hs z.1 u hq
  change A.norm i z.1 a=1 at ha
  have han : a≠0 := by
    intro h
    rw [h] at ha
    rw [A.normZero i z.1 hq] at ha
    norm_num at ha
  unfold abstractContactRadialCoordinateInverse abstractContactRadialCoordinateMap
  change (z.1,Fin.cons (A.norm i z.1 (z.2 0 • a))
    (actualStereoY s (contactRoundDirection (z.2 0 • a))))=z
  rw [A.normHomogeneous i z.1 a _ hq hr,ha,mul_one,
    contactRoundDirectionScale a han _ hr,abstractContactAngularRoundDirection A i s hs z.1 u hq,
    actualStereoLeftInverse s hs]
  apply Prod.ext
  · rfl
  · funext j
    refine Fin.cases ?_ (fun i=>?_) j <;> rfl

set_option linter.unusedSectionVars false in
theorem abstractContactRadialCoordinateRightInverse
    (i : I) (s : ℝ) (hs : s*s=1)
    (z : ChartPhase (m+1)) (hq : z.1∈(A.chart i).target) (hv : z.2≠0)
    (hdir : contactRoundDirection z.2∈actualStereoDomain s) :
    abstractContactRadialCoordinateMap A i s (abstractContactRadialCoordinateInverse A i s z)=z := by
  let w := contactRoundDirection z.2
  have hR := roundLengthPositive z.2 hv
  have hw := contactRoundDirectionUnit z.2 hv
  have hr := A.normPositive i z.1 z.2 hq hv
  unfold abstractContactRadialCoordinateMap abstractContactRadialCoordinateInverse abstractContactAngularUnit
  simp only [Fin.cons_zero,Fin.cons_succ]
  rw [actualStereoRightInverse s hs w hw hdir]
  change (z.1,A.norm i z.1 z.2 •
    ((A.norm i z.1 ((roundLength z.2)⁻¹ • z.2))⁻¹ •
      ((roundLength z.2)⁻¹ • z.2)))=z
  rw [A.normHomogeneous i z.1 z.2 _ hq (inv_pos.mpr hR),smul_smul,smul_smul]
  have he : A.norm i z.1 z.2 *
      (((roundLength z.2)⁻¹*A.norm i z.1 z.2)⁻¹)*
      (roundLength z.2)⁻¹=1 := by field_simp [hR.ne',hr.ne']
  rw [he,one_smul]

end
end HomogeneousRanders
