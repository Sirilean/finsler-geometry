import HomogeneousRanders.ActualContactExteriorDensityIdentification

/-! Explicit radial/angular coordinates on every genuine slit
sphere chart. The angular coordinate is an ordinary stereographic
coordinate of the round direction of the original chart velocity;
the radius is its actual F-norm, not a round or auxiliary norm. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set
open scoped ContDiff

def contactChartRadius {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q v : Vec (Fin n)) : ℝ :=
  F.F (C.X q) (fderiv ℝ C.X q v)

def contactAngularUnit {ι : Type*} [Fintype ι] {m : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι (m+1)) (s : ℝ)
    (q : Vec (Fin (m+1))) (u : Vec (Fin m)) : Vec (Fin (m+1)) :=
  let w := actualStereoX s u
  (contactChartRadius F C q w)⁻¹ • w

def contactRadialCoordinateMap {ι : Type*} [Fintype ι] {m : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι (m+1)) (s : ℝ)
    (z : ChartPhase (m+1)) : ChartPhase (m+1) :=
  (z.1,z.2 0 • contactAngularUnit F C s z.1 (fun i=>z.2 i.succ))

def contactRoundDirection {n : ℕ} (v : Vec (Fin n)) : Vec (Fin n) :=
  (roundLength v)⁻¹ • v

def contactRadialCoordinateInverse {ι : Type*} [Fintype ι] {m : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι (m+1)) (s : ℝ)
    (z : ChartPhase (m+1)) : ChartPhase (m+1) :=
  (z.1,Fin.cons (contactChartRadius F C z.1 z.2)
    (actualStereoY s (contactRoundDirection z.2)))

theorem contactChartRadiusPositive {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q v : Vec (Fin n))
    (hq : q∈C.U) (hv : v≠0) : 0<contactChartRadius F C q v :=
  F.positive _ _ (C.sphereImage q hq) (C.tangentImage q hq v)
    (chartTangentNonzero C q v hq hv)

theorem contactChartRadiusScale {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q v : Vec (Fin n))
    (hq : q∈C.U) (r : ℝ) (hr : 0<r) :
    contactChartRadius F C q (r • v)=r*contactChartRadius F C q v := by
  unfold contactChartRadius
  rw [map_smul]
  exact F.posHomogeneous _ _ _ (C.sphereImage q hq) (C.tangentImage q hq v) hr

theorem contactAngularUnitNorm {ι : Type*} [Fintype ι] {m : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι (m+1)) (s : ℝ) (hs : s*s=1)
    (q : Vec (Fin (m+1))) (u : Vec (Fin m)) (hq : q∈C.U) :
    contactChartRadius F C q (contactAngularUnit F C s q u)=1 := by
  let w := actualStereoX s u
  have hw : OnSphere w := actualStereoXUnit s hs u
  have hwn : w≠0 := by
    intro h
    rw [h] at hw
    simp [OnSphere,dot] at hw
  have hr := contactChartRadiusPositive F C q w hq hwn
  unfold contactAngularUnit
  rw [contactChartRadiusScale F C q w hq _ (inv_pos.mpr hr),inv_mul_cancel₀ hr.ne']

theorem contactRoundDirectionUnit {n : ℕ} (v : Vec (Fin n)) (hv : v≠0) :
    OnSphere (contactRoundDirection v) := by
  have hR := roundLengthPositive v hv
  have hs : (roundLength v)^2=dot v v := Real.sq_sqrt (roundDotSelfNonneg v)
  unfold OnSphere contactRoundDirection
  rw [dotSmulLeft,dotSmulRight,←hs]
  field_simp [hR.ne']

theorem contactRoundDirectionScale {n : ℕ} (v : Vec (Fin n)) (hv : v≠0)
    (r : ℝ) (hr : 0<r) : contactRoundDirection (r • v)=contactRoundDirection v := by
  have hR := roundLengthPositive v hv
  have hscale : roundLength (r • v)=r*roundLength v := by
    unfold roundLength
    rw [dotSmulLeft,dotSmulRight,show r*(r*dot v v)=r^2*dot v v by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_of_pos hr]
  unfold contactRoundDirection
  rw [hscale,smul_smul]
  congr 1
  field_simp [hr.ne',hR.ne']

theorem contactAngularRoundDirection {ι : Type*} [Fintype ι] {m : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι (m+1)) (s : ℝ) (hs : s*s=1)
    (q : Vec (Fin (m+1))) (u : Vec (Fin m)) (hq : q∈C.U) :
    contactRoundDirection (contactAngularUnit F C s q u)=actualStereoX s u := by
  let w := actualStereoX s u
  have hw : OnSphere w := actualStereoXUnit s hs u
  have hwn : w≠0 := by intro h;rw [h] at hw;simp [OnSphere,dot] at hw
  have hr := contactChartRadiusPositive F C q w hq hwn
  unfold contactAngularUnit
  rw [contactRoundDirectionScale w hwn _ (inv_pos.mpr hr)]
  simp [contactRoundDirection,roundLength,show dot w w=1 from hw]
  rfl

theorem contactRadialCoordinateLeftInverse {ι : Type*} [Fintype ι] {m : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι (m+1)) (s : ℝ) (hs : s*s=1)
    (z : ChartPhase (m+1)) (hq : z.1∈C.U) (hr : 0<z.2 0) :
    contactRadialCoordinateInverse F C s (contactRadialCoordinateMap F C s z)=z := by
  let u := fun i : Fin m=>z.2 i.succ
  let a := contactAngularUnit F C s z.1 u
  have ha : contactChartRadius F C z.1 a = 1 := contactAngularUnitNorm F C s hs z.1 u hq
  have han : a≠0 := by
    intro h
    rw [h] at ha
    simp [contactChartRadius,F.zero _ (C.sphereImage _ hq)] at ha
  unfold contactRadialCoordinateInverse contactRadialCoordinateMap
  change (z.1,Fin.cons (contactChartRadius F C z.1 (z.2 0 • a))
    (actualStereoY s (contactRoundDirection (z.2 0 • a))))=z
  rw [contactChartRadiusScale F C z.1 a hq _ hr,ha,mul_one,
    contactRoundDirectionScale a han _ hr,show contactRoundDirection a=actualStereoX s u from contactAngularRoundDirection F C s hs z.1 u hq,
    actualStereoLeftInverse s hs]
  apply Prod.ext
  · rfl
  · funext j
    refine Fin.cases ?_ (fun i=>?_) j <;> rfl

theorem contactRadialCoordinateRightInverse {ι : Type*} [Fintype ι] {m : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι (m+1)) (s : ℝ) (hs : s*s=1)
    (z : ChartPhase (m+1)) (hq : z.1∈C.U) (hv : z.2≠0)
    (hdir : contactRoundDirection z.2∈actualStereoDomain s) :
    contactRadialCoordinateMap F C s (contactRadialCoordinateInverse F C s z)=z := by
  let w := contactRoundDirection z.2
  have hR := roundLengthPositive z.2 hv
  have hw := contactRoundDirectionUnit z.2 hv
  have hr := contactChartRadiusPositive F C z.1 z.2 hq hv
  unfold contactRadialCoordinateMap contactRadialCoordinateInverse contactAngularUnit
  simp only [Fin.cons_zero,Fin.cons_succ]
  rw [actualStereoRightInverse s hs w hw hdir]
  change (z.1,contactChartRadius F C z.1 z.2 •
    ((contactChartRadius F C z.1 ((roundLength z.2)⁻¹ • z.2))⁻¹ •
      ((roundLength z.2)⁻¹ • z.2)))=z
  rw [contactChartRadiusScale F C z.1 z.2 hq _ (inv_pos.mpr hR),smul_smul,smul_smul]
  have he : contactChartRadius F C z.1 z.2 *
      (((roundLength z.2)⁻¹*contactChartRadius F C z.1 z.2)⁻¹)*
      (roundLength z.2)⁻¹=1 := by field_simp [hR.ne',hr.ne']
  rw [he,one_smul]

end
end HomogeneousRanders
