import HomogeneousRanders.ActualJacobiCovariantConverse

/-! Construct a genuine global zero-initial normal Jacobi field
from an actual nonzero normal field. The scalar inverse
fundamental combination g'J−g DJ is parallel by the proved
canonical equation. Multiplying by g gives the required field;
no new parallel frame or variational field is postulated. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

def actualZeroInitialJacobiField {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (γ J : ℝ → Vec ι) (hγ : UnitGeodesic n F γ)
    (hAtlas : HasAtlas (ι:=ι) n) (g gp : ℝ → ℝ) (t : ℝ) : Vec ι :=
  (g t*gp t) • J t+(-(g t)^2) • actualAmbientCovariant F γ J hγ hAtlas t

theorem actualZeroInitialJacobiFieldSpec {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (γ J : ℝ → Vec ι) (hγ : UnitGeodesic n F γ)
    (hJ : NormalJacobi n F γ J) (hAtlas : HasAtlas (ι:=ι) n)
    (κ g gp : ℝ → ℝ) (hκs : ContDiff ℝ ∞ κ)
    (hg : ∀ t, HasDerivAt g (gp t) t) (hgp : ∀ t, HasDerivAt gp (-κ t*g t) t)
    (hκ : ∀ C : SphereChart ι n, ∀ t, γ t∈C.X '' C.U →
      let q := fun r => C.Y (γ r)
      let v := deriv q
      let L := chartEnergy F C
      ∀ w, bilinear (gMatrix L (q t) (v t)) (v t) w=0 →
        matrixAct (curvatureMatrix L (q t) (v t)) w=κ t • w) :
    NormalJacobi n F γ (actualZeroInitialJacobiField F γ J hγ hAtlas g gp) := by
  let D := actualAmbientCovariant F γ J hγ hAtlas
  let a := fun t => g t*gp t
  let b := fun t => -(g t)^2
  let Z := actualZeroInitialJacobiField F γ J hγ hAtlas g gp
  obtain ⟨hgs,hgps⟩ := scalarJacobiSolutionsSmooth κ g gp hκs hg hgp
  have hDs := actualAmbientCovariantSmooth F γ J hγ hJ hAtlas
  have hZ : ContDiff ℝ ∞ Z := ((hgs.mul hgps).smul hJ.1).add (((hgs.pow 2).neg).smul hDs)
  refine ⟨hZ,?_,?_⟩
  · intro t
    have hDt := actualAmbientCovariantTangent F γ J hγ hJ hAtlas t
    have hDn := actualAmbientCovariantNormal F γ J hγ hJ hAtlas t
    constructor
    · change dot (γ t) (a t • J t+b t • D t)=0
      rw [dotAddRight,dotSmulRight,dotSmulRight,show dot (γ t) (J t)=0 from (hJ.2.1 t).1,
        show dot (γ t) (D t)=0 from hDt,mul_zero,mul_zero,add_zero]
    · change fibreHessian F.F (γ t) (deriv γ t) (deriv γ t) (a t • J t+b t • D t)=0
      unfold fibreHessian
      rw [map_add,map_smul,map_smul]
      change a t*fibreHessian F.F (γ t) (deriv γ t) (deriv γ t) (J t)+
        b t*fibreHessian F.F (γ t) (deriv γ t) (deriv γ t) (D t)=0
      rw [(hJ.2.1 t).2,hDn,mul_zero,mul_zero,add_zero]
  · intro C t ht
    let q := fun r => C.Y (γ r)
    let v := deriv q
    let j := fun r => fderiv ℝ C.Y (γ r) (J r)
    let L := chartEnergy F C
    let d := fun r => coordinateCovariantAt L q v j r
    let z := fun r => fderiv ℝ C.Y (γ r) (Z r)
    let l := fun r => a r • j r+b r • d r
    let a' := fun r => (gp r)^2
    let b' := fun r => -(g r*gp r)
    let l' := fun r => a' r • j r+b' r • d r
    obtain ⟨U,hU,hCU⟩ := C.relativelyOpen
    have hUt : γ t∈U := by rw [hCU] at ht;exact ht.1
    have hnear : ∀ᶠ r in nhds t, γ r∈C.X '' C.U := by
      filter_upwards [hγ.1.continuous.continuousAt.eventually (hU.mem_nhds hUt)] with r hr
      rw [hCU];exact ⟨hr,(hγ.2.1 r).1⟩
    have hreg : ∀ r, γ r∈C.X '' C.U → z r=l r := by
      intro r hr
      have hD := actualAmbientCovariantRegistration F C γ J hγ hJ hAtlas r hr
      have hq : q r∈C.U := chartInverseInDomain C _ hr
      have hbase : C.X (q r)=γ r := C.rightInverse _ hr
      change D r=fderiv ℝ C.X (q r) (d r) at hD
      change fderiv ℝ C.Y (γ r) (a r • J r+b r • D r)=_
      rw [map_add,map_smul,map_smul,hD,←hbase,chartDifferentialLeftInverse C (q r) (d r) hq]
      rw [hbase]
    have hzl : z=ᶠ[nhds t] l := by filter_upwards [hnear] with r hr;exact hreg r hr
    have hdreg : ∀ r, γ r∈C.X '' C.U →
        coordinateCovariantAt L q v l r=l' r := by
      intro r hr
      have hj := (actualChartJacobiSmooth F C γ J hγ hJ r hr).differentiableAt (by simp)
      have hd := (actualCoordinateCovariantJacobiRate F C γ J hγ hJ r hr).differentiableAt
      have ha := (hg r).mul (hgp r)
      have hb := ((hg r).pow 2).neg
      have he := coordinateCovariantLinearCombination L q v j d a b r _ _ ha hb hj hd
      have hsecond := actualCoordinateJacobiSecondCovariant F C γ J hγ hJ r hr
      have hR := hκ C r hr (j r) (actualChartJacobiNormal F C γ J hγ hJ r hr)
      change coordinateCovariantAt L q v d r = -matrixAct (curvatureMatrix L (q r) (v r)) (j r) at hsecond
      change matrixAct (curvatureMatrix L (q r) (v r)) (j r)=κ r • j r at hR
      rw [hR] at hsecond
      simp only [Nat.cast_ofNat,show (2:ℕ)-1=1 from rfl,pow_one] at he
      change coordinateCovariantAt L q v l r=
        ((gp r)*gp r+g r*(-κ r*g r)) • j r+
          a r • d r+(-(2*g r*gp r)) • d r+b r • coordinateCovariantAt L q v d r at he
      rw [hsecond] at he
      rw [he]
      funext i
      simp [l',a',b',a,b,Pi.add_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul]
      ring
    have hdl : (fun r => coordinateCovariantAt L q v l r)=ᶠ[nhds t] l' := by
      filter_upwards [hnear] with r hr
      exact hdreg r hr
    have hdz : (fun r => coordinateCovariantAt L q v z r)=ᶠ[nhds t] l' := by
      filter_upwards [hzl.eventuallyEq_nhds,hdl] with r hr hh
      exact (covariantAtCongrEventually L q v z q v l r rfl rfl hr).trans hh
    have hj := (actualChartJacobiSmooth F C γ J hγ hJ t ht).differentiableAt (by simp)
    have hd := (actualCoordinateCovariantJacobiRate F C γ J hγ hJ t ht).differentiableAt
    have ha' := (hgp t).pow 2
    have hb' := ((hg t).mul (hgp t)).neg
    have h2 := coordinateCovariantLinearCombination L q v j d a' b' t _ _ ha' hb' hj hd
    have hsecond := actualCoordinateJacobiSecondCovariant F C γ J hγ hJ t ht
    have hR := hκ C t ht (j t) (actualChartJacobiNormal F C γ J hγ hJ t ht)
    change coordinateCovariantAt L q v d t = -matrixAct (curvatureMatrix L (q t) (v t)) (j t) at hsecond
    change matrixAct (curvatureMatrix L (q t) (v t)) (j t)=κ t • j t at hR
    rw [hR] at hsecond
    simp only [Nat.cast_ofNat,show (2:ℕ)-1=1 from rfl,pow_one] at h2
    change coordinateCovariantAt L q v l' t=
      (2*gp t*(-κ t*g t)) • j t+a' t • d t+
      (-(gp t*gp t+g t*(-κ t*g t))) • d t+
      b' t • coordinateCovariantAt L q v d t at h2
    rw [hsecond] at h2
    have h2' : coordinateCovariantAt L q v l' t=(-κ t) • l t := by
      rw [h2]
      funext i
      simp [l,a',b',a,b,Pi.add_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul]
      ring
    have hzN : bilinear (gMatrix L (q t) (v t)) (v t) (z t)=0 := by
      rw [hzl.eq_of_nhds]
      unfold l
      rw [bilinearAddSecond,bilinearSmulSecondActual,bilinearSmulSecondActual,
        actualChartJacobiNormal F C γ J hγ hJ t ht,
        actualCoordinateCovariantNormal F C γ J hγ hJ t ht,mul_zero,mul_zero,add_zero]
    have hZκ := hκ C t ht (z t) hzN
    have hDz : coordinateCovariantAt L q v (fun r => coordinateCovariantAt L q v z r) t=
      -matrixAct (curvatureMatrix L (q t) (v t)) (z t) := by
      rw [covariantAtCongrEventually L q v _ q v l' t rfl rfl hdz,
        h2',←hzl.eq_of_nhds,hZκ,neg_smul]
    have hzs : ContDiffAt ℝ ∞ z t := by
      have hY := C.smoothY.contDiffAt (C.YdomainOpen.mem_nhds (C.imageInYdomain ht))
      exact ((hY.fderiv_right (by simp)).comp t hγ.1.contDiffAt).clm_apply hZ.contDiffAt
    exact actualCoordinateSecondCovariantConverse F C γ hγ t ht z hzs hDz

theorem actualZeroInitialJacobiInitial {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (γ J : ℝ → Vec ι) (hγ : UnitGeodesic n F γ)
    (hJ : NormalJacobi n F γ J) (hAtlas : HasAtlas (ι:=ι) n)
    (κ g gp : ℝ → ℝ) (hκs : ContDiff ℝ ∞ κ)
    (hg : ∀ t, HasDerivAt g (gp t) t) (hgp : ∀ t, HasDerivAt gp (-κ t*g t) t)
    (hg0 : g 0=0) (hgp0 : gp 0=1) :
    let Z := actualZeroInitialJacobiField F γ J hγ hAtlas g gp
    Z 0=0 ∧ deriv Z 0=J 0 := by
  have _ := hκs.continuous
  let D := actualAmbientCovariant F γ J hγ hAtlas
  let Z := actualZeroInitialJacobiField F γ J hγ hAtlas g gp
  change Z 0=0 ∧ deriv Z 0=J 0
  constructor
  · simp [Z,actualZeroInitialJacobiField,hg0]
  · have hDs := actualAmbientCovariantSmooth F γ J hγ hJ hAtlas
    have h1 := ((hg 0).mul (hgp 0)).smul ((hJ.1.differentiable (by simp) 0).hasDerivAt)
    have h2 := (((hg 0).pow 2).neg).smul ((hDs.differentiable (by simp) 0).hasDerivAt)
    have h := h1.add h2
    exact h.deriv.trans (by simp [hg0,hgp0])

end
end HomogeneousRanders
