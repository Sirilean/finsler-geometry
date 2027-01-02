import HomogeneousRanders.ActualSU2WronskianBridge
import HomogeneousRanders.ScalarJacobiAreaEstimate

/-! The physical Killing Gram is the actual scalar Jacobi
matrix pencil with explicit positive initial Cholesky factor.
This theorem keeps the original actual fields, original
metric, initial derivative coefficients and normalized
Wronskian linked throughout. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff Interval
open Set

theorem actualSU2GramPencilEntries (F : SphereMetric (QIndex 1))
    (γ J K : ℝ → Vec (QIndex 1)) (hγ : UnitGeodesic 3 F γ)
    (hJ : NormalJacobi 3 F γ J) (hK : NormalJacobi 3 F γ K)
    (hAtlas : HasAtlas (ι:=QIndex 1) 3) (κ f fp g gp : ℝ → ℝ)
    (hκ : ∀ C : SphereChart (QIndex 1) 3, ∀ t, γ t∈C.X '' C.U →
       let q := fun r => C.Y (γ r)
       let v := deriv q
       let L := chartEnergy F C
       ∀ u, bilinear (gMatrix L (q t) (v t)) (v t) u=0 →
       matrixAct (curvatureMatrix L (q t) (v t)) u=κ t • u)
    (hf0 : f 0=1) (hfp0 : fp 0=0) (hg0 : g 0=0) (hgp0 : gp 0=1)
    (hf : ∀ t, HasDerivAt f (fp t) t)
    (hfp : ∀ t, HasDerivAt fp (-κ t*f t) t)
    (hg : ∀ t, HasDerivAt g (gp t) t)
    (hgp : ∀ t, HasDerivAt gp (-κ t*g t) t)
    (hW : ∀ t, f t*gp t-fp t*g t=1)
    (a b c d : ℝ)
    (hD : actualAmbientCovariant F γ J hγ hAtlas 0=a • J 0+c • K 0)
    (hE : actualAmbientCovariant F γ K hγ hAtlas 0=b • J 0+d • K 0) :
    let m := actualJacobiMetricPair F γ J J 0
    let n := actualJacobiMetricPair F γ J K 0
    let p := actualJacobiMetricPair F γ K K 0
    ∀ t,
      actualJacobiMetricPair F γ J J t=(f t+g t*a)^2*m+
        2*(f t+g t*a)*(g t*c)*n+(g t*c)^2*p ∧
      actualJacobiMetricPair F γ K K t=(g t*b)^2*m+
        2*(g t*b)*(f t+g t*d)*n+(f t+g t*d)^2*p ∧
      actualJacobiMetricPair F γ J K t=(f t+g t*a)*(g t*b)*m+
        ((f t+g t*a)*(f t+g t*d)+(g t*c)*(g t*b))*n+
        (g t*c)*(f t+g t*d)*p := by
  let m := actualJacobiMetricPair F γ J J 0
  let n := actualJacobiMetricPair F γ J K 0
  let p := actualJacobiMetricPair F γ K K 0
  let D := actualAmbientCovariant F γ J hγ hAtlas
  let E := actualAmbientCovariant F γ K hγ hAtlas
  have hx := (hγ.2.1 0).1
  have hy := (hγ.2.1 0).2.1
  have hyv : deriv γ 0≠0 := by
    intro he;have h := (hγ.2.1 0).2.2;rw [he,F.zero _ hx] at h;norm_num at h
  have hsym : actualJacobiMetricPair F γ K J 0=n := by
    unfold actualJacobiMetricPair n
    exact actualPrimalHessianSymm F _ _ _ _ hx hy hyv
  have hpair (X Y : ℝ → Vec (QIndex 1)) (r s v w : ℝ)
      (hX : X 0=r • J 0+s • K 0) (hY : Y 0=v • J 0+w • K 0) :
      actualJacobiMetricPair F γ X Y 0=r*v*m+(r*w+s*v)*n+s*w*p := by
    unfold actualJacobiMetricPair
    rw [hX,hY,fibreHessianLinearCombination]
    change r*v*m+r*w*n+s*v*actualJacobiMetricPair F γ K J 0+s*w*p=_
    rw [hsym]
    ring
  have hJform : J 0=(1:ℝ) • J 0+(0:ℝ) • K 0 := by simp
  have hKform : K 0=(0:ℝ) • J 0+(1:ℝ) • K 0 := by simp
  have hDD := hpair D D a c a c hD hD
  have hEE := hpair E E b d b d hE hE
  have hDE := hpair D E a c b d hD hE
  have hDJ := hpair D J a c 1 0 hD hJform
  have hJD := hpair J D 1 0 a c hJform hD
  have hEK := hpair E K b d 0 1 hE hKform
  have hKE := hpair K E 0 1 b d hKform hE
  have hDK := hpair D K a c 0 1 hD hKform
  have hJE := hpair J E 1 0 b d hJform hE
  dsimp only
  intro t
  have hm := actualGlobalJacobiGramExpansion F γ J J hγ hJ hJ hAtlas κ f fp g gp hκ
    hf0 hfp0 hg0 hgp0 hf hfp hg hgp hW t
  have hp := actualGlobalJacobiGramExpansion F γ K K hγ hK hK hAtlas κ f fp g gp hκ
    hf0 hfp0 hg0 hgp0 hf hfp hg hgp hW t
  have hn := actualGlobalJacobiGramExpansion F γ J K hγ hJ hK hAtlas κ f fp g gp hκ
    hf0 hfp0 hg0 hgp0 hf hfp hg hgp hW t
  rw [hDD,hDJ,hJD] at hm
  rw [hEE,hEK,hKE] at hp
  rw [hDE,hDK,hJE] at hn
  exact ⟨by convert hm using 1; ring,
    by convert hp using 1; ring, by convert hn using 1; ring⟩

theorem scalarPencilPositiveFromDetSquare (f g : ℝ → ℝ) (a b c d T P : ℝ)
    (hf : Continuous f) (hg : Continuous g) (hf0 : f 0=1) (hg0 : g 0=0)
    (hT : 0≤T) (hP : 0<P)
    (D : ℝ → ℝ)
    (hD : ∀ t∈Icc (0:ℝ) T, 0<D t)
    (he : ∀ t∈Icc (0:ℝ) T, D t=(P*scalarAreaPencilDet f g a b c d t)^2) :
    ∀ t∈Icc (0:ℝ) T, 0<scalarAreaPencilDet f g a b c d t := by
  have _ := hT.trans (le_refl T)
  have _ := hP.ne'
  let φ := scalarAreaPencilDet f g a b c d
  have hc : Continuous φ := by unfold φ scalarAreaPencilDet;fun_prop
  have h0 : φ 0=1 := by simp [φ,scalarAreaPencilDet,hf0,hg0]
  intro t ht
  by_contra! hn
  have hs : 0∈φ '' Icc (0:ℝ) t :=
    intermediate_value_Icc' ht.1 hc.continuousOn ⟨hn,by rw [h0];norm_num⟩
  obtain ⟨r,hr,heq⟩ := hs
  have hr' : r∈Icc (0:ℝ) T := ⟨hr.1,hr.2.trans ht.2⟩
  have hp := hD r hr'
  rw [he r hr'] at hp
  change φ r=0 at heq
  change 0<(P*φ r)^2 at hp
  rw [heq,mul_zero] at hp
  norm_num at hp

end
end HomogeneousRanders
