import HomogeneousRanders.SphereSimplyConnectedTopological
import HomogeneousRanders.ActualNavigationIsometryGeometry
import HomogeneousRanders.ChartHessian

/-! A genuine smooth two-chart atlas of each coordinate sphere.
The existing explicit stereographic inverse identities are used
as equalities of ambient functions. Derivative tangent surjectivity
is proved by actual normalized sphere curves, not assumed. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff BigOperators
open Filter Topology Set
variable {n : ℕ}

theorem actualStereoNorthInvSmooth :
    ContDiff ℝ ∞ (stereoNorthInv (n:=n)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro q
  have hd : dot q q+1≠0 := by linarith [stereoDotNonneg q]
  have hdot : ContDiff ℝ ∞ (fun u : Vec (Fin n)=>dot u u) := by
    unfold dot
    fun_prop
  have hD : ContDiffAt ℝ ∞ (fun u : Vec (Fin n)=>dot u u+1) q :=
    (hdot.add contDiff_const).contDiffAt
  apply contDiffAt_pi.2
  intro j
  refine Fin.cases ?_ (fun i=>?_) j
  · simp only [stereoNorthInvHead]
    exact ((hdot.sub contDiff_const).contDiffAt).div hD hd
  · simp only [stereoNorthInv,Fin.cons_succ,Pi.smul_apply,smul_eq_mul]
    exact ((contDiffAt_const.div hD hd).mul (by fun_prop))

theorem actualStereoNorthCoordSmoothAt (x : Vec (Fin (n+1))) (hx : x 0≠1) :
    ContDiffAt ℝ ∞ (stereoNorthCoord (n:=n)) x := by
  apply contDiffAt_pi.2
  intro i
  change ContDiffAt ℝ ∞ (fun y : Vec (Fin (n+1))=>(1-y 0)⁻¹*y i.succ) x
  have hd : 1-x 0≠0 := sub_ne_zero.mpr hx.symm
  exact ((show ContDiffAt ℝ ∞ (fun y : Vec (Fin (n+1))=>1-y 0) x by fun_prop).inv hd).mul
    (by fun_prop)

def actualStereoX (s : ℝ) (q : Vec (Fin n)) : Vec (Fin (n+1)) :=
  s • stereoNorthInv q

def actualStereoY (s : ℝ) (x : Vec (Fin (n+1))) : Vec (Fin n) :=
  stereoNorthCoord (s • x)

def actualStereoDomain (s : ℝ) : Set (Vec (Fin (n+1))) :=
  {x | (s • x) 0≠1}

theorem actualStereoDomainOpen (s : ℝ) :
    IsOpen (actualStereoDomain (n:=n) s) := by
  change IsOpen ((fun x : Vec (Fin (n+1))=>(s • x) 0) ⁻¹' ({1}:Set ℝ)ᶜ)
  exact isOpen_compl_singleton.preimage (by fun_prop)

theorem actualStereoXUnit (s : ℝ) (hs : s*s=1) (q : Vec (Fin n)) :
    OnSphere (actualStereoX s q) := by
  unfold actualStereoX OnSphere
  rw [stereoDotScale,show dot (stereoNorthInv q) (stereoNorthInv q)=1 from stereoNorthInvUnit q]
  nlinarith

theorem actualStereoXDomain (s : ℝ) (hs : s*s=1) (q : Vec (Fin n)) :
    actualStereoX s q∈actualStereoDomain s := by
  change (s • (s • stereoNorthInv q)) 0≠1
  rw [smul_smul,hs,one_smul]
  exact stereoNorthInvNotNorth q

theorem actualStereoLeftInverse (s : ℝ) (hs : s*s=1) (q : Vec (Fin n)) :
    actualStereoY s (actualStereoX s q)=q := by
  unfold actualStereoY actualStereoX
  rw [smul_smul,hs,one_smul,stereoNorthCoordInv]

theorem actualStereoRightInverse (s : ℝ) (hs : s*s=1) (x : Vec (Fin (n+1)))
    (hx : OnSphere x) (hdom : x∈actualStereoDomain s) :
    actualStereoX s (actualStereoY s x)=x := by
  have hx' : OnSphere (s • x) := by
    unfold OnSphere
    rw [stereoDotScale,show dot x x=1 from hx]
    nlinarith
  unfold actualStereoX actualStereoY
  rw [stereoNorthInvCoord _ hx' hdom,smul_smul,hs,one_smul]

theorem actualStereoXSmooth (s : ℝ) : ContDiff ℝ ∞ (actualStereoX (n:=n) s) :=
  contDiff_const.smul actualStereoNorthInvSmooth

theorem actualStereoYSmoothAt (s : ℝ) (x : Vec (Fin (n+1)))
    (hx : x∈actualStereoDomain s) :
    ContDiffAt ℝ ∞ (actualStereoY s) x :=
  (actualStereoNorthCoordSmoothAt (s • x) hx).comp x
    (by fun_prop : ContDiffAt ℝ ∞ (fun z : Vec (Fin (n+1))=>s • z) x)

theorem actualStereoXImage (s : ℝ) (hs : s*s=1) :
    actualStereoX (n:=n) s '' (univ:Set (Vec (Fin n)))=
      actualStereoDomain s ∩ {x | OnSphere x} := by
  ext x
  constructor
  · rintro ⟨q,_,rfl⟩
    exact ⟨actualStereoXDomain s hs q,actualStereoXUnit s hs q⟩
  · intro hx
    exact ⟨actualStereoY s x,mem_univ _,actualStereoRightInverse s hs x hx.2 hx.1⟩

theorem actualStereoXTangent (s : ℝ) (hs : s*s=1) (q w : Vec (Fin n)) :
    Tangent (actualStereoX s q) (fderiv ℝ (actualStereoX s) q w) := by
  let X := actualStereoX (n:=n) s
  let c := fun t : ℝ=>X (q+t • w)
  have hd := ((actualStereoXSmooth s).differentiable (by simp) q).hasFDerivAt
  have hc : HasDerivAt c (fderiv ℝ X q w) 0 := by
    simpa [c] using (show HasFDerivAt X (fderiv ℝ X q) (q+(0:ℝ) • w) by simpa using hd).comp_hasDerivAt 0 (affineHasDerivAt q w 0)
  have hD := dotCurveDerivativeActual c c 0 _ _ hc hc
  have hEq : (fun t=>dot (c t) (c t))=fun _=>(1:ℝ) := by
    funext t
    exact actualStereoXUnit s hs (q+t • w)
  rw [hEq] at hD
  have he := hD.unique (hasDerivAt_const (0:ℝ) (1:ℝ))
  change dot (X q) (fderiv ℝ X q w)=0
  simp only [c,zero_smul,add_zero] at he
  rw [dotComm (fderiv ℝ X q w) (X q)] at he
  linarith

theorem actualStereoDifferentialLeftInverse (s : ℝ) (hs : s*s=1) (q w : Vec (Fin n)) :
    fderiv ℝ (actualStereoY s) (actualStereoX s q)
      (fderiv ℝ (actualStereoX s) q w)=w := by
  let X := actualStereoX (n:=n) s
  let Y := actualStereoY (n:=n) s
  have hX := ((actualStereoXSmooth s).differentiable (by simp) q).hasFDerivAt
  have hY := ((actualStereoYSmoothAt s (X q) (actualStereoXDomain s hs q)).differentiableAt (by simp)).hasFDerivAt
  have hd := hY.comp q hX
  have he : Y ∘ X=id := funext (actualStereoLeftInverse s hs)
  rw [he] at hd
  have hh := hd.unique (hasFDerivAt_id q)
  exact congrArg (fun M : Vec (Fin n)→L[ℝ]Vec (Fin n)=>M w) hh

theorem actualStereoDifferentialRightInverse (s : ℝ) (hs : s*s=1) (q : Vec (Fin n))
    (w : Vec (Fin (n+1))) (hw : Tangent (actualStereoX s q) w) :
    fderiv ℝ (actualStereoX s) q (fderiv ℝ (actualStereoY s) (actualStereoX s q) w)=w := by
  let X := actualStereoX (n:=n) s
  let Y := actualStereoY (n:=n) s
  let x := X q
  let c := actualNavigationTangentCurve x w
  obtain ⟨hc0,hcd,hcS⟩ := actualNavigationTangentCurveSpec x w (actualStereoXUnit s hs q) hw
  have hxD := actualStereoXDomain s hs q
  change c 0=x at hc0
  have hnear : ∀ᶠ t in nhds (0:ℝ),c t∈actualStereoDomain s :=
    hcd.continuousAt.eventually ((actualStereoDomainOpen s).mem_nhds (by change c 0 ∈ actualStereoDomain s; rw [hc0];exact hxD))
  have hY : HasFDerivAt Y (fderiv ℝ Y x) (c 0) := by
    rw [hc0]
    exact ((actualStereoYSmoothAt s x hxD).differentiableAt (by simp)).hasFDerivAt
  have hYd := hY.comp_hasDerivAt 0 hcd
  have hY0 : Y (c 0)=q := by rw [hc0];exact actualStereoLeftInverse s hs q
  have hX : HasFDerivAt X (fderiv ℝ X q) (Y (c 0)) := by
    rw [hY0]
    exact ((actualStereoXSmooth s).differentiable (by simp) q).hasFDerivAt
  have hXd := hX.comp_hasDerivAt 0 hYd
  have he : (fun t=>X (Y (c t)))=ᶠ[nhds 0]c := by
    filter_upwards [hnear] with t ht
    exact actualStereoRightInverse s hs (c t) (hcS t) ht
  exact (hXd.congr_of_eventuallyEq he.symm).unique hcd

/-- Actual north/south stereographic chart. The parameter s is a
real sign; the same formula covers both chart images. -/
def actualStereoSphereChart (n : ℕ) (s : ℝ) (hs : s*s=1) :
    SphereChart (Fin (n+1)) n where
  U := univ
  X := actualStereoX s
  Y := actualStereoY s
  openU := isOpen_univ
  sphereImage := fun q _=>actualStereoXUnit s hs q
  smoothX := (actualStereoXSmooth s).contDiffOn
  Ydomain := actualStereoDomain s
  YdomainOpen := actualStereoDomainOpen s
  imageInYdomain := by
    rintro x ⟨q,_,rfl⟩
    exact actualStereoXDomain s hs q
  smoothY := fun x hx=>(actualStereoYSmoothAt s x hx).contDiffWithinAt
  leftInverse := fun q _=>actualStereoLeftInverse s hs q
  rightInverse := by
    rintro x ⟨q,_,rfl⟩
    rw [actualStereoLeftInverse s hs]
  relativelyOpen := ⟨actualStereoDomain s,actualStereoDomainOpen s,actualStereoXImage s hs⟩
  tangentImage := fun q _ v=>actualStereoXTangent s hs q v
  tangentBijective := by
    intro q _ w hw
    refine ⟨fderiv ℝ (actualStereoY s) (actualStereoX s q) w,
      actualStereoDifferentialRightInverse s hs q w hw,?_⟩
    intro v hv
    rw [←hv,actualStereoDifferentialLeftInverse s hs]

theorem actualRoundSphereAtlas (n : ℕ) : HasAtlas (ι:=Fin (n+1)) n := by
  intro x hx
  by_cases h : x 0=1
  · let C := actualStereoSphereChart n (-1) (by norm_num)
    have hdom : x∈actualStereoDomain (-1) := by
      change (-1:ℝ)*x 0≠1
      rw [h];norm_num
    exact ⟨C,actualStereoY (-1) x,mem_univ _,
      actualStereoRightInverse (-1) (by norm_num) x hx hdom⟩
  · let C := actualStereoSphereChart n 1 (by norm_num)
    have hdom : x∈actualStereoDomain 1 := by
      change (1:ℝ)*x 0≠1
      rwa [one_mul]
    exact ⟨C,actualStereoY 1 x,mem_univ _,
      actualStereoRightInverse 1 (by norm_num) x hx hdom⟩

end
end HomogeneousRanders
