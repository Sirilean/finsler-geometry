import HomogeneousRanders.ActualRoundMetric
import HomogeneousRanders.ActualCollapsedBoundaryLocalHomeomorph

/-! A genuine round tangent isometry maps true round great
circles to true round great circles. The cosine parameter recovers
the ambient pairing between all sphere points, and an orthogonal
matrix is then reconstructed from the images of the coordinate
basis. No global Euclidean isometry is assumed for the original
smooth sphere diffeomorphism. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff BigOperators
open Filter Topology Set
variable {n : ℕ}

theorem actualRoundUnitPairPolar (hn : 1≤n) (x z : Vec (Fin (n+1)))
    (hx : OnSphere x) (hz : OnSphere z) :
    ∃ (t : ℝ) (u : Vec (Fin (n+1))), Tangent x u ∧ dot u u=1 ∧
      z=Real.cos t • x+Real.sin t • u ∧ Real.cos t=dot x z := by
  let a := dot x z
  let v := z-a • x
  have hx1 : dot x x=1 := hx
  have hz1 : dot z z=1 := hz
  have hv : Tangent x v := by
    change dot x (z-a • x)=0
    rw [dotSubRight,dotSmulRight,hx1,mul_one]
    exact sub_self a
  have hxx : dot v v=1-a^2 := by
    unfold v
    rw [dotSubLeft,dotSubRight,dotSubRight,dotSmulRight,dotSmulLeft,
      dotSmulLeft,dotSmulRight,hz1,hx1,dotComm z x]
    dsimp [a]
    ring
  have ha : -1≤a ∧ a≤1 := by
    have h := actualRoundCauchyAbs x z
    change |a|≤roundLength x*roundLength z at h
    rw [show roundLength x=1 by simp [roundLength,hx1],
      show roundLength z=1 by simp [roundLength,hz1],mul_one] at h
    exact abs_le.mp h
  let t := Real.arccos a
  have hc : Real.cos t=a := Real.cos_arccos ha.1 ha.2
  have hs : Real.sin t=roundLength v := by
    rw [Real.sin_arccos]
    unfold roundLength
    rw [hxx]
  by_cases hv0 : v=0
  · obtain ⟨u⟩ := boundaryIndicatrixNonempty hn (actualRoundSphereMetric (n+1))
      (actualRoundSphereAtlas n) x hx
    have hu : dot u.val u.val=1 := by
      have h : roundLength u.val=1 := u.property.2
      have hq := actualRoundLengthSquare u.val
      rw [h] at hq
      linarith
    have hvs : Real.sin t=0 := by rw [hs,hv0];simp [roundLength,dot]
    refine ⟨t,u.val,u.property.1,hu,?_,hc⟩
    rw [hc,hvs,zero_smul,add_zero]
    exact sub_eq_zero.mp hv0
  · let r := roundLength v
    let u := r⁻¹ • v
    have hr : 0<r := roundLengthPositive v hv0
    refine ⟨t,u,tangentScaled x v _ hv,normalizedRoundDirection v hv0,?_,hc⟩
    rw [hc,hs]
    change z=a • x+r • (r⁻¹ • v)
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
    dsimp [v]
    abel

theorem actualRoundIsometryPreservesSpherePairing (hn : 1≤n)
    (D : SphereDiffeomorphism (Fin (n+1)))
    (hD : MetricIsometry (actualRoundSphereMetric (n+1)) D)
    (x z : Vec (Fin (n+1))) (hx : OnSphere x) (hz : OnSphere z) :
    dot (D.f x) (D.f z)=dot x z := by
  let F := actualRoundSphereMetric (n+1)
  let hA := actualRoundSphereAtlas n
  let P := actualUnitFlowFamily F hA
  obtain ⟨t,u,hut,hu,hzu,hcos⟩ := actualRoundUnitPairPolar hn x z hx hz
  have hu1 : F.F x u=1 := by change roundLength u=1;simp [roundLength,hu]
  have hstate : (x,u)∈finslerUnitTangentLocus F := ⟨hx,hut,hu1⟩
  let γ := fun s=>(P.flow (x,u) s).1
  have hγ := (P.geodesic (x,u) hstate).1
  have h0 : γ 0=x := congrArg Prod.fst (P.initial (x,u))
  have hdu : deriv γ 0=u := by rw [(P.geodesic (x,u) hstate).2 0,P.initial]
  have hγeq := actualRoundGeodesicFormula hA γ hγ t
  rw [h0,hdu,←hzu] at hγeq
  let δ := fun s=>D.f (γ s)
  have hδ := actualArbitraryIsometryUnitGeodesic F D hD γ hγ
  have hδeq := actualRoundGeodesicFormula hA δ hδ t
  have hdδ : δ 0=D.f x := by dsimp [δ];rw [h0]
  have hvδ : Tangent (D.f x) (deriv δ 0) := by
    rw [←hdδ]
    exact (hδ.2.1 0).2.1
  have hdt : δ t=D.f z := by dsimp [δ];rw [hγeq]
  rw [hdδ,hdt] at hδeq
  rw [hδeq,dotAddRight,dotSmulRight,dotSmulRight,
    show dot (D.f x) (D.f x)=1 from D.intoSphere x hx,
    show dot (D.f x) (deriv δ 0)=0 from hvδ]
  simpa using hcos

theorem actualCoordinateBasisPair {m : ℕ} (i j : Fin m) :
    dot (localBasis i) (localBasis j)=(if i=j then 1 else 0) := by
  classical
  by_cases h : i=j
  · subst j
    simp [dot,localBasis,mul_ite]
  · simp [dot,localBasis,mul_ite,h,Ne.symm h]

theorem actualCoordinateBasisSphere {m : ℕ} (i : Fin m) : OnSphere (localBasis i) := by
  change dot (localBasis i) (localBasis i)=1
  simp [actualCoordinateBasisPair]

theorem actualCoordinateBasisPairing {m : ℕ} (v : Vec (Fin m)) (i : Fin m) :
    dot (localBasis i) v=v i := by
  simp [dot,localBasis,ite_mul]

def actualSphereImageMatrix {m : ℕ} (D : SphereDiffeomorphism (Fin m)) :
    Matrix (Fin m) (Fin m) ℝ := fun i j=>D.f (localBasis j) i

theorem actualSphereImageMatrixOrthogonal (hn : 1≤n) (D : SphereDiffeomorphism (Fin (n+1)))
    (hD : MetricIsometry (actualRoundSphereMetric (n+1)) D) :
    Orthogonal (actualSphereImageMatrix D) := by
  let U := actualSphereImageMatrix D
  have hleft : U.transpose*U=1 := by
    ext i j
    change dot (D.f (localBasis i)) (D.f (localBasis j))=(1:Matrix (Fin (n+1)) (Fin (n+1)) ℝ) i j
    rw [actualRoundIsometryPreservesSpherePairing hn D hD _ _
      (actualCoordinateBasisSphere i) (actualCoordinateBasisSphere j),actualCoordinateBasisPair]
    simp [Matrix.one_apply]
  have hright : U*U.transpose=1 := by
    have hdet := congrArg Matrix.det hleft
    rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at hdet
    have hne : U.det≠0 := by intro h;rw [h,mul_zero] at hdet;norm_num at hdet
    have hinv := Matrix.nonsing_inv_mul U (isUnit_iff_ne_zero.mpr hne)
    have hinv' := Matrix.mul_nonsing_inv U (isUnit_iff_ne_zero.mpr hne)
    have htrans : U.transpose=U⁻¹ := by
      calc
        U.transpose=U.transpose*(U*U⁻¹) := by rw [hinv',mul_one]
        _=(U.transpose*U)*U⁻¹ := by rw [mul_assoc]
        _=U⁻¹ := by rw [hleft,one_mul]
    rw [htrans,hinv']
  exact ⟨hleft,hright⟩

theorem actualSphereImageMatrixActsOnBasis {m : ℕ} (D : SphereDiffeomorphism (Fin m)) (j : Fin m) :
    ambientAct (actualSphereImageMatrix D) (localBasis j)=D.f (localBasis j) := by
  funext i
  simp [ambientAct,actualSphereImageMatrix,localBasis,mul_ite]

theorem actualOrthogonalMatrixDot {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (hU : Orthogonal U)
    (u v : Vec (Fin m)) : dot (ambientAct U u) (ambientAct U v)=dot u v := by
  rw [navigationWindDotTranspose]
  change dot u (matrixAct U.transpose (matrixAct U v))=_
  rw [←matrixActMulActual,hU.1,matrixActOne]

theorem actualSphereImageMatrixRepresents (hn : 1≤n) (D : SphereDiffeomorphism (Fin (n+1)))
    (hD : MetricIsometry (actualRoundSphereMetric (n+1)) D)
    (x : Vec (Fin (n+1))) (hx : OnSphere x) :
    D.f x=ambientAct (actualSphereImageMatrix D) x := by
  let U := actualSphereImageMatrix D
  have hU := actualSphereImageMatrixOrthogonal hn D hD
  have hpair (j : Fin (n+1)) : dot (ambientAct U (localBasis j)) (D.f x)=
      dot (ambientAct U (localBasis j)) (ambientAct U x) := by
    rw [actualOrthogonalMatrixDot U hU]
    rw [actualSphereImageMatrixActsOnBasis]
    exact actualRoundIsometryPreservesSpherePairing hn D hD _ _ (actualCoordinateBasisSphere j) hx
  let a := ambientAct U.transpose (D.f x)
  -- Pair the inverse-transformed image with each coordinate vector.
  have ha : a=x := by
    funext j
    have h := hpair j
    rw [actualOrthogonalMatrixDot U hU,navigationWindDotTranspose] at h
    simpa [a,actualCoordinateBasisPairing] using h
  have he : ambientAct U a=D.f x := by
    dsimp [a]
    change matrixAct U (matrixAct U.transpose (D.f x))=_
    rw [←matrixActMulActual,hU.2,matrixActOne]
  rw [ha] at he
  exact he.symm

end
end HomogeneousRanders
