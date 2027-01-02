import HomogeneousRanders.SphereCoveringNoReturn
import HomogeneousRanders.ActualGlobalUnitGeodesicProof

/-! The actual compact collapsed radial domain, represented by
the original coordinate round sphere. Its interior polar
coordinates are explicit, the two poles identify the two
collapsed radial endpoints, and no abstract quotient
regularity is assumed. The exponential local-inverse and
joint geodesic-flow regularity are separate later obligations. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped BigOperators

theorem actualCoordinateSphereClosed (n : ℕ) :
    IsClosed {x : Vec (Fin (n+1)) | OnSphere x} := by
  change IsClosed {x : Vec (Fin (n+1)) | dot x x=1}
  exact isClosed_eq selfDotContinuous continuous_const

theorem actualCoordinateSphereCompact (n : ℕ) :
    IsCompact {x : Vec (Fin (n+1)) | OnSphere x} := by
  have hbox : IsCompact (Set.pi Set.univ (fun _ : Fin (n+1) => Icc (-1:ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  apply hbox.of_isClosed_subset (actualCoordinateSphereClosed n)
  intro x hx i hi
  have hsum : dot x x=1 := hx
  have hcoord : x i*x i≤dot x x := by
    unfold dot
    exact Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  rw [hsum] at hcoord
  exact ⟨by nlinarith,by nlinarith⟩

theorem actualCoordinateSphereCompactSpace (n : ℕ) :
    CompactSpace (RoundSphereType n) := isCompact_iff_compactSpace.mp (actualCoordinateSphereCompact n)

def collapsedPolarPoint {n : ℕ} (θ : ℝ) (u : Vec (Fin n)) : Vec (Fin (n+1)) :=
  Fin.cons (Real.cos θ) (Real.sin θ • u)

theorem collapsedPolarPointUnit {n : ℕ} (θ : ℝ) (u : Vec (Fin n))
    (hu : dot u u=1) : OnSphere (collapsedPolarPoint θ u) := by
  change dot (collapsedPolarPoint θ u) (collapsedPolarPoint θ u)=1
  rw [stereoSplit]
  have ht : stereoTail (collapsedPolarPoint θ u)=Real.sin θ • u := by
    funext i
    simp [stereoTail,collapsedPolarPoint]
  rw [ht,stereoDotScale,hu,mul_one]
  simp [collapsedPolarPoint]
  nlinarith [Real.sin_sq_add_cos_sq θ]

def collapsedNorthPole (n : ℕ) : RoundSphereType n :=
  ⟨Fin.cons 1 (0:Vec (Fin n)),by
    change dot (Fin.cons 1 (0:Vec (Fin n))) (Fin.cons 1 (0:Vec (Fin n)))=1
    rw [stereoSplit]
    simp [stereoTail,dot]⟩

def collapsedSouthPole (n : ℕ) : RoundSphereType n :=
  ⟨Fin.cons (-1) (0:Vec (Fin n)),by
    change dot (Fin.cons (-1) (0:Vec (Fin n))) (Fin.cons (-1) (0:Vec (Fin n)))=1
    rw [stereoSplit]
    simp [stereoTail,dot]⟩

theorem collapsedPolesDistinct (n : ℕ) : collapsedNorthPole n≠collapsedSouthPole n := by
  intro h
  have hh := congrArg (fun z : RoundSphereType n => z.val 0) h
  norm_num [collapsedNorthPole,collapsedSouthPole] at hh

theorem collapsedPolarEndpoints {n : ℕ} (u : Vec (Fin n)) (hu : dot u u=1) :
    (⟨collapsedPolarPoint 0 u,collapsedPolarPointUnit 0 u hu⟩:RoundSphereType n)=collapsedNorthPole n ∧
    (⟨collapsedPolarPoint Real.pi u,collapsedPolarPointUnit Real.pi u hu⟩:RoundSphereType n)=collapsedSouthPole n := by
  constructor <;> apply Subtype.ext <;> simp [collapsedPolarPoint,collapsedNorthPole,collapsedSouthPole]

theorem collapsedInteriorPolarDistinct {n : ℕ} (θ : ℝ) (u : Vec (Fin n)) (hu : dot u u=1)
    (hθ : 0<θ) (hθ' : θ<Real.pi) :
    (⟨collapsedPolarPoint θ u,collapsedPolarPointUnit θ u hu⟩:RoundSphereType n)≠collapsedNorthPole n ∧
    (⟨collapsedPolarPoint θ u,collapsedPolarPointUnit θ u hu⟩:RoundSphereType n)≠collapsedSouthPole n := by
  have hc1 := Real.cos_lt_cos_of_nonneg_of_le_pi (show 0≤(0:ℝ) by norm_num) hθ'.le hθ
  have hc2 := Real.cos_lt_cos_of_nonneg_of_le_pi hθ.le (le_refl Real.pi) hθ'
  rw [Real.cos_zero] at hc1
  rw [Real.cos_pi] at hc2
  constructor <;> intro h
  · have he := congrArg (fun z : RoundSphereType n => z.val 0) h
    simp [collapsedPolarPoint,collapsedNorthPole] at he
    linarith
  · have he := congrArg (fun z : RoundSphereType n => z.val 0) h
    simp [collapsedPolarPoint,collapsedSouthPole] at he
    linarith

theorem actualCollapsedMapNoReturnFromLocalCharts {n : ℕ} (hn : 2≤n)
    (f : RoundSphereType n → RoundSphereType n) (hf : IsLocalHomeomorph f)
    (u : Vec (Fin n)) (hu : dot u u=1) (θ : ℝ) (hθ : 0<θ) (hθ' : θ<Real.pi) :
    f (collapsedSouthPole n)≠f (collapsedNorthPole n) ∧
      f ⟨collapsedPolarPoint θ u,collapsedPolarPointUnit θ u hu⟩≠f (collapsedNorthPole n) := by
  letI : CompactSpace (RoundSphereType n) := actualCoordinateSphereCompactSpace n
  letI : SimplyConnectedSpace (RoundSphereType n) := sphereCoordinateSimplyConnected n hn
  have hinj := sphereCompactLocalHomeomorphNoReturn hn f hf
  exact ⟨fun h => collapsedPolesDistinct n (hinj h).symm,
    fun h => (collapsedInteriorPolarDistinct θ u hu hθ hθ').1 (hinj h)⟩

end
end HomogeneousRanders
