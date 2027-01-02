import HomogeneousRanders.MixedGramScalar

/-!
# Simultaneous scalar Jacobi Gram and limiting scalar correction

A fundamental pair of scalar solutions has constant nonzero
Wronskian. Each coordinate of every normal field with zero initial
value is a multiple of the same sine-type solution, even for
variable curvature. The Gram is consequently a scalar multiple of
the initial derivative Gram. This is the analytic component of the
actual normal frame argument; the actual parallel frame and initial
field normalization still must be supplied by geometry.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology

theorem scalarJacobiFundamentalExpansion
    (κ f fp s sp c cp : ℝ → ℝ)
    (hf : ∀ t, HasDerivAt f (fp t) t)
    (hfp : ∀ t, HasDerivAt fp (-κ t*f t) t)
    (hs : ∀ t, HasDerivAt s (sp t) t)
    (hsp : ∀ t, HasDerivAt sp (-κ t*s t) t)
    (hc : ∀ t, HasDerivAt c (cp t) t)
    (hcp : ∀ t, HasDerivAt cp (-κ t*c t) t)
    (hs0 : s 0=0) (hsp0 : sp 0=1) (hc0 : c 0=1) (hcp0 : cp 0=0) :
    ∀ t, f t=f 0*c t+fp 0*s t := by
  intro t
  have hsc := scalarJacobiWronskian κ s c sp cp hs hc hsp hcp t
  have hfs := scalarJacobiWronskian κ f s fp sp hf hs hfp hsp t
  have hfc := scalarJacobiWronskian κ f c fp cp hf hc hfp hcp t
  simp only [hs0,hsp0,hc0,hcp0] at hsc hfs hfc
  norm_num at hsc hfs hfc
  have he : f t*(sp t*c t-s t*cp t)=
      ((f t*sp t-fp t*s t)*c t)+((fp t*c t-f t*cp t)*s t) := by ring
  have h1 : f t*sp t-fp t*s t=f 0 := by linarith
  rw [hsc,mul_one,h1,hfc] at he
  exact he

theorem zeroInitialJacobiCoordinates {ι : Type*} [Fintype ι]
    (κ s sp c cp : ℝ → ℝ)
    (J Jd : ℝ → Vec ι)
    (hJ : ∀ i t, HasDerivAt (fun r => J r i) (Jd t i) t)
    (hJd : ∀ i t, HasDerivAt (fun r => Jd r i) (-κ t*J t i) t)
    (hs : ∀ t, HasDerivAt s (sp t) t)
    (hsp : ∀ t, HasDerivAt sp (-κ t*s t) t)
    (hc : ∀ t, HasDerivAt c (cp t) t)
    (hcp : ∀ t, HasDerivAt cp (-κ t*c t) t)
    (hs0 : s 0=0) (hsp0 : sp 0=1) (hc0 : c 0=1) (hcp0 : cp 0=0)
    (hJ0 : J 0=0) :
    ∀ t, J t=s t • Jd 0 := by
  intro t
  funext i
  have h := scalarJacobiFundamentalExpansion κ (fun r => J r i) (fun r => Jd r i) s sp c cp
    (hJ i) (hJd i) hs hsp hc hcp hs0 hsp0 hc0 hcp0 t
  rw [hJ0] at h
  simpa [Pi.smul_apply,mul_comm] using h

theorem simultaneousScalarJacobiGram {ι : Type*} [Fintype ι]
    (s : ℝ → ℝ) (J K Jd Kd : ℝ → Vec ι)
    (hJ : ∀ t, J t=s t • Jd 0) (hK : ∀ t, K t=s t • Kd 0) :
    ∀ t, dot (J t) (K t)=(s t)^2*dot (Jd 0) (Kd 0) := by
  intro t
  rw [hJ,hK,dotSmulLeft,dotSmulRight]
  ring

def ScalarMatrixSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {A | ∃ d : ℝ, A=d • (1 : Matrix (Fin n) (Fin n) ℝ)}

/-- Scalar matrices constitute a closed set in the actual finite
coordinate matrix topology. Use a fixed diagonal entry to remove
the existential scalar and prove closedness pointwise. -/
theorem scalarMatrixSetClosed {n : ℕ} (hn : 0<n) :
    IsClosed (ScalarMatrixSet n) := by
  let i : Fin n := ⟨0,hn⟩
  let f : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun A => A i i • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hf : Continuous f := by unfold f; fun_prop
  have he : ScalarMatrixSet n={A | A=f A} := by
    ext A
    constructor
    · rintro ⟨d,hd⟩
      change A=f A
      unfold f
      rw [hd]
      simp [Matrix.smul_apply]
    · intro h
      exact ⟨A i i,h⟩
  rw [he]
  exact isClosed_eq continuous_id hf

/-- Taking the actual matrix limit of scalar D values retains
scalarity. This is the endpoint t↓0 step once the true geodesic
continuity and small-time nonzero field are established. -/
theorem scalarMatrixLimit {n : ℕ} (hn : 0<n)
    {α : Type*} {l : Filter α} [NeBot l]
    (D : α → Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hD : Tendsto D l (nhds A))
    (hscalar : ∀ᶠ t in l, ∃ d : ℝ, D t=d • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    ∃ d : ℝ, A=d • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  exact (scalarMatrixSetClosed hn).mem_of_tendsto hD hscalar

end
end HomogeneousRanders
