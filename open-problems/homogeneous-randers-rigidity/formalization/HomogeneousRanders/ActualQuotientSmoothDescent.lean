import HomogeneousRanders.ActualQuotientDeckMatrices
import HomogeneousRanders.ActualSphereDiffeomorphicCW

/-! Descended centralizing sphere isometries are actual local
Finsler isometries of the quotient charts. The target chart branch
differs from the lifted sphere isometry by a fixed deck transformation
near the reference point, which proves the local smoothness and the
tangent metric identity, including the inverse. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
variable {n : ℕ}

def actualSphereDiffeomorphismHomeomorph (D : SphereDiffeomorphism (Fin (n+1))) :
    RoundSphereType n ≃ₜ RoundSphereType n where
  toFun x := ⟨D.f x.val,D.intoSphere x.val x.property⟩
  invFun x := ⟨D.inv x.val,D.invIntoSphere x.val x.property⟩
  left_inv x := Subtype.ext (D.leftInverse x.val x.property)
  right_inv x := Subtype.ext (D.rightInverse x.val x.property)
  continuous_toFun := (D.smoothF.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (D.smoothInv.continuous.comp continuous_subtype_val).subtype_mk _

theorem actualSphereDiffeomorphismHomeomorphVal (D : SphereDiffeomorphism (Fin (n+1)))
    (x : RoundSphereType n) :
    (actualSphereDiffeomorphismHomeomorph D x).val=D.f x.val := rfl

theorem actualQuotientLocalIsometryDescended
    (Γ Λ : ActualHomeomorphGroup (RoundSphereType n))
    (hfin : Λ.carrier.Finite)
    (hfree : ∀ g∈Λ.carrier,g≠Homeomorph.refl (RoundSphereType n) → ∀ x,g x≠x)
    (F G : SphereMetric (Fin (n+1))) (hsmooth : ActualSmoothSphereAction G Λ)
    (D : SphereDiffeomorphism (Fin (n+1))) (hD : ActualMetricIsometryBetween F G D)
    (V : ActualSphereQuotient Γ→ActualSphereQuotient Λ)
    (hV : ∀ x : RoundSphereType n,
      actualOrbitProjection Λ (actualSphereDiffeomorphismHomeomorph D x)=V (actualOrbitProjection Γ x)) :
    ActualOrbitLocalIsometry Γ Λ F G V := by
  intro S T q hq
  let U := actualSphereDiffeomorphismHomeomorph D
  let x := S.sectionMap q
  let y := T.sectionMap ⟨V q.val,hq⟩
  have hxy : actualOrbitProjection Λ (U x)=actualOrbitProjection Λ y := by
    rw [hV,S.over,T.over]
  obtain ⟨g,hg,hgxy⟩ := (actualOrbitProjectionFiber Λ (U x) y).mp hxy
  obtain ⟨E,hE,hErep⟩ := hsmooth g hg
  let A := E.f ∘ D.f
  have hA : ContDiff ℝ ∞ A := E.smoothF.comp D.smoothF
  let W := (g ∘ U) ⁻¹' range T.sectionMap
  have hWo : IsOpen W :=
    (actualOrbitSheetOpenEmbedding Λ hfin hfree T).isOpen_range.preimage
      (g.continuous.comp U.continuous)
  have hxW : x∈W := by exact ⟨⟨V q.val,hq⟩,hgxy.symm⟩
  obtain ⟨O,hOo,hOE⟩ := isOpen_induced_iff.mp hWo
  have hxO : x.val∈O := by
    change x∈Subtype.val ⁻¹' O
    rwa [hOE]
  refine ⟨A,hA.contDiffAt,?_,?_⟩
  · filter_upwards [hOo.mem_nhds hxO] with z hzO
    intro hz hS hT
    let w : RoundSphereType n := ⟨z,hz⟩
    have hwW : w∈W := by rw [←hOE];exact hzO
    obtain ⟨r,hr⟩ := hwW
    have hProj : actualOrbitProjection Λ (g (U w))=V (actualOrbitProjection Γ w) :=
      ((actualOrbitProjectionFiber Λ (U w) (g (U w))).mpr ⟨g,hg,rfl⟩).symm.trans (hV w)
    have hR : r.val=V (actualOrbitProjection Γ w) := by
      calc
        r.val = actualOrbitProjection Λ (T.sectionMap r) := (T.over r).symm
        _ = actualOrbitProjection Λ (g (U w)) := congrArg (actualOrbitProjection Λ) hr
        _ = V (actualOrbitProjection Γ w) := hProj
    have he : (⟨V (actualOrbitProjection Γ w),hT⟩ : T.W)=r := Subtype.ext hR.symm
    rw [he,hr]
    change E.f (D.f z)=(g (U w)).val
    exact (hErep (U w)).symm
  · intro v hv
    have hUx : OnSphere (D.f x.val) := D.intoSphere x.val x.property
    have hUv : Tangent (D.f x.val) (fderiv ℝ D.f x.val v) :=
      actualSphereDiffeomorphismDerivativeTangent D x.val v x.property hv
    have hder : fderiv ℝ A x.val v=
        fderiv ℝ E.f (D.f x.val) (fderiv ℝ D.f x.val v) := by
      unfold A
      have he := ((E.smoothF.differentiable (by simp) (D.f x.val)).hasFDerivAt.comp x.val
        (D.smoothF.differentiable (by simp) x.val).hasFDerivAt).fderiv
      rw [he]
      rfl
    have hbase : y.val=E.f (D.f x.val) := by
      rw [←hgxy,hErep];rfl
    change G.F y.val (fderiv ℝ A x.val v)=F.F x.val v
    rw [hbase,hder,hE _ _ hUx hUv,hD _ _ x.property hv]

theorem actualNormalizedQuotientCentralizerSmoothHomogeneous
    (hn : 2≤n) (Γ : ActualHomeomorphGroup (RoundSphereType n))
    (hfin : Γ.carrier.Finite)
    (hfree : ∀ g∈Γ.carrier,g≠Homeomorph.refl (RoundSphereType n) → ∀ x,g x≠x)
    (F : SphereMetric (Fin (n+1))) (hsmooth : ActualSmoothSphereAction F Γ)
    (A : CWMatrix n) (b : ℝ) (hA : Skew A) (hb : ConstantLength A b)
    (hb0 : 0≤b) (hb1 : b<1) (hNav : NavigationSupport F.F A)
    (hC : CentralizerTransitive F (actualDeckMatrixSet Γ)) :
    ActualOrbitSmoothHomogeneous Γ F := by
  letI := sphereCoordinateSimplyConnected n hn
  letI := actualCoordinateSphereCompactSpace n
  intro q r
  obtain ⟨x,rfl⟩ := actualOrbitProjectionSurjective Γ q
  obtain ⟨y,rfl⟩ := actualOrbitProjectionSurjective Γ r
  obtain ⟨R,hRO,hComm,hxy,hRiso⟩ := hC x.val y.val x.property y.property
  let D := actualMatrixSphereDiffeomorphism R hRO
  have hD : MetricIsometry F D := actualMatrixSphereDiffeomorphismIsometry F R hRO hRiso
  let U := actualSphereDiffeomorphismHomeomorph D
  have hUy : U x=y := Subtype.ext hxy
  have hC' : ∀ g∈Γ.carrier,∀ z,U (g z)=g (U z) := by
    intro g hg z
    obtain ⟨M,hM,_,hrep⟩ := actualNormalizedDeckEveryMatrix hn Γ F hsmooth A b hA hb hb0 hb1 hNav g hg
    apply Subtype.ext
    change ambientAct R (g z).val=(g (U z)).val
    rw [hrep,hrep]
    change matrixAct R (matrixAct M z.val)=matrixAct M (matrixAct R z.val)
    rw [←matrixActMulActual,←matrixActMulActual,hComm M hM]
  let V := actualOrbitCentralizerDescends Γ hfin hfree (actualSphereLocalPathBasis n) x U hC'
  have hV : ∀ z, V (actualOrbitProjection Γ z)=actualOrbitProjection Γ (U z) :=
    actualOrbitCentralizerDescendsOver Γ hfin hfree (actualSphereLocalPathBasis n) x U hC'
  let I := actualSphereDiffeomorphismInverse D
  have hI := actualMetricBetweenInverse F F D hD
  have hUi : actualSphereDiffeomorphismHomeomorph I=U.symm := by ext z; rfl
  have hVi : ∀ z,actualOrbitProjection Γ (actualSphereDiffeomorphismHomeomorph I z)=
      V.symm (actualOrbitProjection Γ z) := by
    intro z
    rw [hUi]
    have h := hV (U.symm z)
    rw [U.apply_symm_apply] at h
    calc
      actualOrbitProjection Γ (U.symm z) =
        V.symm (V (actualOrbitProjection Γ (U.symm z))) := (V.symm_apply_apply _).symm
      _ = V.symm (actualOrbitProjection Γ z) := congrArg V.symm h
  refine ⟨V,by rw [hV,hUy],
    actualQuotientLocalIsometryDescended Γ Γ hfin hfree F F hsmooth D hD V (fun z=>(hV z).symm),
    actualQuotientLocalIsometryDescended Γ Γ hfin hfree F F hsmooth I hI V.symm hVi⟩

theorem actualNormalizedQuotientSmoothHomogeneousIffCW
    (hn : 2≤n) (Γ : ActualHomeomorphGroup (RoundSphereType n))
    (hfin : Γ.carrier.Finite)
    (hfree : ∀ g∈Γ.carrier,g≠Homeomorph.refl (RoundSphereType n) → ∀ x,g x≠x)
    (F : SphereMetric (Fin (n+1))) (hsmooth : ActualSmoothSphereAction F Γ)
    (A : CWMatrix n) (b : ℝ) (hA : Skew A) (hb : ConstantLength A b)
    (hb0 : 0≤b) (hb1 : b<1) (hNav : NavigationSupport F.F A) :
    ActualOrbitSmoothHomogeneous Γ F ↔ ∀ U∈actualDeckMatrixSet Γ,MatrixCW F U := by
  constructor
  · exact actualHomogeneousNormalizedQuotientMatrixCW hn Γ hfin hfree F A b hA hb hb0 hb1 hNav
  · intro hCW
    have hC := (actualNormalizedNavigationCWCentralizer n (by omega) F A b hA hb hb0 hb1 hNav
      (actualDeckMatrixSet Γ) (actualDeckMatrixSetSubgroup Γ)
      (actualDeckMatrixSetIsometric Γ F hsmooth)).mp hCW
    exact actualNormalizedQuotientCentralizerSmoothHomogeneous hn Γ hfin hfree F hsmooth A b hA hb hb0 hb1 hNav hC

end
end HomogeneousRanders
