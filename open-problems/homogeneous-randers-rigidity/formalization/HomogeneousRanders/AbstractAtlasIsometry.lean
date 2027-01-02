import HomogeneousRanders.AbstractNormalJacobiFirstPi

/-! Genuine smooth isometries of the general atlas, with their
local coordinate derivatives preserving the Finsler norm.
The induced tangent transformations are constructed on the
actual quotient, rather than being declared geodesic symmetries. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)

def abstractIsometryCoordinateMap (D : M≃ₜ M) (i j : I) : Vec (Fin n)→Vec (Fin n) :=
  A.chart j ∘ D ∘ (A.chart i).symm

def AbstractAtlasSmoothMap (D : M≃ₜ M) : Prop :=
  ∀ i j q,q∈(A.chart i).target→D ((A.chart i).symm q)∈(A.chart j).source→
    ContDiffAt ℝ ∞ (abstractIsometryCoordinateMap A D i j) q

structure AbstractAtlasIsometry where
  base : M≃ₜ M
  smoothF : AbstractAtlasSmoothMap A base
  smoothInv : AbstractAtlasSmoothMap A base.symm
  normPreserving : ∀ i j q w,q∈(A.chart i).target→base ((A.chart i).symm q)∈(A.chart j).source→
    A.norm j (abstractIsometryCoordinateMap A base i j q)
      (fderiv ℝ (abstractIsometryCoordinateMap A base i j) q w)=A.norm i q w

theorem abstractIsometryCoordinateNear (D : M≃ₜ M) (i j : I) (q : Vec (Fin n))
    (hq : q∈(A.chart i).target) (hj : D ((A.chart i).symm q)∈(A.chart j).source) :
    ∀ᶠ w in nhds q,w∈(A.chart i).target ∧ D ((A.chart i).symm w)∈(A.chart j).source := by
  have _baseHausdorff : T2Space M := inferInstance
  have hs := ((A.chart i).continuousOn_invFun q hq).continuousAt
    ((A.chart i).open_target.mem_nhds hq)
  filter_upwards [(A.chart i).open_target.mem_nhds hq,
    (D.continuous.continuousAt.comp hs).eventually ((A.chart j).open_source.mem_nhds hj)] with r hr h
  exact ⟨hr,h⟩

theorem abstractIsometryCoordinateInverseDerivative
    (D : AbstractAtlasIsometry A) (i j : I) (q : Vec (Fin n))
    (hq : q∈(A.chart i).target) (hj : D.base ((A.chart i).symm q)∈(A.chart j).source)
    (w : Vec (Fin n)) :
    fderiv ℝ (abstractIsometryCoordinateMap A D.base.symm j i)
      (abstractIsometryCoordinateMap A D.base i j q)
      (fderiv ℝ (abstractIsometryCoordinateMap A D.base i j) q w)=w := by
  let a := abstractIsometryCoordinateMap A D.base i j
  let b := abstractIsometryCoordinateMap A D.base.symm j i
  have hqj : a q∈(A.chart j).target := (A.chart j).map_source hj
  have hi : D.base.symm ((A.chart j).symm (a q))∈(A.chart i).source := by
    change D.base.symm ((A.chart j).symm (A.chart j (D.base ((A.chart i).symm q))))∈_
    rw [(A.chart j).left_inv hj,D.base.symm_apply_apply]
    exact (A.chart i).map_target hq
  have he : (b∘a)=ᶠ[nhds q] id := by
    filter_upwards [abstractIsometryCoordinateNear A D.base i j q hq hj] with x hx
    change A.chart i (D.base.symm ((A.chart j).symm (A.chart j (D.base ((A.chart i).symm x)))))=x
    rw [(A.chart j).left_inv hx.2,D.base.symm_apply_apply,(A.chart i).right_inv hx.1]
  have ha := D.smoothF i j q hq hj
  have hb := D.smoothInv j i (a q) hqj hi
  have hd := ((hb.differentiableAt (by simp)).hasFDerivAt.comp q
    (ha.differentiableAt (by simp)).hasFDerivAt).fderiv
  change fderiv ℝ b (a q) (fderiv ℝ a q w)=w
  change fderiv ℝ (b∘a) q=_ at hd
  rw [he.fderiv_eq,fderiv_id] at hd
  exact (congrArg (fun P : Vec (Fin n)→L[ℝ]Vec (Fin n)=>P w) hd).symm

theorem abstractIsometryCoordinateDerivativeInjective
    (D : AbstractAtlasIsometry A) (i j : I) (q : Vec (Fin n))
    (hq : q∈(A.chart i).target) (hj : D.base ((A.chart i).symm q)∈(A.chart j).source) :
    Injective (fderiv ℝ (abstractIsometryCoordinateMap A D.base i j) q) := by
  intro a b he
  rw [←abstractIsometryCoordinateInverseDerivative A D i j q hq hj a,
    ←abstractIsometryCoordinateInverseDerivative A D i j q hq hj b,he]

theorem abstractIsometryCoordinateSourceComp
    (D : AbstractAtlasIsometry A) (i j k : I) (q : Vec (Fin n))
    (hq : q∈(A.chart i).target) (hj : (A.chart i).symm q∈(A.chart j).source)
    (hk : D.base ((A.chart i).symm q)∈(A.chart k).source) (w : Vec (Fin n)) :
    fderiv ℝ (abstractIsometryCoordinateMap A D.base j k) (abstractChartTransition A i j q)
      (fderiv ℝ (abstractChartTransition A i j) q w)=
      fderiv ℝ (abstractIsometryCoordinateMap A D.base i k) q w := by
  have _baseHausdorff : T2Space M := inferInstance
  let f := abstractChartTransition A i j
  let g := abstractIsometryCoordinateMap A D.base j k
  let l := abstractIsometryCoordinateMap A D.base i k
  have he : (g∘f)=ᶠ[nhds q] l := by
    filter_upwards [abstractChartTransitionNear A i j q hq hj] with x hx
    change A.chart k (D.base ((A.chart j).symm (A.chart j ((A.chart i).symm x))))=
      A.chart k (D.base ((A.chart i).symm x))
    rw [(A.chart j).left_inv hx.2]
  have hf := A.transitionSmooth i j q hq hj
  have hg := D.smoothF j k (f q) (abstractChartTransitionTarget A i j q hj)
    (by rw [abstractChartTransitionBase A i j q hj];exact hk)
  have hd := ((hg.differentiableAt (by simp)).hasFDerivAt.comp q
    (hf.differentiableAt (by simp)).hasFDerivAt).fderiv
  change fderiv ℝ g (f q) (fderiv ℝ f q w)=fderiv ℝ l q w
  rw [←he.fderiv_eq,hd]
  rfl

theorem abstractIsometryCoordinateTargetComp
    (D : AbstractAtlasIsometry A) (i j k : I) (q : Vec (Fin n))
    (hq : q∈(A.chart i).target)
    (hj : D.base ((A.chart i).symm q)∈(A.chart j).source)
    (hk : D.base ((A.chart i).symm q)∈(A.chart k).source) (w : Vec (Fin n)) :
    fderiv ℝ (abstractChartTransition A j k) (abstractIsometryCoordinateMap A D.base i j q)
      (fderiv ℝ (abstractIsometryCoordinateMap A D.base i j) q w)=
      fderiv ℝ (abstractIsometryCoordinateMap A D.base i k) q w := by
  let f := abstractIsometryCoordinateMap A D.base i j
  let g := abstractChartTransition A j k
  let l := abstractIsometryCoordinateMap A D.base i k
  have he : (g∘f)=ᶠ[nhds q] l := by
    filter_upwards [abstractIsometryCoordinateNear A D.base i j q hq hj] with x hx
    change A.chart k ((A.chart j).symm (A.chart j (D.base ((A.chart i).symm x))))=
      A.chart k (D.base ((A.chart i).symm x))
    rw [(A.chart j).left_inv hx.2]
  have hf := D.smoothF i j q hq hj
  have hg := A.transitionSmooth j k (f q) ((A.chart j).map_source hj)
    (by change (A.chart j).symm (A.chart j (D.base ((A.chart i).symm q)))∈_;
        rw [(A.chart j).left_inv hj];exact hk)
  have hd := ((hg.differentiableAt (by simp)).hasFDerivAt.comp q
    (hf.differentiableAt (by simp)).hasFDerivAt).fderiv
  change fderiv ℝ g (f q) (fderiv ℝ f q w)=fderiv ℝ l q w
  rw [←he.fderiv_eq];exact congrArg (fun L : Vec (Fin n) →L[ℝ] Vec (Fin n) => L w) hd.symm

end
end HomogeneousRanders
