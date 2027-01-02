import HomogeneousRanders.AbstractScalarCrossChartConnection
import HomogeneousRanders.AbstractAtlasIsometrySpray

/-! Genuine isometry transport of the canonical connection, derived
from the true isometric spray equality and its vertical derivative. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)

theorem abstractAtlasIsometrySprayPointwise (ψ : AbstractAtlasIsometry A) (i j : I) (q v : Vec (Fin n))
    (hq : q∈(A.chart i).target) (hv : v≠0)
    (ht : ψ.base ((A.chart i).symm q)∈(A.chart j).source) :
    let a := abstractIsometryCoordinateMap A ψ.base i j
    (-2:ℝ) • spray (abstractAtlasEnergy A j) (a q) (fderiv ℝ a q v)=
      ((fderiv ℝ (fderiv ℝ a) q) v) v+
        fderiv ℝ a q ((-2:ℝ) • spray (abstractAtlasEnergy A i) q v) := by
  let a := abstractIsometryCoordinateMap A ψ.base i j
  let z : AbstractChartPhase n := (q,v)
  obtain ⟨r,hr,ε,hε,flow,h0,hD,hStay⟩ := abstractChartLocalPicard A i z ⟨hq,hv⟩
  let Q := fun t=>(flow z t).1
  let V := fun t=>(flow z t).2
  have hmem : z∈Metric.ball z r := Metric.mem_ball_self hr
  have hQQ : Q 0=q := congrArg Prod.fst (h0 z hmem)
  have hVV : V 0=v := congrArg Prod.snd (h0 z hmem)
  have hd := hD z hmem 0 ⟨by linarith,hε.le⟩
  have hQ : HasDerivAt Q (V 0) 0 := hd.fst
  have hV : HasDerivAt V ((-2:ℝ) • spray (abstractAtlasEnergy A i) (Q 0) (V 0)) 0 := hd.snd
  have h := (abstractAtlasIsometryPreservesSpray A ψ i j Q V 0
    (by rwa [hQQ]) (by rwa [hVV]) (by rwa [hQQ]) hQ hV).2
  have ha := ψ.smoothF i j q hq ht
  have ha' : DifferentiableAt ℝ (fderiv ℝ a) (Q 0) := by
    rw [hQQ]
    exact (ha.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  have hd' := (ha'.hasFDerivAt.comp_hasDerivAt 0 hQ).clm_apply hV
  have he := h.unique hd'
  simpa [a,hQQ,hVV] using he

theorem abstractIsometryConnectionPointwise (ψ : AbstractAtlasIsometry A) (i j : I)
    (q v w : Vec (Fin n)) (hq : q∈(A.chart i).target) (hv : v≠0)
    (ht : ψ.base ((A.chart i).symm q)∈(A.chart j).source) :
    let a := abstractIsometryCoordinateMap A ψ.base i j
    fderiv ℝ (spray (abstractAtlasEnergy A j) (a q)) (fderiv ℝ a q v) (fderiv ℝ a q w)+
      ((fderiv ℝ (fderiv ℝ a) q) v) w=
      fderiv ℝ a q (fderiv ℝ (spray (abstractAtlasEnergy A i) q) v w) := by
  let a := abstractIsometryCoordinateMap A ψ.base i j
  let T := fderiv ℝ a q
  let H := fderiv ℝ (fderiv ℝ a) q
  let L := abstractAtlasEnergy A i
  let M := abstractAtlasEnergy A j
  have hA := ψ.smoothF i j q hq ht
  have hsym : H v w = H w v := (hA.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))).isSymmSndFDerivAt (by simp) v w
  have hvA : T v≠0 := fun h => hv (abstractIsometryCoordinateDerivativeInjective A ψ i j q hq ht (show T v=T 0 by rw [h,map_zero]))
  have hqD : a q∈(A.chart j).target := (A.chart j).map_source ht
  have hC := (abstractAtlasSpraySmooth A i q v hq hv).differentiableAt (by simp)
  have hD := (abstractAtlasSpraySmooth A j (a q) (T v) hqD hvA).differentiableAt (by simp)
  have hmapC : HasFDerivAt (fun x : Vec (Fin n) => (q,x))
      ((0 : Vec (Fin n) →L[ℝ] Vec (Fin n)).prod (ContinuousLinearMap.id ℝ _)) v := by
    simpa using (hasFDerivAt_const q v).prodMk (hasFDerivAt_id v)
  have hmapD : HasFDerivAt (fun x : Vec (Fin n) => (a q,x))
      ((0 : Vec (Fin n) →L[ℝ] Vec (Fin n)).prod (ContinuousLinearMap.id ℝ _)) (T v) := by
    simpa using (hasFDerivAt_const (a q) (T v)).prodMk (hasFDerivAt_id (T v))
  have hC' : DifferentiableAt ℝ (spray L q) v :=
    (hC.hasFDerivAt.comp v hmapC).differentiableAt
  have hD' : DifferentiableAt ℝ (spray M (a q)) (T v) :=
    (hD.hasFDerivAt.comp (T v) hmapD).differentiableAt
  let z := fun s : ℝ => v+s • w
  have hz := affineHasDerivAt v w 0
  have hAz := T.hasFDerivAt.comp_hasDerivAt 0 hz
  have hleft := (hD'.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hAz (by simp)).const_smul (-2:ℝ)
  have hHv := H.hasFDerivAt.comp_hasDerivAt 0 hz
  have hH2 := hHv.clm_apply hz
  have hCz := (hC'.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hz (by simp)).const_smul (-2:ℝ)
  have hright := hH2.add (T.hasFDerivAt.comp_hasDerivAt 0 hCz)
  have hnear : ∀ᶠ s in nhds 0, z s≠0 := hz.continuousAt.eventually_ne (by simpa [z] using hv)
  have he : (fun s => H (z s) (z s)+T ((-2:ℝ) • spray L q (z s)))=ᶠ[nhds 0]
      (fun s => (-2:ℝ) • spray M (a q) (T (z s))) := by
    filter_upwards [hnear] with s hs
    exact (abstractAtlasIsometrySprayPointwise A ψ i j q (z s) hq hs ht).symm
  have he' := hleft.unique (hright.congr_of_eventuallyEq he.symm)
  simp only [Function.comp_apply,zero_smul,add_zero,map_smul] at he'
  funext i
  have hi := congrFun he' i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hsym] at hi
  change (fderiv ℝ (spray M (a q)) (T v) (T w)) i + H v w i = T (fderiv ℝ (spray L q) v w) i
  rw [hsym]; linarith


theorem abstractIsometryCovariantAt (ψ : AbstractAtlasIsometry A) (i k : I)
    (q v j : ℝ → Vec (Fin n)) (t : ℝ)
    (hqt : q t∈(A.chart i).target) (hvt : v t≠0) (ht : ψ.base ((A.chart i).symm (q t))∈(A.chart k).source)
    (hq : HasDerivAt q (v t) t) (hj : DifferentiableAt ℝ j t) :
    let a := abstractIsometryCoordinateMap A ψ.base i k
    let Q := fun r => a (q r)
    let V := fun r => fderiv ℝ a (q r) (v r)
    let J := fun r => fderiv ℝ a (q r) (j r)
    coordinateCovariantAt (abstractAtlasEnergy A k) Q V J t=
      fderiv ℝ a (q t) (coordinateCovariantAt (abstractAtlasEnergy A i) q v j t) := by
  let a := abstractIsometryCoordinateMap A ψ.base i k
  let T := fderiv ℝ a (q t)
  let H := fderiv ℝ (fderiv ℝ a) (q t)
  let L := abstractAtlasEnergy A i
  let M := abstractAtlasEnergy A k
  have ha := ψ.smoothF i k (q t) hqt ht
  have hd := ((ha.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hq
  have hJ := hd.clm_apply hj.hasDerivAt
  have hconn := abstractIsometryConnectionPointwise A ψ i k (q t) (v t) (j t) hqt hvt ht
  change deriv (fun r => fderiv ℝ a (q r) (j r)) t+
    fderiv ℝ (spray M (a (q t))) (T (v t)) (T (j t))=
    T (deriv j t+fderiv ℝ (spray L (q t)) (v t) (j t))
  have hJd := hJ.deriv
  change deriv (fun r => fderiv ℝ a (q r) (j r)) t = _ at hJd
  rw [hJd,map_add]
  change (H (v t) (j t)+T (deriv j t))+
    fderiv ℝ (spray M (a (q t))) (T (v t)) (T (j t))=_
  have he : fderiv ℝ (spray M (a (q t))) (T (v t)) (T (j t))+
    H (v t) (j t)=T (fderiv ℝ (spray L (q t)) (v t) (j t)) := hconn
  rw [←he]
  abel

end
end HomogeneousRanders
