import HomogeneousRanders.AbstractScalarIsometryConnection
import HomogeneousRanders.AbstractScalarCrossChartCovariantJacobi
import HomogeneousRanders.ActualPhaseJacobi
import HomogeneousRanders.ActualCovariantJacobiDerivative

/-! Genuine local curvature naturality. No global geodesic flow is used.
The only local input is the already-proved pointwise spray and vertical
connection transformation. Differentiate those identities along affine
coordinate jets, then use R = 2 G_x - Ndot - N². -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff BigOperators
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)

private theorem localBaseMatrixAction (i : I) (q v w : Vec (Fin n))
    (hq : q∈(A.chart i).target) (hv : v≠0) :
    matrixAct (sprayBaseMatrix (abstractAtlasEnergy A i) q v) w=
      fderiv ℝ (fun p=>spray (abstractAtlasEnergy A i) p v) q w := by
  have _baseHausdorff : T2Space M := inferInstance
  let L := abstractAtlasEnergy A i
  have hs : DifferentiableAt ℝ (Function.uncurry (spray L)) (q,v) :=
    (abstractAtlasSpraySmooth A i q v hq hv).differentiableAt (by simp)
  have hmap : DifferentiableAt ℝ (fun r : Vec (Fin n) => (r,v)) q := by fun_prop
  have h := hs.comp q hmap
  change DifferentiableAt ℝ (fun r=>spray L r v) q at h
  funext j
  have hp := (ContinuousLinearMap.proj j).hasFDerivAt.comp q h.hasFDerivAt
  have he := congrArg (fun D : Vec (Fin n) →L[ℝ] ℝ => D w) hp.fderiv
  change fderiv ℝ (fun p=>sprayComp L j p v) q w=(fderiv ℝ (fun p=>spray L p v) q w) j at he
  rw [←he,derivativeCoordinateExpansion]
  unfold matrixAct sprayBaseMatrix dX
  apply Finset.sum_congr rfl
  intro k hk
  ring

private theorem localSprayJetDerivative (i : I) (q v : ℝ→Vec (Fin n))
    (t : ℝ) (dq dv : Vec (Fin n)) (hqt : q t∈(A.chart i).target) (hvt : v t≠0)
    (hq : HasDerivAt q dq t) (hv : HasDerivAt v dv t) :
    HasDerivAt (fun s=>spray (abstractAtlasEnergy A i) (q s) (v s))
      (matrixAct (sprayBaseMatrix (abstractAtlasEnergy A i) (q t) (v t)) dq+
       matrixAct (sprayVerticalMatrix (abstractAtlasEnergy A i) (q t) (v t)) dv) t := by
  let L := abstractAtlasEnergy A i
  let F := Function.uncurry (spray L)
  have hF : DifferentiableAt ℝ F (q t,v t) :=
    (abstractAtlasSpraySmooth A i (q t) (v t) hqt hvt).differentiableAt (by simp)
  have hh := hF.hasFDerivAt.comp_hasDerivAt t (hq.prodMk hv)
  rw [splitProductDerivativeVector F (q t) (v t) dq dv hF] at hh
  change HasDerivAt (fun s=>spray L (q s) (v s))
    (fderiv ℝ (fun p=>spray L p (v t)) (q t) dq+
     fderiv ℝ (spray L (q t)) (v t) dv) t at hh
  rw [←localBaseMatrixAction A i (q t) (v t) dq hqt hvt,
    ←abstractSprayVerticalMatrixAction A i (q t) (v t) dv hqt hvt] at hh
  exact hh

private theorem localVerticalActDerivative (i : I) (q v J : ℝ→Vec (Fin n))
    (t : ℝ) (Jd : Vec (Fin n)) (hqt : q t∈(A.chart i).target) (hvt : v t≠0)
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v ((-2:ℝ) • spray (abstractAtlasEnergy A i) (q t) (v t)) t)
    (hJ : HasDerivAt J Jd t) :
    HasDerivAt (fun s=>matrixAct (sprayVerticalMatrix (abstractAtlasEnergy A i) (q s) (v s)) (J s))
      (matrixAct (sprayVerticalRate (abstractAtlasEnergy A i) (q t) (v t)) (J t)+
       matrixAct (sprayVerticalMatrix (abstractAtlasEnergy A i) (q t) (v t)) Jd) t := by
  have _baseHausdorff : T2Space M := inferInstance
  let L := abstractAtlasEnergy A i
  have hN : ∀ j k, HasDerivAt (fun s=>sprayVerticalMatrix L (q s) (v s) j k)
      (sprayVerticalRate L (q t) (v t) j k) t := by
    intro j k
    have hS := (contDiffAt_pi.1 (abstractAtlasSpraySmooth A i (q t) (v t) hqt hvt)) j
    have hN' := localSmoothPartialY (sprayComp L j) (q t) (v t) hS k
    exact verticalEntryDerivativeAlongGeodesic L q v t j k hq hv (hN'.differentiableAt (by simp))
  exact matrixActCurveDerivative (fun s=>sprayVerticalMatrix L (q s) (v s)) J t
    (sprayVerticalRate L (q t) (v t)) Jd hN hJ

/-- The two already proved local laws for a genuine coordinate change.
The connection law uses the symmetric second differential with the
arguments in the order convenient for differentiating along the spray. -/
private def LocalSprayChartCondition (i k : I) (a : Vec (Fin n)→Vec (Fin n))
    (p : Vec (Fin n)) : Prop :=
  p∈(A.chart i).target ∧ a p∈(A.chart k).target ∧ ContDiffAt ℝ ∞ a p ∧
  ∀ u : Vec (Fin n), u≠0→
    let T := fderiv ℝ a p
    let H := fderiv ℝ (fderiv ℝ a) p
    let L := abstractAtlasEnergy A i
    let R := abstractAtlasEnergy A k
    T u≠0 ∧
    (-2:ℝ) • spray R (a p) (T u)=H u u+T ((-2:ℝ) • spray L p u) ∧
    ∀ w : Vec (Fin n),
      matrixAct (sprayVerticalMatrix R (a p) (T u)) (T w)+H w u=
        T (matrixAct (sprayVerticalMatrix L p u) w)

/-- Base derivative of the spray transformation along the affine
coordinate jet p(s)=q+s*w, keeping the source velocity fixed. -/
private theorem localSprayBaseTransform (i k : I) (a : Vec (Fin n)→Vec (Fin n))
    (q v w : Vec (Fin n)) (hv : v≠0)
    (hnear : ∀ᶠ p in nhds q, LocalSprayChartCondition A i k a p) :
    let T := fderiv ℝ a q
    let H := fderiv ℝ (fderiv ℝ a) q
    let K := fderiv ℝ (fderiv ℝ (fderiv ℝ a)) q
    let L := abstractAtlasEnergy A i
    let R := abstractAtlasEnergy A k
    (2:ℝ) • matrixAct (sprayBaseMatrix R (a q) (T v)) (T w)=
      (2:ℝ) • T (matrixAct (sprayBaseMatrix L q v) w)+
      (2:ℝ) • H w (spray L q v)-K w v v-
      (2:ℝ) • matrixAct (sprayVerticalMatrix R (a q) (T v)) (H w v) := by
  let T := fderiv ℝ a q
  let H := fderiv ℝ (fderiv ℝ a) q
  let K := fderiv ℝ (fderiv ℝ (fderiv ℝ a)) q
  let L := abstractAtlasEnergy A i
  let R := abstractAtlasEnergy A k
  obtain ⟨hq,hQ,ha,hdata⟩ := hnear.self_of_nhds
  have hV := (hdata v hv).1
  let p := fun s : ℝ=>q+s • w
  let Q := fun s=>a (p s)
  let V := fun s=>fderiv ℝ a (p s) v
  have hp0 : p 0=q := by simp [p]
  have hQ0 : Q 0=a q := by simp only [Q,hp0]
  have hV0 : V 0=T v := by simp only [V,hp0,T]
  have hp : HasDerivAt p w 0 := affineHasDerivAt q w 0
  have hpN : ∀ᶠ s in nhds 0, LocalSprayChartCondition A i k a (p s) :=
    hp.continuousAt.tendsto.eventually (by rw [hp0];exact hnear)
  have hTd : HasDerivAt (fun s=>fderiv ℝ a (p s)) (H w) 0 :=
    ((ha.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp hp0.symm
  have hHd : HasDerivAt (fun s=>fderiv ℝ (fderiv ℝ a) (p s)) (K w) 0 :=
    (((ha.fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp hp0.symm
  have hQd : HasDerivAt Q (T w) 0 :=
    (ha.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp hp0.symm
  have hVd : HasDerivAt V (H w v) 0 := by
    simpa only [V,map_zero,add_zero] using hTd.clm_apply (hasDerivAt_const (0:ℝ) v)
  have hP : HasDerivAt (fun s=>spray L (p s) v)
      (matrixAct (sprayBaseMatrix L q v) w) 0 := by
    have h := localSprayJetDerivative A i p (fun _=>v) 0 w 0
      (by rwa [hp0]) hv hp (hasDerivAt_const (0:ℝ) v)
    simpa only [hp0,matrixActZeroVector,add_zero] using h
  have hP' : HasDerivAt (fun s=>spray R (Q s) (V s))
      (matrixAct (sprayBaseMatrix R (a q) (T v)) (T w)+
       matrixAct (sprayVerticalMatrix R (a q) (T v)) (H w v)) 0 := by
    have h := localSprayJetDerivative A k Q V 0 (T w) (H w v)
      (by rwa [hQ0]) (by rwa [hV0]) hQd hVd
    simpa only [hQ0,hV0] using h
  have hH1 : HasDerivAt (fun s=>fderiv ℝ (fderiv ℝ a) (p s) v) (K w v) 0 := by
    simpa only [map_zero,add_zero] using hHd.clm_apply (hasDerivAt_const (0:ℝ) v)
  have hH2 : HasDerivAt (fun s=>fderiv ℝ (fderiv ℝ a) (p s) v v) (K w v v) 0 := by
    simpa only [map_zero,add_zero] using hH1.clm_apply (hasDerivAt_const (0:ℝ) v)
  have hRhs := hH2.add (hTd.clm_apply (hP.const_smul (-2:ℝ)))
  have hLhs := hP'.const_smul (-2:ℝ)
  have hEq : (fun s=>fderiv ℝ (fderiv ℝ a) (p s) v v+
      fderiv ℝ a (p s) ((-2:ℝ) • spray L (p s) v))=ᶠ[nhds 0]
      (fun s=>(-2:ℝ) • spray R (Q s) (V s)) := by
    filter_upwards [hpN] with s hs
    exact ((hs.2.2.2 v hv).2.1).symm
  have h := hLhs.unique (hRhs.congr_of_eventuallyEq hEq.symm)
  change (-2:ℝ) • (matrixAct (sprayBaseMatrix R (a q) (T v)) (T w)+
      matrixAct (sprayVerticalMatrix R (a q) (T v)) (H w v))=
    K w v v+(H w ((-2:ℝ) • spray L (p 0) v)+
      fderiv ℝ a (p 0) ((-2:ℝ) • matrixAct (sprayBaseMatrix L q v) w)) at h
  rw [hp0,map_smul,map_smul] at h
  funext j
  have hh := congrFun h j
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul] at hh ⊢
  linarith

/-- Differentiate the connection transformation along the affine phase
jet p'=v, u'=-2G. Both chart jets satisfy the geodesic equation at the
base point; the full geodesic need not exist beyond this neighbourhood. -/
private theorem localSprayVerticalRateTransform (i k : I)
    (a : Vec (Fin n)→Vec (Fin n)) (q v w : Vec (Fin n)) (hv : v≠0)
    (hnear : ∀ᶠ p in nhds q, LocalSprayChartCondition A i k a p) :
    let T := fderiv ℝ a q
    let H := fderiv ℝ (fderiv ℝ a) q
    let K := fderiv ℝ (fderiv ℝ (fderiv ℝ a)) q
    let L := abstractAtlasEnergy A i
    let R := abstractAtlasEnergy A k
    matrixAct (sprayVerticalRate R (a q) (T v)) (T w)=
      H v (matrixAct (sprayVerticalMatrix L q v) w)+
      T (matrixAct (sprayVerticalRate L q v) w)-K v w v+
      (2:ℝ) • H w (spray L q v)-
      matrixAct (sprayVerticalMatrix R (a q) (T v)) (H v w) := by
  let T := fderiv ℝ a q
  let H := fderiv ℝ (fderiv ℝ a) q
  let K := fderiv ℝ (fderiv ℝ (fderiv ℝ a)) q
  let L := abstractAtlasEnergy A i
  let R := abstractAtlasEnergy A k
  let P := spray L q v
  obtain ⟨hq,hQ,ha,hdata⟩ := hnear.self_of_nhds
  obtain ⟨hV,hsp,_⟩ := hdata v hv
  let p := fun s : ℝ=>q+s • v
  let u := fun s : ℝ=>v+s • ((-2:ℝ) • P)
  let Q := fun s=>a (p s)
  let V := fun s=>fderiv ℝ a (p s) (u s)
  let J := fun s=>fderiv ℝ a (p s) w
  have hp0 : p 0=q := by simp [p]
  have hu0 : u 0=v := by simp [u]
  have hQ0 : Q 0=a q := by simp only [Q,hp0]
  have hV0 : V 0=T v := by simp only [V,hp0,hu0,T]
  have hJ0 : J 0=T w := by simp only [J,hp0,T]
  have hp : HasDerivAt p v 0 := affineHasDerivAt q v 0
  have hu : HasDerivAt u ((-2:ℝ) • P) 0 := affineHasDerivAt v _ 0
  have hpN : ∀ᶠ s in nhds 0, LocalSprayChartCondition A i k a (p s) :=
    hp.continuousAt.tendsto.eventually (by rw [hp0];exact hnear)
  have huN : ∀ᶠ s in nhds 0,u s≠0 :=
    hu.continuousAt.eventually_ne (by rwa [hu0])
  have hTd : HasDerivAt (fun s=>fderiv ℝ a (p s)) (H v) 0 :=
    ((ha.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp hp0.symm
  have hHd : HasDerivAt (fun s=>fderiv ℝ (fderiv ℝ a) (p s)) (K v) 0 :=
    (((ha.fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp hp0.symm
  have hQd0 : HasDerivAt Q (T v) 0 :=
    (ha.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp hp0.symm
  have hQd : HasDerivAt Q (V 0) 0 := by rwa [hV0]
  have hVd : HasDerivAt V ((-2:ℝ) • spray R (Q 0) (V 0)) 0 := by
    rw [hQ0,hV0,hsp]
    simpa only [hp0,hu0] using hTd.clm_apply hu
  have hJd : HasDerivAt J (H v w) 0 := by
    simpa only [J,map_zero,add_zero] using hTd.clm_apply (hasDerivAt_const (0:ℝ) w)
  have hps : HasDerivAt p (u 0) 0 := by rwa [hu0]
  have hus : HasDerivAt u ((-2:ℝ) • spray L (p 0) (u 0)) 0 := by
    rw [hp0,hu0]
    exact hu
  have hNw : HasDerivAt (fun s=>matrixAct (sprayVerticalMatrix L (p s) (u s)) w)
      (matrixAct (sprayVerticalRate L q v) w) 0 := by
    have hh := localVerticalActDerivative A i p u (fun _=>w) 0 0
      (by rwa [hp0]) (by rwa [hu0]) hps hus (hasDerivAt_const (0:ℝ) w)
    simpa only [hp0,hu0,matrixActZeroVector,add_zero] using hh
  have hN' : HasDerivAt (fun s=>matrixAct (sprayVerticalMatrix R (Q s) (V s)) (J s))
      (matrixAct (sprayVerticalRate R (a q) (T v)) (T w)+
       matrixAct (sprayVerticalMatrix R (a q) (T v)) (H v w)) 0 := by
    have hh := localVerticalActDerivative A k Q V J 0 (H v w)
      (by rwa [hQ0]) (by rwa [hV0]) hQd hVd hJd
    simpa only [hQ0,hV0,hJ0] using hh
  have hHw : HasDerivAt (fun s=>fderiv ℝ (fderiv ℝ a) (p s) w) (K v w) 0 := by
    simpa only [map_zero,add_zero] using hHd.clm_apply (hasDerivAt_const (0:ℝ) w)
  have hHwu := hHw.clm_apply hu
  have hLhs := hN'.add hHwu
  have hRhs := hTd.clm_apply hNw
  have hEq : (fun s=>matrixAct (sprayVerticalMatrix R (Q s) (V s)) (J s)+
      fderiv ℝ (fderiv ℝ a) (p s) w (u s))=ᶠ[nhds 0]
      (fun s=>fderiv ℝ a (p s) (matrixAct (sprayVerticalMatrix L (p s) (u s)) w)) := by
    filter_upwards [hpN,huN] with s hs hu'
    exact (hs.2.2.2 (u s) hu').2.2 w
  have h := hLhs.unique (hRhs.congr_of_eventuallyEq hEq)
  change (matrixAct (sprayVerticalRate R (a q) (T v)) (T w)+
      matrixAct (sprayVerticalMatrix R (a q) (T v)) (H v w))+
      (K v w (u 0)+fderiv ℝ (fderiv ℝ a) (p 0) w ((-2:ℝ) • P))=
    H v (matrixAct (sprayVerticalMatrix L (p 0) (u 0)) w)+
      fderiv ℝ a (p 0) (matrixAct (sprayVerticalRate L q v) w) at h
  rw [hp0,hu0,map_smul] at h
  funext j
  have hh := congrFun h j
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul] at hh ⊢
  linarith

/-- Curvature operator naturality follows by exact cancellation of the
two differentiated laws and the square of the connection. -/
private theorem localCurvatureNaturality (i k : I)
    (a : Vec (Fin n)→Vec (Fin n)) (q v w : Vec (Fin n)) (hv : v≠0)
    (hnear : ∀ᶠ p in nhds q, LocalSprayChartCondition A i k a p) :
    let T := fderiv ℝ a q
    matrixAct (curvatureMatrix (abstractAtlasEnergy A k) (a q) (T v)) (T w)=
      T (matrixAct (curvatureMatrix (abstractAtlasEnergy A i) q v) w) := by
  let T := fderiv ℝ a q
  let H := fderiv ℝ (fderiv ℝ a) q
  let K := fderiv ℝ (fderiv ℝ (fderiv ℝ a)) q
  let L := abstractAtlasEnergy A i
  let R := abstractAtlasEnergy A k
  let N := sprayVerticalMatrix L q v
  let N' := sprayVerticalMatrix R (a q) (T v)
  obtain ⟨_,_,ha,hdata⟩ := hnear.self_of_nhds
  have hconn := (hdata v hv).2.2
  have hH : ∀ x y,H x y=H y x := fun x y=>
    (ha.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))).isSymmSndFDerivAt (by simp) x y
  have hK : K w v v=K v w v := by
    have hsym : K w v=K v w :=
      ((ha.fderiv_right (m:=∞) (by simp)).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))).isSymmSndFDerivAt (by simp) w v
    exact congrArg (fun D : Vec (Fin n)→L[ℝ] Vec (Fin n)=>D v) hsym
  have hB := localSprayBaseTransform A i k a q v w hv hnear
  have hN := localSprayVerticalRateTransform A i k a q v w hv hnear
  have hNN : matrixAct N' (matrixAct N' (T w))=
      T (matrixAct N (matrixAct N w))-H (matrixAct N w) v-
      matrixAct N' (H w v) := by
    have hw : matrixAct N' (T w)=T (matrixAct N w)-H w v :=
      eq_sub_of_add_eq (hconn w)
    have hw' : matrixAct N' (T (matrixAct N w))=
        T (matrixAct N (matrixAct N w))-H (matrixAct N w) v :=
      eq_sub_of_add_eq (hconn (matrixAct N w))
    rw [hw,matrixActSubVector,hw']
  change matrixAct (curvatureMatrix R (a q) (T v)) (T w)=
      T (matrixAct (curvatureMatrix L q v) w)
  simp only [actualCanonicalCurvatureDecomposition,matrixActSubActual,
    matrixActSmulActual,matrixActMulActual,map_sub,map_smul]
  rw [hB,hN,hNN,hK,hH v (matrixAct N w),hH v w]
  funext j
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
  ring

/-- Genuine isometry naturality on an actual source slit-chart point;
all local law hypotheses are discharged by the existing isometry proofs. -/
theorem abstractLocalIsometryCurvatureNaturality (ψ : AbstractAtlasIsometry A)
    (i k : I) (q v w : Vec (Fin n)) (hq : q∈(A.chart i).target) (hv : v≠0)
    (ht : ψ.base ((A.chart i).symm q)∈(A.chart k).source) :
    let a := abstractIsometryCoordinateMap A ψ.base i k
    let T := fderiv ℝ a q
    matrixAct (curvatureMatrix (abstractAtlasEnergy A k) (a q) (T v)) (T w)=
      T (matrixAct (curvatureMatrix (abstractAtlasEnergy A i) q v) w) := by
  let a := abstractIsometryCoordinateMap A ψ.base i k
  have hnear : ∀ᶠ p in nhds q,LocalSprayChartCondition A i k a p := by
    filter_upwards [abstractIsometryCoordinateNear A ψ.base i k q hq ht] with p hp
    have hp' : a p∈(A.chart k).target := (A.chart k).map_source hp.2
    have ha := ψ.smoothF i k p hp.1 hp.2
    refine ⟨hp.1,hp',ha,?_⟩
    intro u hu
    have hu' : fderiv ℝ a p u≠0 :=
      fun h=>hu (abstractIsometryCoordinateDerivativeInjective A ψ i k p hp.1 hp.2 (by rwa [map_zero]))
    refine ⟨hu',abstractAtlasIsometrySprayPointwise A ψ i k p u hp.1 hu hp.2,?_⟩
    intro z
    rw [abstractSprayVerticalMatrixAction A k (a p) (fderiv ℝ a p u)
      (fderiv ℝ a p z) hp' hu',
      abstractSprayVerticalMatrixAction A i p u z hp.1 hu]
    rw [(ha.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))).isSymmSndFDerivAt (by simp) z u]
    exact abstractIsometryConnectionPointwise A ψ i k p u z hp.1 hu hp.2
  exact localCurvatureNaturality A i k a q v w hv hnear

/-- The same law on an actual overlap, not requiring global completeness. -/
theorem abstractLocalCrossChartCurvatureNaturality (i k : I)
    (q v w : Vec (Fin n)) (hq : q∈(A.chart i).target) (hv : v≠0)
    (ht : (A.chart i).symm q∈(A.chart k).source) :
    let a := abstractChartTransition A i k
    let T := fderiv ℝ a q
    matrixAct (curvatureMatrix (abstractAtlasEnergy A k) (a q) (T v)) (T w)=
      T (matrixAct (curvatureMatrix (abstractAtlasEnergy A i) q v) w) := by
  let a := abstractChartTransition A i k
  have hnear : ∀ᶠ p in nhds q,LocalSprayChartCondition A i k a p := by
    filter_upwards [abstractChartTransitionNear A i k q hq ht] with p hp
    have hp' : a p∈(A.chart k).target := abstractChartTransitionTarget A i k p hp.2
    have ha := A.transitionSmooth i k p hp.1 hp.2
    refine ⟨hp.1,hp',ha,?_⟩
    intro u hu
    have hu' : fderiv ℝ a p u≠0 :=
      fun h=>hu (abstractChartTransitionDerivativeInjective A i k p hp.1 hp.2 (by rwa [map_zero]))
    refine ⟨hu',abstractAtlasCrossChartSprayPointwise A i k p u hp.1 hu hp.2,?_⟩
    intro z
    rw [abstractSprayVerticalMatrixAction A k (a p) (fderiv ℝ a p u)
      (fderiv ℝ a p z) hp' hu',
      abstractSprayVerticalMatrixAction A i p u z hp.1 hu]
    have hsym : (fderiv ℝ (fderiv ℝ a) p) z u=(fderiv ℝ (fderiv ℝ a) p) u z :=
      (ha.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))).isSymmSndFDerivAt (by simp) z u
    rw [hsym]
    exact abstractCrossChartConnectionPointwise A i k p u z hp.1 hu hp.2
  exact localCurvatureNaturality A i k a q v w hv hnear

end
end HomogeneousRanders
