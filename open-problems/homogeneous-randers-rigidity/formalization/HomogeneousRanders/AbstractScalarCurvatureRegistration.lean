import HomogeneousRanders.AbstractScalarNormalBaseJacobi
import HomogeneousRanders.AbstractScalarNormalJacobiGram
import HomogeneousRanders.ActualScalarPhaseTrace

/-! The true scalar flag condition in an abstract Finsler atlas.
The local normal eigenvalue is the actual normalized curvature trace;
its independence of chart is proved using the genuine nonzero normal
base variation and actual second-covariant chart transformation. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff BigOperators
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))

def AbstractAtlasScalarFlag : Prop :=
  ∀ i q v,q∈(A.chart i).target→v≠0→∃ κ : ℝ,FlagEquation (abstractAtlasEnergy A i) q v κ

theorem abstractAtlasNormalCurvatureOfFlagEquation
    (i : I) (q v : ℝ→Vec (Fin n)) (t : ℝ)
    (hqt : q t∈(A.chart i).target) (hvt : v t≠0)
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v ((-2:ℝ) • spray (abstractAtlasEnergy A i) (q t) (v t)) t)
    (hunit : A.norm i (q t) (v t)=1)
    (κ : ℝ) (hK : FlagEquation (abstractAtlasEnergy A i) (q t) (v t) κ) :
    ∀ u,bilinear (gMatrix (abstractAtlasEnergy A i) (q t) (v t)) (v t) u=0→
      matrixAct (curvatureMatrix (abstractAtlasEnergy A i) (q t) (v t)) u=κ • u := by
  let L := abstractAtlasEnergy A i
  let G := gMatrix L (q t) (v t)
  let R := curvatureMatrix L (q t) (v t)
  let y := v t
  have hG : G.transpose=G := abstractAtlasMetricSymmetric A i (q t) (v t) hqt hvt
  have hGR : (G*R).transpose=G*R :=
    abstractAtlasCurvatureSelfAdjointAlongGeodesic A i q v t hqt hvt hq hv
  have hRy : matrixAct R y=0 :=
    abstractAtlasRadialCurvatureAlongGeodesic A i q v t hqt hvt hq hv
  have hself : ∀ u w,bilinear G (matrixAct R u) w=bilinear G u (matrixAct R w) := by
    intro u w
    rw [bilinearSymmetric G hG (matrixAct R u) w,bilinearMatrixPairing,bilinearMatrixPairing,
      ←matrixActMulActual,←matrixActMulActual]
    rw [←bilinearMatrixPairing,←bilinearMatrixPairing]
    exact bilinearSymmetric (G*R) hGR _ _
  have hn : ∀ u,bilinear G y u=0→bilinear G y (matrixAct R u)=0 := by
    intro u hu
    rw [←hself y u,hRy]
    simp [bilinear]
  have hpos : ∀ u,u≠0→0<bilinear G u u :=
    fun u hu=>A.strongConvex i (q t) (v t) u hqt hvt hu
  have hflag := hK
  have hL : 2*L (q t) y=1 := by
    change 2*((A.norm i (q t) (v t))^2/2)=1
    rw [hunit];norm_num
  exact scalarNormalOperator G R y κ hG hpos hself hn
    (fun u hu=>by have h:=hflag u hu;rw [hL,mul_one] at h;exact h)

theorem abstractAtlasCurvatureEntriesSmooth (c : I) (q v : Vec (Fin n))
    (hq : q∈(A.chart c).target) (hv : v≠0) (i j : Fin n) :
    ContDiffAt ℝ ∞
      (fun z : Vec (Fin n) × Vec (Fin n) => curvatureMatrix (abstractAtlasEnergy A c) z.1 z.2 i j)
      (q,v) := by
  have _t2 : T2Space M := inferInstance
  let L := abstractAtlasEnergy A c
  have hs := abstractAtlasSpraySmooth A c q v hq hv
  have hS : ∀ i, ContDiffAt ℝ ∞ (Function.uncurry (sprayComp L i)) (q,v) :=
    fun i => (contDiffAt_pi.1 hs) i
  have hX := localSmoothPartialX (sprayComp L i) q v (hS i) j
  have hY : ∀ i j, ContDiffAt ℝ ∞
      (Function.uncurry (fun a b => dY (sprayComp L i) a b j)) (q,v) :=
    fun i j => localSmoothPartialY (sprayComp L i) q v (hS i) j
  have hYX : ∀ k, ContDiffAt ℝ ∞
      (Function.uncurry (fun a b => dX (fun p w => dY (sprayComp L i) p w j) a b k)) (q,v) :=
    fun k => localSmoothPartialX _ q v (hY i j) k
  have hYY : ∀ k, ContDiffAt ℝ ∞
      (Function.uncurry (fun a b => dY (fun p w => dY (sprayComp L i) p w j) a b k)) (q,v) :=
    fun k => localSmoothPartialY _ q v (hY i j) k
  unfold curvatureMatrix
  fun_prop

def abstractAtlasScalarTrace (i : I) (q v : Vec (Fin n)) : ℝ :=
  (∑ j,curvatureMatrix (abstractAtlasEnergy A i) q v j j)/((n:ℝ)-1)

theorem abstractAtlasScalarTraceSmooth (i : I) (q v : Vec (Fin n))
    (hq : q∈(A.chart i).target) (hv : v≠0) :
    ContDiffAt ℝ ∞ (fun z : AbstractChartPhase n=>abstractAtlasScalarTrace A i z.1 z.2) (q,v) := by
  unfold abstractAtlasScalarTrace
  exact (ContDiffAt.sum (s:=Finset.univ)
    (fun j hj=>abstractAtlasCurvatureEntriesSmooth A i q v hq hv j j)).div_const _

theorem abstractScalarTraceNormalOperator
    (hn : 2≤n) (hK : AbstractAtlasScalarFlag A) (γ : ℝ→AbstractManifoldUnitState A)
    (hγ : AbstractAtlasGlobalUnitGeodesic A γ) (i : I) (t : ℝ)
    (hi : abstractUnitStateBase A (γ t)∈(A.chart i).source) :
    let q := abstractStatePosition A i (γ t)
    let v := abstractStateVelocity A i (γ t)
    let L := abstractAtlasEnergy A i
    ∀ w,bilinear (gMatrix L q v) v w=0→
      matrixAct (curvatureMatrix L q v) w=abstractAtlasScalarTrace A i q v • w := by
  let q := fun r=>abstractStatePosition A i (γ r)
  let v := fun r=>abstractStateVelocity A i (γ r)
  let L := abstractAtlasEnergy A i
  obtain ⟨hqt,hvt⟩ := abstractUnitStateSlit A i (γ t) hi
  obtain ⟨hq,hv⟩ := (hγ t).2 i hi
  obtain ⟨κ,hκ⟩ := hK i (q t) (v t) hqt hvt
  have hN := abstractAtlasNormalCurvatureOfFlagEquation A i q v t hqt hvt hq hv
    (abstractAtlasUnitCoordinateNorm A i (γ t) hi) κ hκ
  have hR := abstractAtlasRadialCurvatureAlongGeodesic A i q v t hqt hvt hq hv
  have hpos := A.strongConvex i (q t) (v t) (v t) hqt hvt hvt
  have htrace := scalarNormalTrace (gMatrix L (q t) (v t)) (curvatureMatrix L (q t) (v t))
    (v t) κ hpos.ne' hR hN
  have hn' : (1:ℝ)<(n:ℝ) := by exact_mod_cast (show 1<n by omega)
  have he : abstractAtlasScalarTrace A i (q t) (v t)=κ := by
    unfold abstractAtlasScalarTrace
    rw [htrace]
    field_simp [sub_ne_zero.mpr (ne_of_gt hn')]
  change ∀ w,bilinear (gMatrix L (q t) (v t)) (v t) w=0 → matrixAct (curvatureMatrix L (q t) (v t)) w=abstractAtlasScalarTrace A i (q t) (v t) • w
  rw [he]
  exact hN

include G in
theorem abstractScalarTraceChartIndependent
    (hn : 2≤n) (hK : AbstractAtlasScalarFlag A) (z : AbstractManifoldUnitState A)
    (i k : I) (hi : abstractUnitStateBase A z∈(A.chart i).source)
    (hk : abstractUnitStateBase A z∈(A.chart k).source) :
    abstractAtlasScalarTrace A i (abstractStatePosition A i z) (abstractStateVelocity A i z)=
      abstractAtlasScalarTrace A k (abstractStatePosition A k z) (abstractStateVelocity A k z) := by
  let q := abstractStatePosition A i z
  let v := abstractStateVelocity A i z
  obtain ⟨hqt,hvt⟩ := abstractUnitStateSlit A i z hi
  obtain ⟨w,hwN,hw⟩ := positiveNormalExists hn (gMatrix (abstractAtlasEnergy A i) q v) v hvt
    (fun u hu=>A.strongConvex i q v u hqt hvt hu)
  obtain ⟨J,hJ,hJ0⟩ := abstractActualBaseNormalJacobiExists A G z i hi w hw
  let γ := fun t=>G.flow t z
  have hγ := abstractAtlasCompleteFlowGlobalGeodesic A G z
  have hi0 : abstractUnitStateBase A (γ 0)∈(A.chart i).source := by simpa [γ,G.initial] using hi
  have hk0 : abstractUnitStateBase A (γ 0)∈(A.chart k).source := by simpa [γ,G.initial] using hk
  have hcurve0 : γ 0=z := G.initial _
  have hR := abstractCrossChartJacobiCurvatureAction A γ J hγ hJ i k 0 hi0 hk0
  have hN1 := abstractScalarTraceNormalOperator A hn hK γ hγ i 0 hi0
    (abstractTangentCoordinateVelocity A i (J 0)) (hJ.2 i 0 hi0).2.1
  have hN2 := abstractScalarTraceNormalOperator A hn hK γ hγ k 0 hk0
    (abstractTangentCoordinateVelocity A k (J 0)) (hJ.2 k 0 hk0).2.1
  have htrans := abstractTangentCoordinateTransition A (J 0) i k
    (by rwa [hJ.1 0]) (by rwa [hJ.1 0])
  rw [hJ.1 0] at htrans
  change abstractTangentCoordinateVelocity A k (J 0) = fderiv ℝ (abstractChartTransition A i k) (abstractStatePosition A i (γ 0)) (abstractTangentCoordinateVelocity A i (J 0)) at htrans
  dsimp only at hR
  rw [hN1,hN2,map_smul,←htrans,hcurve0] at hR
  have hNk : abstractTangentCoordinateVelocity A k (J 0)≠0 := by
    intro hzero
    rw [htrans,hcurve0,hJ0] at hzero
    have hbase : (A.chart i).symm q∈(A.chart k).source := by
      change (A.chart i).symm (A.chart i (abstractUnitStateBase A z))∈_
      rw [(A.chart i).left_inv hi];exact hk
    exact hwN (abstractChartTransitionDerivativeInjective A i k q hqt hbase (by simpa using hzero))
  exact ((smul_left_injective ℝ hNk) hR).symm

end
end HomogeneousRanders
