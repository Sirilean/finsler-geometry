import HomogeneousRanders.ActualSU2NonantipodalExtrema
import HomogeneousRanders.ActualSU2BodyMeanEndgame
import HomogeneousRanders.SU2SphereRotationArea

/-! Complete original three-dimensional rigidity chain under the
common conjugate endpoint and no-return conclusions. The actual
mean, orbitwise area bound, global area preservation, and trace
equality are proved in the preceding source files. The remaining
general common-time lemma is explicitly not made an extra
assumption of the final paper theorem. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped Interval
open Filter Topology Set MeasureTheory

theorem actualSU2FrameAreaPreserving (e f n : Vec (Fin 3))
    (he : dot e e=1) (hf : dot f f=1) (hn : dot n n=1)
    (hef : dot e f=0) (hne : dot n e=0) (hnf : dot n f=0)
    (hor : su2BodyCross e f=n) :
    MeasurePreserving (su2FrameSphereRotation e f n he hf hn hef hne hnf)
      su2ActualSphereArea su2ActualSphereArea :=
  ⟨su2FrameSphereRotationMeasurable e f n he hf hn hef hne hnf,
    su2ActualSphereAreaFrameRotationPreserved e f n he hf hn hef hne hnf hor⟩

theorem actualSU2EndpointRealAxisDichotomy (a : Vec (QIndex 1))
    (ha : OnSphere a) (hne : a≠baseX (by decide : 1≤1))
    (hi : imagCoordinates (getQ1 a)=0) :
    getQ1 a=Q4.neg Q4.one := by
  let q := getQ1 a
  have hi0 : q.i=0 := congrFun hi 0
  have hj0 : q.j=0 := congrFun hi 1
  have hk0 : q.k=0 := congrFun hi 2
  have hq : Q4.sqNorm q=1 := by rw [getQ1Norm];exact ha
  have hr : q.r^2=1 := by simp [Q4.sqNorm,Q4.ip,hi0,hj0,hk0,pow_two] at hq ⊢;linarith
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp (show q.r^2=(1:ℝ)^2 by simpa using hr)) with h|h
  · have he : q=Q4.one := by apply Q4.extCoordinates <;> simp [Q4.one,h,hi0,hj0,hk0]
    exfalso
    apply hne
    apply (Function.LeftInverse.injective putGetQ1)
    rw [getQ1Base]
    exact he
  · change q=Q4.neg Q4.one
    apply Q4.extCoordinates <;> simp [Q4.neg,Q4.one,h,hi0,hj0,hk0]

theorem actualSU2BodyMeanUnderCommonEndpoint (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (a : Vec (QIndex 1))
    (hEnd : ∀ γ, UnitGeodesic 3 F γ → γ 0=baseX (by decide : 1≤1) →
      γ Real.pi=a ∧ ∀ t, 0<t → t≤Real.pi → γ t≠baseX (by decide : 1≤1)) :
    bodyAreaIntegral F=4*Real.pi := by
  obtain ⟨γ,hγ,hγ0,hN0⟩ := actualSU2InitialBodyGeodesic F hAtlas ⟨su2North,su2NorthUnit⟩
  have hae := hEnd γ hγ hγ0
  have ha : OnSphere a := by rw [←hae.1];exact (hγ.2.1 Real.pi).1
  have hane : a≠baseX (by decide : 1≤1) := by rw [←hae.1];exact hae.2 Real.pi Real.pi_pos le_rfl
  by_cases hi : imagCoordinates (getQ1 a)=0
  · have hu := actualSU2AntipodalCaseRigidity F hF hAtlas a hEnd
      (actualSU2EndpointRealAxisDichotomy a ha hane hi)
    rw [actualSU2AffineBodyArea F 1 0]
    · ring
    · intro n hn
      simpa [dot] using hu n hn
  · obtain ⟨n,hn,hlt,hsum,hbounds⟩ :=
      actualSU2NonantipodalExtremalValues F hF hAtlas a hEnd hi
    have hnn : dot (-n) (-n)=1 := by simpa [dot] using hn
    have hcrit := su2BodyExtremalGradientZero F n hn (Or.inr (fun v hv => (hbounds v hv).1))
    have hcrit' := su2BodyExtremalGradientZero F (-n) hnn (Or.inl (fun v hv => (hbounds v hv).2))
    obtain ⟨e,f,he,hf,hef,hne,hnf,hor⟩ := actualSU2OrientedFrameExists n hn
    exact actualSU2BodyMeanFromRotatedArea F hF hAtlas a hEnd e f n he hf hn hef hne hnf hor
      hcrit hcrit' hsum hlt.ne (actualSU2FrameAreaPreserving e f n he hf hn hef hne hnf hor)

theorem actualSU2RigidityFromNormalizedCommonEndpoint (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hN : NormalizedScalar F)
    (a : Vec (QIndex 1))
    (hEnd : ∀ γ, UnitGeodesic 3 F γ → γ 0=baseX (by decide : 1≤1) →
      γ Real.pi=a ∧ ∀ t, 0<t → t≤Real.pi → γ t≠baseX (by decide : 1≤1)) :
    QuaternionicConclusion F :=
  actualSU2TraceAreaMeanConclusion F hF
    (actualSU2BodyMeanUnderCommonEndpoint F hF hN.1.1 a hEnd)
    (actualSU2IntegratedInvariantOrbitLower F hF hN)

end
end HomogeneousRanders
