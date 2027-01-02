import HomogeneousRanders.ActualSphereActionFiniteHilbertUnits

/-! Compact-group point separation by actual finite-dimensional
orthogonal representations, constructed from the regular Haar
Hilbert representation and covariance eigenspaces. The finite
intersection of kernels then gives a faithful finite-product
closed orthogonal embedding for compact NSS groups. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology

variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

structure ActualHaarSeparatingDatum (μ:Measure G) [μ.IsMulLeftInvariant] (a:G) where
  T:HaarRealL2 μ→L[ℝ]HaarRealL2 μ
  «λ»:ℝ
  «λpos»:0<«λ»
  compactT:IsCompactOperator T
  comm:∀ g x,T (actualRegularHilbertRepresentation μ g x)=actualRegularHilbertRepresentation μ g (T x)
  v:HaarRealL2 μ
  hv:v∈actualCompactEigenSubspace T «λ»
  sep:actualRegularHilbertRepresentation μ a v≠v

theorem actualHaarSeparatingDatum_exists (μ:Measure G) [μ.IsMulLeftInvariant]
    [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ] [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ]
    (a:G) (ha:a≠1):Nonempty (ActualHaarSeparatingDatum μ a):=by
  obtain ⟨w,hw⟩:=actualRegularHilbertRepresentation_separates μ a ha
  obtain ⟨T,«λ»,«hλ»,hT,hComm,v,hv,hSep⟩:=actualHaarCovariance_separatingEigen μ
    (actualRegularHilbertRepresentation μ) (actualRegularHilbertRepresentation_orbitContinuous μ) a w hw
  exact ⟨⟨T,«λ»,«hλ»,hT,hComm,v,hv,hSep⟩⟩

def actualHaarSeparatingDatum_choose (μ:Measure G) [μ.IsMulLeftInvariant]
    [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ] [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ]
    (a:{g:G//g≠1}):ActualHaarSeparatingDatum μ a.val:=
  Classical.choice (actualHaarSeparatingDatum_exists μ a.val a.property)

abbrev actualHaarSeparatingSpace (μ:Measure G) [μ.IsMulLeftInvariant]
    (a:G) (D:ActualHaarSeparatingDatum μ a):=
  actualCompactEigenSubspace D.T D.«λ»

theorem actualHaarSeparatingSpace_finite (μ:Measure G) [μ.IsMulLeftInvariant]
    (a:G) (D:ActualHaarSeparatingDatum μ a):
    FiniteDimensional ℝ (actualHaarSeparatingSpace μ a D):=
  actualCompactEigenSubspace_finite D.T D.compactT D.«λ» D.«λpos».ne'

def actualHaarSeparatingUnits (μ:Measure G) [μ.IsMulLeftInvariant]
    (a:G) (D:ActualHaarSeparatingDatum μ a):
    G→*((actualHaarSeparatingSpace μ a D)→L[ℝ](actualHaarSeparatingSpace μ a D))ˣ:=
  actualHilbertIsometryUnits (actualCompactEigenRepresentation (actualRegularHilbertRepresentation μ) D.T D.comm D.«λ»)

theorem actualHaarSeparatingUnits_continuous (μ:Measure G) [μ.IsMulLeftInvariant]
    [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ]
    (a:G) (D:ActualHaarSeparatingDatum μ a):
    Continuous (actualHaarSeparatingUnits μ a D):=
  actualCompactEigenUnits_continuous (actualRegularHilbertRepresentation μ)
    (actualRegularHilbertRepresentation_orbitContinuous μ) D.T D.comm D.«λ» D.«λpos».ne' D.compactT

theorem actualHaarSeparatingUnits_ne_one (μ:Measure G) [μ.IsMulLeftInvariant]
    (a:G) (D:ActualHaarSeparatingDatum μ a):
    actualHaarSeparatingUnits μ a D a≠1:=by
  intro h
  have h:=congrArg (fun u:((actualHaarSeparatingSpace μ a D)→L[ℝ](actualHaarSeparatingSpace μ a D))ˣ=>
    (u.val ⟨D.v,D.hv⟩).val) h
  exact D.sep h

theorem actualCompactNSS_Haar_finiteClosedEmbedding (μ:Measure G) [μ.IsMulLeftInvariant]
    [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ] [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ]
    (U:Set G) (hU:IsOpen U) (h1:(1:G)∈U)
    (hNSS:∀ H:Subgroup G,(H:Set G)⊆U→H=⊥):
    let I:={a:G//a≠1}
    let V:=fun a:I=>actualHaarSeparatingSpace μ a.val (actualHaarSeparatingDatum_choose μ a)
    ∃ J:Finset I,∃ φ:G→*(∀ i:J,((V i.val)→L[ℝ](V i.val))ˣ),IsClosedEmbedding φ:=by
  let I:={a:G//a≠1}
  let D:=actualHaarSeparatingDatum_choose μ
  let V:=fun a:I=>actualHaarSeparatingSpace μ a.val (D a)
  let R:=fun a:I=>((V a)→L[ℝ](V a))ˣ
  let ρ:=fun a:I=>actualHaarSeparatingUnits μ a.val (D a)
  exact actualCompactNSS_finiteRepresentations_closedEmbedding R ρ
    (fun a=>actualHaarSeparatingUnits_continuous μ a.val (D a))
    (fun a ha=>⟨⟨a,ha⟩,actualHaarSeparatingUnits_ne_one μ a (D ⟨a,ha⟩)⟩) U hU h1 hNSS

end
end HomogeneousRanders
