import HomogeneousRanders.ActualSphereActionGeodesicJet

/-! Global one-jet uniqueness of genuine sphere Finsler
isometries. The exponential neighborhood, isometry covariance
and tangent differentiation prove openness of the fixed-jet
locus; smoothness makes it closed; the actual sphere is
connected. No Lie group theorem is assumed. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology Set

theorem actualSphereIsometryDerivativeFromLocalFixed {ι:Type*} [Fintype ι]
    (D:SphereDiffeomorphism ι) (x:ActualSpherePoints ι)
    (V:Set (ActualSpherePoints ι)) (hV:IsOpen V) (hxV:x∈V)
    (h:∀ z∈V,D.f z.val=z.val)
    (v:Vec ι) (hv:Tangent x.val v):
    fderiv ℝ D.f x.val v=v:=by
  let γ:=actualNavigationTangentCurve x.val v
  obtain ⟨hγ0,hγd,hγ⟩:=actualNavigationTangentCurveSpec x.val v x.property hv
  let δ:ℝ→ActualSpherePoints ι:=fun t=>⟨γ t,hγ t⟩
  have hδ0:δ 0=x:=Subtype.ext hγ0
  have hδc:ContinuousAt δ 0:=tendsto_subtype_rng.mpr hγd.continuousAt
  have hnear:∀ᶠ t in nhds (0:ℝ),δ t∈V:=by
    apply hδc.eventually
    rw [hδ0]
    exact hV.mem_nhds hxV
  have he:(fun t=>D.f (γ t))=ᶠ[nhds (0:ℝ)]γ:=by
    filter_upwards [hnear] with t ht
    exact h (δ t) ht
  have hD:= (D.smoothF.differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hγd
  rw [show γ 0=x.val from hγ0] at hD
  exact hD.unique (hγd.congr_of_eventuallyEq he)

theorem actualSphereIsometryLocalJetFixed {n:ℕ} (hn:1<n)
    (F:SphereMetric (Fin (n+1))) (hAtlas:HasAtlas (ι:=Fin (n+1)) n)
    (P:ActualUnitFlowFamily F hAtlas)
    (D:SphereDiffeomorphism (Fin (n+1))) (hD:MetricIsometry F D)
    (x:RoundSphereType n) (hDx:D.f x.val=x.val)
    (hjet:∀ v,Tangent x.val v→fderiv ℝ D.f x.val v=v):
    ∃ V:Set (RoundSphereType n),IsOpen V ∧ x∈V ∧
      ∀ y∈V,D.f y.val=y.val:=by
  obtain ⟨ε,hε,hE⟩:=actualBoundaryZeroExponentialOpen hn F hAtlas x.val x.property 1 (by norm_num)
    P.A P.smoothA P.compactA P.registerA P.flow P.initial P.solution P.unitInvariant
  let U:Set (collapseTangentSubmodule x.val):={v|F.F x.val v.val<ε}
  let E:=U.restrict (actualRadialExp P x.val x.property)
  have hOpen:IsOpenEmbedding E:=hE
  let V:=Set.range E
  have hV:IsOpen V:=hOpen.isOpen_range
  have h0:((0:collapseTangentSubmodule x.val))∈U:=by
    change F.F x.val 0<ε
    rwa [F.zero x.val x.property]
  have hxV:x∈V:=by
    refine ⟨⟨0,h0⟩,?_⟩
    change actualRadialExp P x.val x.property 0=x
    unfold actualRadialExp
    exact actualBoundaryRadialFlowEndpointZero F x.val x.property 1 P.flow P.unitInvariant 0 rfl
  refine ⟨V,hV,hxV,?_⟩
  rintro y ⟨v,rfl⟩
  have h:=actualSphereIsometryRadialExp P D hD x.val x.property v.val
  have he (z : Vec (Fin (n+1))) (hz : OnSphere z) (w : collapseTangentSubmodule z)
      (e : z=x.val) (ew : w.val=v.val.val) :
      (actualRadialExp P z hz w).val=(actualRadialExp P x.val x.property v.val).val := by
    subst z
    rw [show w=v.val from Subtype.ext ew]
  exact h.trans (he _ _ _ hDx (hjet v.val.val v.val.property))

theorem actualSphereIsometryIdentityFromJet {n:ℕ} (hn:1<n)
    (F:SphereMetric (Fin (n+1))) (hAtlas:HasAtlas (ι:=Fin (n+1)) n)
    (D:SphereDiffeomorphism (Fin (n+1))) (hD:MetricIsometry F D)
    (x:RoundSphereType n) (hDx:D.f x.val=x.val)
    (hjet:∀ v,Tangent x.val v→fderiv ℝ D.f x.val v=v):
    ∀ y:RoundSphereType n,D.f y.val=y.val:=by
  letI:=sphereCoordinatePathConnected n (by omega)
  let P:=actualUnitFlowFamily F hAtlas
  let T:=fun (y:RoundSphereType n) (v:Vec (Fin (n+1)))=>v-dot y.val v • y.val
  have hT:∀ y v,Tangent y.val (T y v):=by
    intro y v
    change dot y.val (v-dot y.val v • y.val)=0
    rw [dotSubRight,dotSmulRight,show dot y.val y.val=1 from y.property]
    ring
  have hTI:∀ y v,Tangent y.val v→T y v=v:=by
    intro y v hv
    simp [T,show dot y.val v=0 from hv]
  let S:Set (RoundSphereType n):={y|D.f y.val=y.val ∧
    ∀ v:Vec (Fin (n+1)),fderiv ℝ D.f y.val (T y v)=T y v}
  have hSc:IsClosed S:=by
    have he:S={y|D.f y.val=y.val}∩⋂ v:Vec (Fin (n+1)),{y|fderiv ℝ D.f y.val (T y v)=T y v}:=by
      ext y;rw [Set.mem_inter_iff,Set.mem_iInter];rfl
    rw [he]
    apply IsClosed.inter (isClosed_eq (D.smoothF.continuous.comp continuous_subtype_val) continuous_subtype_val)
    apply isClosed_iInter
    intro v
    have hTc:Continuous fun y:RoundSphereType n=>T y v:=by
      have hy : Continuous fun y : RoundSphereType n => y.val := continuous_subtype_val
      have hd : Continuous fun y : RoundSphereType n => dot y.val v := by
        unfold dot
        exact continuous_finset_sum _ (fun k _ => ((continuous_apply k).comp hy).mul continuous_const)
      exact continuous_const.sub (hd.smul hy)
    have hDc:Continuous fun y:RoundSphereType n=>fderiv ℝ D.f y.val:=
      (D.smoothF.continuous_fderiv (by simp)).comp continuous_subtype_val
    exact isClosed_eq (hDc.clm_apply hTc) hTc
  have hSo:IsOpen S:=by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    have hJy:∀ v,Tangent y.val v→fderiv ℝ D.f y.val v=v:=by
      intro v hv
      have h:=hy.2 v
      rwa [hTI y v hv] at h
    obtain ⟨V,hV,hyV,hfix⟩:=actualSphereIsometryLocalJetFixed hn F hAtlas P D hD y hy.1 hJy
    apply mem_of_superset (hV.mem_nhds hyV)
    intro z hz
    exact ⟨hfix z hz,fun v=>actualSphereIsometryDerivativeFromLocalFixed D z V hV hz hfix (T z v) (hT z v)⟩
  have hxS:x∈S:=⟨hDx,fun v=>hjet _ (hT x v)⟩
  have hSu:S=univ:=IsClopen.eq_univ ⟨hSc,hSo⟩ ⟨x,hxS⟩
  intro y
  have hy:y∈S:=by rw [hSu];exact mem_univ _
  exact hy.1

end
end HomogeneousRanders
