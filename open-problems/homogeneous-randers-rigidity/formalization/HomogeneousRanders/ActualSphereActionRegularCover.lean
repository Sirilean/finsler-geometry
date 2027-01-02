import HomogeneousRanders.ActualSphereActionRegularLocalInverse
import HomogeneousRanders.SphereCoveringNoReturn

/-! Every tangent-regular smooth sphere map is a true local
homeomorphism by its actual chart inverses. A compact local
homeomorphism onto the simply connected sphere is injective.
The preceding Sard and equivariance steps provide surjectivity
and tangent regularity without assuming either conjugacy
smoothness or a global inverse. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff

theorem actualRegularSphereMap_localHomeomorph {n:ℕ}
    (b:Vec (Fin (n+1))→Vec (Fin (n+1))) (hb:ContDiff ℝ ∞ b)
    (hS:∀ x,OnSphere x→OnSphere (b x))
    (hReg:∀ x:RoundSphereType n,∀ v,Tangent x.val v→fderiv ℝ b x.val v=0→v=0):
    IsLocalHomeomorph (actualSphereMap_subtype b hS):=by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  obtain ⟨s,t,hs,ht,hxs,hxt,e,heSrc,he,hSmooth⟩:=
    actualRegularSphereChartLocalInverse b hb hS x (hReg x)
  let X:=actualStereoPointMap (n:=n) s hs
  let Y:=actualStereoPointMap (n:=n) t ht
  let q:=actualStereoY s x.val
  let B:=actualSphereMap_subtype b hS
  let V:Set (Vec (Fin n)):={u|b (X u).val∈actualStereoDomain t}
  let W:=e.source∩V
  have hV:IsOpen V:=(actualStereoDomainOpen t).preimage (hb.continuous.comp (actualStereoXSmooth s).continuous)
  have hWo:IsOpen W:=e.open_source.inter hV
  have hXq:X q=x:=Subtype.ext (actualStereoRightInverse s hs x.val x.property hxs)
  have hqW:q∈W:=⟨heSrc,by change b (X q).val∈actualStereoDomain t;rw [hXq];exact hxt⟩
  let I:W→e.source:=fun u=>⟨u.val,u.property.1⟩
  have hI:IsOpenEmbedding I:=by
    apply isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    refine ⟨continuous_subtype_val.subtype_mk (fun w : W => w.property.1),fun a d h=>Subtype.ext (congrArg (fun z : e.source => z.val) h),?_⟩
    intro A hA
    obtain ⟨C,hCo,hC⟩:=isOpen_induced_iff.mp hA
    have hEq:I '' A=(Subtype.val :e.source→Vec (Fin n)) ⁻¹' (C∩V):=by
      ext u
      constructor
      · rintro ⟨w,hw,rfl⟩
        rw [←hC] at hw
        exact ⟨hw,w.property.2⟩
      · intro hu
        let w:W:=⟨u.val,u.property,hu.2⟩
        exact ⟨w,by rw [←hC];exact hu.1,Subtype.ext rfl⟩
    rw [hEq]
    exact (hCo.inter hV).preimage continuous_subtype_val
  have hE:IsOpenEmbedding (fun u:W=>e u.val):=e.isOpenEmbedding_restrict.comp hI
  have hBY:(fun u:W=>B (X u.val))=(fun u:W=>Y (e u.val)):=by
    funext u
    apply Subtype.ext
    change b (actualStereoX s u.val)=actualStereoX t (e u.val)
    rw [show e u.val=actualStereoY t (b (actualStereoX s u.val)) from congrFun he u.val]
    exact (actualStereoRightInverse t ht _ (hS _ (actualStereoXUnit s hs _)) u.property.2).symm
  have hBopen:IsOpenEmbedding (fun u:W=>B (X u.val)):=by
    rw [hBY]
    exact (actualStereoPointMap_openEmbedding (n:=n) t ht).comp hE
  let U:=X '' W
  have hUo:IsOpen U:=(actualStereoPointMap_openEmbedding (n:=n) s hs).isOpenMap W hWo
  have hxU:x∈U:=⟨q,hqW,hXq⟩
  refine ⟨U,hUo.mem_nhds hxU,?_⟩
  let R:W→U:=fun u=>⟨X u.val,⟨u.val,u.property,rfl⟩⟩
  have hRcont:Continuous R:=((actualStereoPointMap_openEmbedding (n:=n) s hs).continuous.comp continuous_subtype_val).subtype_mk _
  have hRbij:Function.Bijective R:=by
    constructor
    · intro a d h
      exact Subtype.ext ((actualStereoPointMap_openEmbedding (n:=n) s hs).injective (congrArg Subtype.val h))
    · intro a
      obtain ⟨u,hu,ha⟩:=a.property
      exact ⟨⟨u,hu⟩,Subtype.ext ha⟩
  have hRo:IsOpenMap R:=by
    intro A hA
    have hEq:R '' A=(Subtype.val:U→RoundSphereType n) ⁻¹' (X '' ((Subtype.val:W→Vec (Fin n)) '' A)):=by
      ext z
      constructor
      · rintro ⟨w,hw,rfl⟩
        exact ⟨w.val,⟨w,hw,rfl⟩,rfl⟩
      · rintro ⟨u,⟨w,hw,rfl⟩,heq⟩
        exact ⟨w,hw,Subtype.ext heq⟩
    rw [hEq]
    exact ((actualStereoPointMap_openEmbedding (n:=n) s hs).isOpenMap _
      (hWo.isOpenMap_subtype_val _ hA)).preimage continuous_subtype_val
  let H:W≃ₜU:=(Equiv.ofBijective R hRbij).toHomeomorphOfContinuousOpen hRcont hRo
  have hEq:U.restrict B=(fun u:W=>B (X u.val)) ∘ H.symm:=by
    funext z
    exact congrArg B (congrArg Subtype.val (H.apply_symm_apply z)).symm
  rw [hEq]
  exact hBopen.comp H.symm.isOpenEmbedding

theorem actualRegularSphereMap_bijective {n:ℕ} (hn:1<n)
    (b:Vec (Fin (n+1))→Vec (Fin (n+1))) (hb:ContDiff ℝ ∞ b)
    (hS:∀ x,OnSphere x→OnSphere (b x))
    (hReg:∀ x:RoundSphereType n,∀ v,Tangent x.val v→fderiv ℝ b x.val v=0→v=0)
    (hSurj:Function.Surjective (actualSphereMap_subtype b hS)):
    Function.Bijective (actualSphereMap_subtype b hS):=by
  letI : CompactSpace (RoundSphereType n) := actualCoordinateSphereCompactSpace n
  letI : PathConnectedSpace (RoundSphereType n) := sphereCoordinatePathConnected n (by omega)
  exact ⟨sphereCompactLocalHomeomorphNoReturn (by omega:2≤n) _ (actualRegularSphereMap_localHomeomorph b hb hS hReg),hSurj⟩

end
end HomogeneousRanders
