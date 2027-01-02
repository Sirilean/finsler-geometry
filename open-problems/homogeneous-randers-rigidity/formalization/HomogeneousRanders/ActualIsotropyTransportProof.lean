import HomogeneousRanders.ActualAmbientJacobiGram

/-! Registration of the original mixed isotropy Jacobi transport
goal. The conserved normal moment, common scalar Gram and initial
Killing Gram were all obtained from actual geometry. This is not
the global geodesic existence theorem. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology

theorem actualMixedMomentFromDecomposition {k : ℕ}
    (x p e : Vec (QIndex k)) (v : Q4) (hx : OnSphere x)
    (hxe : qHerm (fromReal x) (fromReal e)=Q4.zero)
    (hp : p=rightAct x v+Real.sqrt (1-Q4.sqNorm v) • e) :
    qHerm (fromReal x) (fromReal p)=v := by
  rw [hp,qHermAddRealRight,qHermRightActionActual,qHermScaleRealRight,
    qHermUnitFromSphere x hx,hxe]
  apply Q4.extCoordinates <;> simp [Q4.mul,Q4.one,Q4.zero,Q4.add,Q4.scale]

theorem actualIsotropyJacobiTransport : ActualIsotropyJacobiTransportGoal := by
  intro k hk F hF hflag γ x p e y v hγ hx hp hpp hxe he hy hv hvq hdecomp hγ0 hγd
  let n := 4*k-1
  have hn : 2≤n := by omega
  have hzero : qHerm (fromReal e) (fromReal (γ 0))=Q4.zero := by
    rw [hγ0,←qHermConj,hxe,Q4.conjZero]
  have hpn : p≠0 := by intro h; rw [h] at hpp; simp [dot] at hpp
  have hpv := actualMixedMomentFromDecomposition x p e v hx hxe hdecomp
  have hvm : dot (momentCoordinates x p) (momentCoordinates x p)<1 := by
    unfold momentCoordinates
    rw [hpv,imagCoordinatesNorm v hv]
    exact hvq
  let H := support F.F x p
  have hH : 0<H := supportPositiveAtTangent F x p hx hp hpn (supportSetsBounded F x p hx hp hpn p)
  obtain ⟨C,q,hq,hX⟩ := hflag.1 (γ 0) (hγ.2.1 0).1
  have hct : γ 0∈C.X '' C.U := ⟨q,hq,hX⟩
  obtain ⟨s,δ,hδ,_,hgram⟩ := actualLocalAllAmbientJacobiGram F C hn γ hγ hflag hct
  let c := phiC hk F (momentCoordinates x p)
  have hfield : ∀ ξ, Q4.Imaginary ξ →
      NormalJacobi n F γ (fun r => qIsotropyField (fromReal e) ξ (γ r)) :=
    fun ξ hξ => actualNormalJacobiIsotropy F hF n hflag.1 (fromReal e) he ξ hξ γ hγ hzero
  have hJ0 : ∀ ξ, qIsotropyField (fromReal e) ξ (γ 0)=0 :=
    fun ξ => qIsotropyVanishing (fromReal e) (γ 0) ξ hzero
  have hJd : ∀ ξ, deriv (fun r => qIsotropyField (fromReal e) ξ (γ r)) 0=
      qIsotropyField (fromReal e) ξ y := by
    intro ξ
    have hd := (hγ.1.differentiable (by simp) 0).hasDerivAt
    rw [hγd] at hd
    exact (actualIsotropyFieldDerivative (fromReal e) ξ γ y hd).deriv
  filter_upwards [self_mem_nhdsWithin,
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds hδ)] with t ht htd
  constructor
  · intro ξ hξ
    exact actualIsotropyNormalMomentum F hF n hflag.1 (fromReal e) he γ hγ hzero ξ hξ t
  · refine ⟨s t^2*(c*(1-Q4.sqNorm v)/H),?_⟩
    intro ξ η hξ hη
    have hg := hgram (fun r => qIsotropyField (fromReal e) ξ (γ r))
      (fun r => qIsotropyField (fromReal e) η (γ r))
      (hfield ξ hξ) (hfield η hη) (hJ0 ξ) (hJ0 η) t ⟨ht,htd⟩
    rw [hγ0,hγd,hJd ξ,hJd η] at hg
    have hinit := actualMixedInitialKillingGram hk F hF x p e y v hx hp hpp hxe he hy
      hvm hvq hdecomp ξ η hξ hη
    change H*fibreHessian F.F x y (qIsotropyField (fromReal e) ξ y)
      (qIsotropyField (fromReal e) η y)=c*(1-Q4.sqNorm v)*Q4.ip ξ η at hinit
    have hinit' : fibreHessian F.F x y (qIsotropyField (fromReal e) ξ y)
        (qIsotropyField (fromReal e) η y)=
        (c*(1-Q4.sqNorm v)/H)*Q4.ip ξ η := by
      calc
        _=(H*fibreHessian F.F x y (qIsotropyField (fromReal e) ξ y)
          (qIsotropyField (fromReal e) η y))/H := by field_simp [ne_of_gt hH]
        _=_ := by rw [hinit]; ring
    rw [hg,hinit']
    ring

end
end HomogeneousRanders
