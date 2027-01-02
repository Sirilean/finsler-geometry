import HomogeneousRanders.ActualSphereActionPrincipalHomotopyLift
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Direct logarithm transport along a compact-domain homotopy
of nonzero complex numbers. A common time mesh ensures every
ratio lies in the right half-plane. The logarithm increment is
therefore continuous and no winding-number axioms are used. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
variable {X:Type*} [TopologicalSpace X] [CompactSpace X]

theorem actualCStar_uniformStep (F:unitInterval×X→ℂ)
    (hF:Continuous F) (hn:∀ p,F p≠0):
    ∃ δ:ℝ,0<δ∧∀ (a b:unitInterval) (x:X),|b.val-a.val|<δ→
      0<(F (b,x)/F (a,x)).re:=by
  let Z:=unitInterval×(unitInterval×X)
  let old:=fun p:Z=>F (p.1,p.2.2)
  let new:=fun p:Z=>F (p.2.1,p.2.2)
  have ho:Continuous old:=hF.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have hN:Continuous new:=hF.comp ((continuous_fst.comp continuous_snd).prodMk
    (continuous_snd.comp continuous_snd))
  have hRatio:Continuous (fun p:Z=>(new p/old p).re):=
    Complex.continuous_re.comp (hN.div ho (fun p=>hn (p.1,p.2.2)))
  let B:Set Z:={p|(new p/old p).re≤0}
  have hB:IsClosed B:=isClosed_le hRatio continuous_const
  let τ:=fun p:Z=>|p.2.1.val-p.1.val|
  have hτ:Continuous τ:=((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).sub
    (continuous_subtype_val.comp continuous_fst)).abs
  have hPos:∀ p∈B,0<τ p:=by
    intro p hp
    apply lt_of_le_of_ne (abs_nonneg _)
    intro hzero
    have he:p.2.1=p.1:=Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp hzero.symm))
    have hr:new p=old p:=congrArg (fun t:unitInterval=>F (t,p.2.2)) he
    change (new p/old p).re≤0 at hp
    rw [hr,div_self (hn (p.1,p.2.2))] at hp
    norm_num at hp
  by_cases hEmpty:B=∅
  · refine ⟨1,by norm_num,?_⟩
    intro a b x h
    by_contra! hbad
    have hp: (a,b,x)∈B:=hbad
    rw [hEmpty] at hp
    exact hp
  obtain ⟨p,hp,hm⟩:=hB.isCompact.exists_isMinOn
    (Set.nonempty_iff_ne_empty.mpr hEmpty) hτ.continuousOn
  refine ⟨τ p,hPos p hp,?_⟩
  intro a b x h
  by_contra! hbad
  have hb:(a,b,x)∈B:=hbad
  exact (not_lt_of_ge (hm hb)) h

theorem actualCStar_logHomotopyLift (F:unitInterval×X→ℂ)
    (hF:Continuous F) (hn:∀ p,F p≠0)
    (l:X→ℂ) (hl:Continuous l) (hInit:∀ x,Complex.exp (l x)=F (0,x)):
    ∃ L:unitInterval×X→ℂ,Continuous L∧
      (∀ p,Complex.exp (L p)=F p)∧(∀ x,L (0,x)=l x)∧
      ∀ x,(∀ t,F (t,x)=F (0,x))→∀ t,L (t,x)=l x:=by
  obtain ⟨δ,hδ,hStep⟩:=actualCStar_uniformStep F hF hn
  obtain ⟨N,hN⟩:=exists_nat_gt (1/δ)
  have hnpos:(0:ℝ)<N:=lt_trans (by positivity) hN
  let ε:ℝ:=1/(N:ℝ)
  have hε:0<ε:=by positivity
  have hεδ:ε<δ:=by
    dsimp [ε]
    apply (div_lt_iff₀ hnpos).mpr
    have h:=(div_lt_iff₀ hδ).mp hN
    nlinarith
  let a:=actualTimeStepCap ε hε.le
  have h0:a 0=0:=actualTimeStepCap_zero ε hε.le
  have haN:a N=1:=by
    apply Subtype.ext
    change min ((N:ℝ)*(1/(N:ℝ))) 1=1
    rw [one_div,mul_inv_cancel₀ hnpos.ne',min_self]
  let Fk:=fun k:ℕ=>fun p:unitInterval×X=>F (actualTimeClip (a k) p.1,p.2)
  have hFk:∀ k,Continuous (Fk k):=fun k=>hF.comp
    (((actualTimeClip_continuous (a k)).comp continuous_fst).prodMk continuous_snd)
  have hNk:∀ k p,Fk k p≠0:=fun k p=>hn _
  have hi:∀ k:ℕ,∃ L:unitInterval×X→ℂ,Continuous L∧
      (∀ p,Complex.exp (L p)=Fk k p)∧(∀ x,L (0,x)=l x)∧
      ∀ x,(∀ t,F (t,x)=F (0,x))→∀ t,L (t,x)=l x:=by
    intro k
    induction k with
    | zero=>
      refine ⟨fun p=>l p.2,hl.comp continuous_snd,?_,fun _=>rfl,fun _ _ _=>rfl⟩
      intro p
      simpa [Fk,h0,actualTimeClip_capZero] using hInit p.2
    | succ k ih=>
      obtain ⟨L,hLc,hLE,hL0,hLstat⟩:=ih
      let r:=fun p:unitInterval×X=>Fk (k+1) p/Fk k p
      have hrc:Continuous r:=(hFk (k+1)).div (hFk k) (hNk k)
      have hr:∀ p,0<(r p).re:=by
        intro p
        apply hStep (actualTimeClip (a k) p.1) (actualTimeClip (a (k+1)) p.1) p.2
        have hinc:=actualTimeStepCap_increment ε hε.le k
        exact ((actualTimeClip_increment (a k) (a (k+1)) p.1 hinc.1).trans hinc.2).trans_lt hεδ
      let L':=fun p=>L p+Complex.log (r p)
      have hLog:Continuous (Complex.log∘r):=
        Continuous.clog hrc (fun p=>Complex.mem_slitPlane_iff.mpr (Or.inl (hr p)))
      refine ⟨L',hLc.add hLog,?_,?_,?_⟩
      · intro p
        change Complex.exp (L p+Complex.log (r p))=Fk (k+1) p
        rw [Complex.exp_add,hLE,Complex.exp_log (div_ne_zero (hNk (k+1) p) (hNk k p))]
        change Fk k p*(Fk (k+1) p/Fk k p)=Fk (k+1) p
        field_simp [hNk k p]
      · intro x
        have he:r (0,x)=1:=by
          change F (actualTimeClip (a (k+1)) 0,x)/F (actualTimeClip (a k) 0,x)=1
          rw [actualTimeClip_zero,actualTimeClip_zero,div_self (hn _)]
        simp [L',he,hL0]
      · intro x hx t
        have he:r (t,x)=1:=by
          change F (actualTimeClip (a (k+1)) t,x)/F (actualTimeClip (a k) t,x)=1
          rw [hx (actualTimeClip (a (k+1)) t),hx (actualTimeClip (a k) t),div_self (hn _)]
        simp [L',he,hLstat x hx t]
  obtain ⟨L,hLc,hLE,hL0,hLstat⟩:=hi N
  refine ⟨L,hLc,?_,hL0,hLstat⟩
  intro p
  simpa [Fk,haN,actualTimeClip_capOne] using hLE p

end
end HomogeneousRanders
