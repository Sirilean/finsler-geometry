import HomogeneousRanders.ActualSphereActionPrincipalUniformTransport

/-! Actual compact-domain homotopy lifting for the compact
group quotient. A uniform time step and the normalized local
section transport the lift iteratively. Clipping time at the
next step makes every iterate continuous on the whole
domain, eliminating any unproved pasting or bundle lifting
theorem. A stationary base point keeps its starting lift. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology

def actualTimeClip (a t:unitInterval):unitInterval:=
  ⟨min t.val a.val,le_min t.property.1 a.property.1,(min_le_left _ _).trans t.property.2⟩

theorem actualTimeClip_continuous (a:unitInterval):Continuous (actualTimeClip a):=
  (continuous_subtype_val.min continuous_const).subtype_mk _

theorem actualTimeClip_zero (a:unitInterval):actualTimeClip a 0=0:=by
  apply Subtype.ext
  exact min_eq_left a.property.1

theorem actualTimeClip_capZero (t:unitInterval):actualTimeClip 0 t=0:=by
  apply Subtype.ext
  exact min_eq_right t.property.1

theorem actualTimeClip_capOne (t:unitInterval):actualTimeClip 1 t=t:=by
  apply Subtype.ext
  exact min_eq_left t.property.2

theorem actualRealMin_increment (t a b:ℝ) (hab:a≤b):
    0≤min t b-min t a ∧ min t b-min t a≤b-a:=by
  constructor
  · exact sub_nonneg.mpr (min_le_min_left _ hab)
  · by_cases ht:t≤a
    · rw [min_eq_left ht,min_eq_left (ht.trans hab)]
      linarith
    · have hat:a≤t:=le_of_not_ge ht
      rw [min_eq_right hat]
      exact sub_le_sub_right (min_le_right _ _) _

theorem actualTimeClip_increment (a b t:unitInterval) (hab:a.val≤b.val):
    |(actualTimeClip b t).val-(actualTimeClip a t).val|≤b.val-a.val:=by
  have h:=actualRealMin_increment t.val a.val b.val hab
  change |min t.val b.val-min t.val a.val|≤b.val-a.val
  rw [abs_of_nonneg h.1]
  exact h.2

def actualTimeStepCap (ε:ℝ) (hε:0≤ε) (k:ℕ):unitInterval:=
  ⟨min ((k:ℝ)*ε) 1,le_min (mul_nonneg (Nat.cast_nonneg _) hε) zero_le_one,min_le_right _ _⟩

theorem actualTimeStepCap_zero (ε:ℝ) (hε:0≤ε):actualTimeStepCap ε hε 0=0:=by
  apply Subtype.ext
  norm_num [actualTimeStepCap]

theorem actualTimeStepCap_increment (ε:ℝ) (hε:0≤ε) (k:ℕ):
    (actualTimeStepCap ε hε k).val≤(actualTimeStepCap ε hε (k+1)).val∧
    (actualTimeStepCap ε hε (k+1)).val-(actualTimeStepCap ε hε k).val≤ε:=by
  change min ((k:ℝ)*ε) 1≤min (((k+1:ℕ):ℝ)*ε) 1 ∧ _
  have he:((k+1:ℕ):ℝ)*ε=(k:ℝ)*ε+ε:=by push_cast;ring
  rw [he]
  have h:=actualRealMin_increment 1 ((k:ℝ)*ε) ((k:ℝ)*ε+ε) (by linarith)
  constructor
  · simpa only [min_comm] using sub_nonneg.mp h.1
  · simpa only [actualTimeStepCap,he,min_comm,add_sub_cancel_left] using h.2

variable {G X:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [CompactSpace X]

theorem actualQuotientHomotopyLift (D:ActualFiniteMatrixEmbedding G)
    (H:Subgroup G) [CompactSpace H] [T2Space (G⧸H)]
    (F:unitInterval×X→G⧸H) (hF:Continuous F)
    (l:X→G) (hl:Continuous l) (hInit:∀ x,(l x:G⧸H)=F (0,x)):
    ∃ L:unitInterval×X→G,Continuous L ∧
      (∀ p,(L p:G⧸H)=F p) ∧ (∀ x,L (0,x)=l x) ∧
      ∀ x,(∀ t,F (t,x)=F (0,x))→∀ t,L (t,x)=l x:=by
  obtain ⟨S⟩:=actualQuotientLocalSection_identity D H
  obtain ⟨s,hs,hSec,hSec0⟩:=actualQuotientLocalSection_normalized H S
  obtain ⟨δ,hδ,hStep⟩:=actualQuotientUniformTransport_step H S.U S.openU S.memU F hF
  obtain ⟨N,hN⟩:=exists_nat_gt (1/δ)
  have hNpos:(0:ℝ)<N:=lt_trans (by positivity) hN
  let ε:ℝ:=1/(N:ℝ)
  have hε:0<ε:=by positivity
  have hεδ:ε<δ:=by
    dsimp [ε]
    apply (div_lt_iff₀ hNpos).mpr
    have h:= (div_lt_iff₀ hδ).mp hN
    nlinarith
  let a:=actualTimeStepCap ε hε.le
  have h0:a 0=0:=actualTimeStepCap_zero ε hε.le
  have haN:a N=1:=by
    apply Subtype.ext
    change min ((N:ℝ)*(1/(N:ℝ))) 1=1
    rw [one_div,mul_inv_cancel₀ hNpos.ne',min_self]
  let Fk:=fun k:ℕ=>fun p:unitInterval×X=>F (actualTimeClip (a k) p.1,p.2)
  have hFk:∀ k,Continuous (Fk k):=fun k=>hF.comp
    (((actualTimeClip_continuous (a k)).comp continuous_fst).prodMk continuous_snd)
  have hIter:∀ k:ℕ,∃ L:unitInterval×X→G,Continuous L ∧
      (∀ p,(L p:G⧸H)=Fk k p)∧(∀ x,L (0,x)=l x)∧
      ∀ x,(∀ t,F (t,x)=F (0,x))→∀ t,L (t,x)=l x:=by
    intro k
    induction k with
    | zero=>
      refine ⟨fun p=>l p.2,hl.comp continuous_snd,?_,fun _=>rfl,fun _ _ _=>rfl⟩
      intro p
      simpa [Fk,h0,actualTimeClip_capZero] using hInit p.2
    | succ k ih=>
      obtain ⟨L,hLc,hLbase,hL0,hLstat⟩:=ih
      have hainc:=actualTimeStepCap_increment ε hε.le k
      have hNear:∀ p:unitInterval×X,(L p)⁻¹ • Fk (k+1) p∈S.U:=by
        intro p
        apply hStep (actualTimeClip (a k) p.1) (actualTimeClip (a (k+1)) p.1) p.2 (L p)
        · exact hLbase p
        · exact ((actualTimeClip_increment (a k) (a (k+1)) p.1 hainc.1).trans hainc.2).trans_lt hεδ
      obtain ⟨L',hL'c,hL'base,hFormula⟩:=actualQuotientTransport_continuous H S s hs hSec
        L (Fk (k+1)) hLc (hFk (k+1)) hNear
      refine ⟨L',hL'c,hL'base,?_,?_⟩
      · intro x
        rw [hFormula]
        have he:((l x)⁻¹ • Fk (k+1) (0,x))=((1:G):G⧸H):=by
          change (l x)⁻¹ • F (actualTimeClip (a (k+1)) 0,x)=_
          rw [actualTimeClip_zero,←hInit]
          change (((l x)⁻¹*l x:G):G⧸H)=_
          rw [inv_mul_cancel]
        have hy: (⟨(L (0,x))⁻¹ • Fk (k+1) (0,x),hNear (0,x)⟩:S.U)=
            ⟨(1:G),S.memU⟩:=Subtype.ext (by simpa [hL0 x] using he)
        rw [hy,hSec0,mul_one,hL0]
      · intro x hx t
        rw [hFormula]
        have he:((l x)⁻¹ • Fk (k+1) (t,x))=((1:G):G⧸H):=by
          change (l x)⁻¹ • F (actualTimeClip (a (k+1)) t,x)=_
          rw [hx,←hInit]
          change (((l x)⁻¹*l x:G):G⧸H)=_
          rw [inv_mul_cancel]
        have hy: (⟨(L (t,x))⁻¹ • Fk (k+1) (t,x),hNear (t,x)⟩:S.U)=
            ⟨(1:G),S.memU⟩:=Subtype.ext (by simpa [hLstat x hx t] using he)
        rw [hy,hSec0,mul_one,hLstat x hx t]
  obtain ⟨L,hLc,hLbase,hL0,hLstat⟩:=hIter N
  refine ⟨L,hLc,?_,hL0,hLstat⟩
  intro p
  simpa [Fk,haN,actualTimeClip_capOne] using hLbase p

end
end HomogeneousRanders
