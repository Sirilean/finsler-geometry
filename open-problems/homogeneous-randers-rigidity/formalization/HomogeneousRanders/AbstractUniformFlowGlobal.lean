import HomogeneousRanders.AbstractHomogeneousUniformFlow

/-! A short-time autonomous local flow with a uniform positive
interval extends to all real times by subdivisions. Closed
form choices of subdivisions cannot alter the flow, since any
two subdivisions have a common multiplicative refinement.
This removes the completeness premise from the homogeneous
common-local-time argument. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Function Set
variable {S : Type*}

def abstractFlowIterate (f : S→S) : ℕ→S→S
  | 0,x => x
  | k+1,x => f (abstractFlowIterate f k x)

theorem abstractFlowIterateAdd (f : S→S) (a b : ℕ) (x : S) :
    abstractFlowIterate f (a+b) x=
      abstractFlowIterate f a (abstractFlowIterate f b x) := by
  induction a with
  | zero => simp [abstractFlowIterate]
  | succ a ih =>
    rw [Nat.succ_add,abstractFlowIterate,ih,abstractFlowIterate]

theorem abstractFlowIterateMul (f : S→S) (a b : ℕ) (x : S) :
    abstractFlowIterate f (a*b) x=
      abstractFlowIterate (abstractFlowIterate f b) a x := by
  induction a with
  | zero => simp [abstractFlowIterate]
  | succ a ih =>
    rw [Nat.succ_mul,Nat.add_comm,abstractFlowIterateAdd,ih,abstractFlowIterate]

theorem abstractFlowIterateCommutes (f g : S→S)
    (h : ∀ x,f (g x)=g (f x)) (k : ℕ) (x : S) :
    abstractFlowIterate f k (g x)=g (abstractFlowIterate f k x) := by
  induction k with
  | zero=>rfl
  | succ k ih=>simp only [abstractFlowIterate,ih,h]

theorem abstractFlowIterateComposition (f g : S→S)
    (h : ∀ x,f (g x)=g (f x)) (k : ℕ) (x : S) :
    abstractFlowIterate (f ∘ g) k x=
      abstractFlowIterate f k (abstractFlowIterate g k x) := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [abstractFlowIterate,ih]
    change f (g (abstractFlowIterate f k (abstractFlowIterate g k x)))=_
    rw [←abstractFlowIterateCommutes f g h k,abstractFlowIterate,abstractFlowIterate]

variable (P : ActualUniformLocalFlow S)

/-- On a genuinely short segment, the exact subdivision iteration is
the original local solution. -/
theorem abstractUniformFlowShortIterate (d : ℝ) (k : ℕ) (x : S)
    (hd : |d|<P.ε) (hk : |(k:ℝ)*d|<P.ε) :
    abstractFlowIterate (P.flow d) k x=P.flow ((k:ℝ)*d) x := by
  induction k with
  | zero=>simp [abstractFlowIterate,P.zero]
  | succ k ih=>
    have hmul : |(k:ℝ)*d|≤|((k+1:ℕ):ℝ)*d| := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤k),
        abs_of_nonneg (by positivity : (0:ℝ)≤((k+1:ℕ):ℝ))]
      gcongr
      exact_mod_cast Nat.le_succ k
    have hk' := hmul.trans_lt hk
    rw [abstractFlowIterate,ih hk']
    have he : ((k+1:ℕ):ℝ)*d=d+(k:ℝ)*d := by push_cast;ring
    rw [he]
    exact (P.additive d ((k:ℝ)*d) x hd hk' (he ▸ hk)).symm

theorem abstractUniformFlowSubdivisionRefine (t : ℝ) (a b : ℕ)
    (ha : 0<a) (hb : 0<b) (hshort : |t/(a:ℝ)|<P.ε) (x : S) :
    abstractFlowIterate (P.flow (t/((a*b:ℕ):ℝ))) (a*b) x=
      abstractFlowIterate (P.flow (t/(a:ℝ))) a x := by
  have haR : (a:ℝ)≠0 := by exact_mod_cast ha.ne'
  have hbR : (b:ℝ)≠0 := by exact_mod_cast hb.ne'
  have hmul : (b:ℝ)*(t/((a*b:ℕ):ℝ))=t/(a:ℝ) := by
    push_cast
    field_simp [haR,hbR]
  have hsmall : |t/((a*b:ℕ):ℝ)|<P.ε := by
    have hle : |t/((a*b:ℕ):ℝ)|≤|(b:ℝ)*(t/((a*b:ℕ):ℝ))| := by
      rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤b)]
      have hb1 : (1:ℝ)≤b := by exact_mod_cast hb
      nlinarith [abs_nonneg (t/((a*b:ℕ):ℝ))]
    exact hle.trans_lt (hmul.symm ▸ hshort)
  have he : abstractFlowIterate (P.flow (t/((a*b:ℕ):ℝ))) b=P.flow (t/(a:ℝ)) := by
    funext y
    rw [abstractUniformFlowShortIterate P _ b y hsmall (hmul.symm ▸ hshort),hmul]
  rw [abstractFlowIterateMul,he]

theorem abstractUniformFlowSubdivisionIndependent (t : ℝ) (a b : ℕ)
    (ha : 0<a) (hb : 0<b)
    (hA : |t/(a:ℝ)|<P.ε) (hB : |t/(b:ℝ)|<P.ε) (x : S) :
    abstractFlowIterate (P.flow (t/(a:ℝ))) a x=
      abstractFlowIterate (P.flow (t/(b:ℝ))) b x := by
  rw [←abstractUniformFlowSubdivisionRefine P t a b ha hb hA x,
    ←abstractUniformFlowSubdivisionRefine P t b a hb ha hB x,Nat.mul_comm a b]

theorem abstractUniformFlowSubdivisionExists (t : ℝ) :
    ∃ k : ℕ,0<k ∧ |t/(k:ℝ)|<P.ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (|t|/P.ε+1)
  have hk0 : 0<k := by
    have hpos : 0<(|t|/P.ε+1) := by have hp := P.positive; positivity
    exact_mod_cast hpos.trans hk
  refine ⟨k,hk0,?_⟩
  rw [abs_div,abs_of_nonneg (by positivity : (0:ℝ)≤k)]
  apply (div_lt_iff₀ (by exact_mod_cast hk0)).mpr
  have h := (div_lt_iff₀ P.positive).mp (show |t|/P.ε<(k:ℝ) by linarith)
  linarith

def abstractUniformGlobalFlow (t : ℝ) (x : S) : S :=
  let k := Classical.choose (abstractUniformFlowSubdivisionExists P t)
  abstractFlowIterate (P.flow (t/(k:ℝ))) k x

theorem abstractUniformGlobalFlowVia (t : ℝ) (k : ℕ) (hk : 0<k)
    (hshort : |t/(k:ℝ)|<P.ε) (x : S) :
    abstractUniformGlobalFlow P t x=abstractFlowIterate (P.flow (t/(k:ℝ))) k x := by
  unfold abstractUniformGlobalFlow
  exact abstractUniformFlowSubdivisionIndependent P t _ k
    (Classical.choose_spec (abstractUniformFlowSubdivisionExists P t)).1 hk
    (Classical.choose_spec (abstractUniformFlowSubdivisionExists P t)).2 hshort x

theorem abstractUniformGlobalFlowShort (t : ℝ) (ht : |t|<P.ε) (x : S) :
    abstractUniformGlobalFlow P t x=P.flow t x := by
  rw [abstractUniformGlobalFlowVia P t 1 (by omega) (by simpa using ht)]
  simp [abstractFlowIterate]

theorem abstractUniformGlobalFlowZero (x : S) : abstractUniformGlobalFlow P 0 x=x := by
  rw [abstractUniformGlobalFlowShort P 0 (by simp [P.positive]),P.zero]

theorem abstractUniformGlobalFlowAdd (s t : ℝ) (x : S) :
    abstractUniformGlobalFlow P (s+t) x=
      abstractUniformGlobalFlow P s (abstractUniformGlobalFlow P t x) := by
  obtain ⟨k,hk,hK⟩ := abstractUniformFlowSubdivisionExists P (|s|+|t|)
  have hkR : 0<(k:ℝ) := by exact_mod_cast hk
  have hK' : (|s|+|t|)/(k:ℝ)<P.ε := by
    rwa [abs_div,abs_of_nonneg (by positivity : 0≤|s|+|t|),abs_of_pos hkR] at hK
  have hs : |s/(k:ℝ)|<P.ε := by
    rw [abs_div,abs_of_pos hkR]
    exact (div_le_div_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg t)) hkR.le).trans_lt hK'
  have ht : |t/(k:ℝ)|<P.ε := by
    rw [abs_div,abs_of_pos hkR]
    exact (div_le_div_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg s)) hkR.le).trans_lt hK'
  have hst : |(s+t)/(k:ℝ)|<P.ε := by
    rw [abs_div,abs_of_pos hkR]
    exact (div_le_div_of_nonneg_right (abs_add_le _ _) hkR.le).trans_lt hK'
  rw [abstractUniformGlobalFlowVia P (s+t) k hk hst,
    abstractUniformGlobalFlowVia P s k hk hs,
    abstractUniformGlobalFlowVia P t k hk ht]
  have he : (s+t)/(k:ℝ)=s/(k:ℝ)+t/(k:ℝ) := add_div _ _ _
  have hlocal : P.flow ((s+t)/(k:ℝ))=P.flow (s/(k:ℝ)) ∘ P.flow (t/(k:ℝ)) := by
    funext y
    rw [he]
    exact P.additive _ _ y hs ht (he ▸ hst)
  have hcomm : ∀ y,P.flow (s/(k:ℝ)) (P.flow (t/(k:ℝ)) y)=
      P.flow (t/(k:ℝ)) (P.flow (s/(k:ℝ)) y) := by
    intro y
    rw [←P.additive _ _ y hs ht (he ▸ hst),
      ←P.additive _ _ y ht hs (by rw [add_comm];exact he ▸ hst),add_comm]
  rw [hlocal,abstractFlowIterateComposition _ _ hcomm]

end
end HomogeneousRanders
