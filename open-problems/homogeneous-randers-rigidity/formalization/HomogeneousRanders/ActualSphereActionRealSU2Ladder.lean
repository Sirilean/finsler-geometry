import HomogeneousRanders.ActualSphereActionTwoQuaternionTransitivity

/-! Real paired-vector form of the compact su(2) raising and
lowering calculation. This avoids any assumed complexification
or highest-weight classification. A pair (u,v) of weight μ
satisfies Au=μv, Av=-μu. The literal three bracket relations
shift its weight by ±λ and give the exact ladder commutator. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology

variable {V:Type*} [AddCommGroup V] [Module ℝ V]

def actualRealWeight (A:V→ₗ[ℝ]V) (μ:ℝ) (p:V×V):Prop:=
  A p.1=μ • p.2 ∧ A p.2=(-μ) • p.1

def actualRealRaise (P Q:V→ₗ[ℝ]V):V×V→ₗ[ℝ]V×V where
  toFun p:=(P p.1-Q p.2,P p.2+Q p.1)
  map_add' a b:=by
    apply Prod.ext <;> simp [map_add] <;> abel
  map_smul' r a:=by
    apply Prod.ext <;> simp [map_smul,smul_sub,smul_add]

def actualRealLower (P Q:V→ₗ[ℝ]V):V×V→ₗ[ℝ]V×V where
  toFun p:=(P p.1+Q p.2,P p.2-Q p.1)
  map_add' a b:=by
    apply Prod.ext <;> simp [map_add] <;> abel
  map_smul' r a:=by
    apply Prod.ext <;> simp [map_smul,smul_sub,smul_add]

structure ActualRealSU2Triple (A P Q:V→ₗ[ℝ]V) («λ»:ℝ):Prop where
  AP:∀ x,A (P x)=P (A x)+«λ» • Q x
  AQ:∀ x,A (Q x)=Q (A x)-«λ» • P x
  PQ:∀ x,P (Q x)=Q (P x)+«λ» • A x

theorem actualRealLower_weight {A P Q:V→ₗ[ℝ]V} {«λ» μ:ℝ}
    (h:ActualRealSU2Triple A P Q «λ») (p:V×V) (hp:actualRealWeight A μ p):
    actualRealWeight A (μ-«λ») (actualRealLower P Q p):=by
  rcases hp with ⟨h1,h2⟩
  constructor
  · change A (P p.1+Q p.2)=(μ-«λ») • (P p.2-Q p.1)
    rw [map_add,h.AP,h.AQ,h1,h2]
    simp only [map_neg,map_smul,smul_sub,sub_smul,neg_smul]
    abel
  · change A (P p.2-Q p.1)=(-(μ-«λ»)) • (P p.1+Q p.2)
    rw [map_sub,h.AP,h.AQ,h1,h2]
    simp only [map_neg,map_smul,smul_add,neg_smul,sub_smul,neg_sub]
    abel

theorem actualRealRaise_weight {A P Q:V→ₗ[ℝ]V} {«λ» μ:ℝ}
    (h:ActualRealSU2Triple A P Q «λ») (p:V×V) (hp:actualRealWeight A μ p):
    actualRealWeight A (μ+«λ») (actualRealRaise P Q p):=by
  rcases hp with ⟨h1,h2⟩
  constructor
  · change A (P p.1-Q p.2)=(μ+«λ») • (P p.2+Q p.1)
    rw [map_sub,h.AP,h.AQ,h1,h2]
    simp only [map_neg,map_smul,smul_add,add_smul,neg_smul]
    abel
  · change A (P p.2+Q p.1)=(-(μ+«λ»)) • (P p.1-Q p.2)
    rw [map_add,h.AP,h.AQ,h1,h2]
    simp only [map_neg,map_smul,smul_sub,neg_smul,add_smul]
    abel

theorem actualRealLadder_commutator {A P Q:V→ₗ[ℝ]V} {«λ» μ:ℝ}
    (h:ActualRealSU2Triple A P Q «λ») (p:V×V) (hp:actualRealWeight A μ p):
    actualRealRaise P Q (actualRealLower P Q p)-
      actualRealLower P Q (actualRealRaise P Q p)=(-2*«λ»*μ) • p:=by
  rcases hp with ⟨h1,h2⟩
  apply Prod.ext
  · change P (P p.1+Q p.2)-Q (P p.2-Q p.1)-
      (P (P p.1-Q p.2)+Q (P p.2+Q p.1))=(-2*«λ»*μ) • p.1
    simp only [map_add,map_sub,h.PQ,h2,smul_smul]
    have he:(-2*«λ»*μ)=«λ»*(-μ)+«λ»*(-μ):=by ring
    rw [he,add_smul]
    abel
  · change P (P p.2-Q p.1)+Q (P p.1+Q p.2)-
      (P (P p.2+Q p.1)-Q (P p.1-Q p.2))=(-2*«λ»*μ) • p.2
    simp only [map_add,map_sub,h.PQ,h1,smul_smul]
    have he:(-2*«λ»*μ)=-(«λ»*μ)-(«λ»*μ):=by ring
    rw [he,sub_smul,neg_smul]
    abel

end
end HomogeneousRanders
