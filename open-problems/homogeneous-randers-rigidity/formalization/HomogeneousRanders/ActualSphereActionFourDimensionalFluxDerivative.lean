import HomogeneousRanders.ActualSphereActionFourDimensionalFluxAlgebra
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Differentiate the literal four-dimensional determinant along
a genuine curve. Then the first derivative of each flux component
of a smooth unit-sphere map is exactly its corresponding term in
the previously proved zero-divergence identity. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff

def actualMinor3 (i j k:Fin 4) (b c d:ActualV4):ℝ:=
  actualDet3Rows (b i) (c i) (d i) (b j) (c j) (d j) (b k) (c k) (d k)

theorem actualMinor3_hasDerivAt (i j k:Fin 4)
    (b c d:ℝ→ActualV4) (B C D:ActualV4) (t:ℝ)
    (hb:HasDerivAt b B t) (hc:HasDerivAt c C t) (hd:HasDerivAt d D t):
    HasDerivAt (fun s=>actualMinor3 i j k (b s) (c s) (d s))
      (actualMinor3 i j k B (c t) (d t)+actualMinor3 i j k (b t) C (d t)+
        actualMinor3 i j k (b t) (c t) D) t:=by
  have hB:∀ l:Fin 4,HasDerivAt (fun s=>b s l) (B l) t:=fun l=>
    hasDerivAt_pi.mp hb l
  have hC:∀ l:Fin 4,HasDerivAt (fun s=>c s l) (C l) t:=fun l=>
    hasDerivAt_pi.mp hc l
  have hD:∀ l:Fin 4,HasDerivAt (fun s=>d s l) (D l) t:=fun l=>
    hasDerivAt_pi.mp hd l
  have h1:=(hB i).mul (((hC j).mul (hD k)).sub ((hD j).mul (hC k)))
  have h2:=(hC i).mul (((hB j).mul (hD k)).sub ((hD j).mul (hB k)))
  have h3:=(hD i).mul (((hB j).mul (hC k)).sub ((hC j).mul (hB k)))
  convert (h1.sub h2).add h3 using 1
  · simp [actualMinor3,actualDet3Rows]
    ring

theorem actualDet4_hasDerivAt (a b c d:ℝ→ActualV4) (A B C D:ActualV4) (t:ℝ)
    (ha:HasDerivAt a A t) (hb:HasDerivAt b B t) (hc:HasDerivAt c C t) (hd:HasDerivAt d D t):
    HasDerivAt (fun s=>actualDet4 (a s) (b s) (c s) (d s))
      (actualDet4 A (b t) (c t) (d t)+actualDet4 (a t) B (c t) (d t)+
        actualDet4 (a t) (b t) C (d t)+actualDet4 (a t) (b t) (c t) D) t:=by
  have hA:∀ l:Fin 4,HasDerivAt (fun s=>a s l) (A l) t:=fun l=>
    hasDerivAt_pi.mp ha l
  have h1:=(hA 0).mul (actualMinor3_hasDerivAt 1 2 3 b c d B C D t hb hc hd)
  have h2:=(hA 1).mul (actualMinor3_hasDerivAt 0 2 3 b c d B C D t hb hc hd)
  have h3:=(hA 2).mul (actualMinor3_hasDerivAt 0 1 3 b c d B C D t hb hc hd)
  have h4:=(hA 3).mul (actualMinor3_hasDerivAt 0 1 2 b c d B C D t hb hc hd)
  convert ((h1.sub h2).add h3).sub h4 using 1
  · simp [actualDet4,actualMinor3]
    ring

def actualFluxD (F:ActualV4→ActualV4) (x:ActualV4) (i:Fin 4):ActualV4:=
  fderiv ℝ F x (localBasis i)

def actualFluxDD (F:ActualV4→ActualV4) (x:ActualV4) (i j:Fin 4):ActualV4:=
  fderiv ℝ (fderiv ℝ F) x (localBasis i) (localBasis j)

def actualSphereFluxField (F:ActualV4→ActualV4) (x:ActualV4):ActualV4:=
  ![actualDet4 (F x) (actualFluxD F x 1) (actualFluxD F x 2) (actualFluxD F x 3),
   -actualDet4 (F x) (actualFluxD F x 0) (actualFluxD F x 2) (actualFluxD F x 3),
   actualDet4 (F x) (actualFluxD F x 0) (actualFluxD F x 1) (actualFluxD F x 3),
   -actualDet4 (F x) (actualFluxD F x 0) (actualFluxD F x 1) (actualFluxD F x 2)]

theorem actualSphereFlux_DLine (F:ActualV4→ActualV4) (hF:ContDiff ℝ 2 F)
    (x:ActualV4) (i:Fin 4):
    HasDerivAt (fun t:ℝ=>F (x+t • localBasis i)) (actualFluxD F x i) 0:=by
  have hline:HasDerivAt (fun t:ℝ=>x+t • localBasis i) (localBasis i) 0:=by
    simpa only [zero_add,one_smul] using (hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id 0).smul_const (localBasis i))
  simpa [actualFluxD] using ((hF.differentiable (by norm_num) (x+(0:ℝ) • localBasis i)).hasFDerivAt.comp_hasDerivAt 0 hline)

theorem actualSphereFlux_DDLine (F:ActualV4→ActualV4) (hF:ContDiff ℝ 2 F)
    (x:ActualV4) (i j:Fin 4):
    HasDerivAt (fun t:ℝ=>actualFluxD F (x+t • localBasis i) j) (actualFluxDD F x i j) 0:=by
  have hline:HasDerivAt (fun t:ℝ=>x+t • localBasis i) (localBasis i) 0:=by
    simpa only [zero_add,one_smul] using (hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id 0).smul_const (localBasis i))
  have hJ:=((hF.fderiv_right (by norm_num:1+1≤(2:WithTop ℕ∞))).differentiable
    (by norm_num) (x+(0:ℝ) • localBasis i)).hasFDerivAt.comp_hasDerivAt 0 hline
  have hJ':HasDerivAt (fun t:ℝ=>fderiv ℝ F (x+t • localBasis i))
      (fderiv ℝ (fderiv ℝ F) x (localBasis i)) 0:=by simpa using hJ
  simpa [actualFluxDD] using hJ'.clm_apply (hasDerivAt_const 0 (localBasis j))

theorem actualSphereFlux_DDsymm (F:ActualV4→ActualV4) (hF:ContDiff ℝ 2 F)
    (x:ActualV4) (i j:Fin 4):
    actualFluxDD F x i j=actualFluxDD F x j i:=
  hF.contDiffAt.isSymmSndFDerivAt (by simp) (localBasis i) (localBasis j)

theorem actualSphereFlux_tangent (F:ActualV4→ActualV4) (hF:ContDiff ℝ 2 F)
    (hUnit:∀ x,dot (F x) (F x)=1) (x:ActualV4) (i:Fin 4):
    dot (F x) (actualFluxD F x i)=0:=by
  let c:=fun t:ℝ=>F (x+t • localBasis i)
  have hd:=actualSphereFlux_DLine F hF x i
  have h:=dotCurveDerivativeActual c c 0 _ _ hd hd
  rw [show (fun t=>dot (c t) (c t))=fun _=>(1:ℝ) from funext (fun t=>hUnit _)] at h
  have he:=h.unique (hasDerivAt_const (0:ℝ) (1:ℝ))
  simp only [c,zero_smul,add_zero,dotComm (actualFluxD F x i) (F x)] at he
  linarith

end
end HomogeneousRanders
