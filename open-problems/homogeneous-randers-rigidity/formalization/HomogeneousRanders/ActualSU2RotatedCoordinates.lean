import HomogeneousRanders.ActualSU2TraceDetEndgame

/-! The actual extremal axis can be used as a coordinate axis
without introducing a new metric. The oriented round linear
map and its inverse are constructed from the true orthonormal
frame. Dot and cross products are preserved exactly. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff BigOperators

def su2FrameRotation (e f n : Vec (Fin 3)) : Vec (Fin 3) →ₗ[ℝ] Vec (Fin 3) where
  toFun := fun u => u 0 • e+u 1 • f+u 2 • n
  map_add' := by intro u v; simp [Pi.add_apply,add_smul]; abel
  map_smul' := by intro a u; simp [Pi.smul_apply,smul_eq_mul,mul_smul,smul_add]

def su2FrameInverse (e f n : Vec (Fin 3)) : Vec (Fin 3) →ₗ[ℝ] Vec (Fin 3) where
  toFun := fun v i => if i.val=0 then dot e v else if i.val=1 then dot f v else dot n v
  map_add' := by intro u v; funext i;fin_cases i <;> simp [dotAddRight,Pi.add_apply]
  map_smul' := by intro a u;funext i;fin_cases i <;> simp [dotSmulRight,Pi.smul_apply,smul_eq_mul]

theorem su2FrameRotationPair (e f n : Vec (Fin 3))
    (he : dot e e=1) (hf : dot f f=1) (hn : dot n n=1)
    (hef : dot e f=0) (hne : dot n e=0) (hnf : dot n f=0)
    (u v : Vec (Fin 3)) :
    dot (su2FrameRotation e f n u) (su2FrameRotation e f n v)=dot u v := by
  have hfe : dot f e=0 := by rwa [dotSwapActual]
  have hen : dot e n=0 := by rwa [dotSwapActual]
  have hfn : dot f n=0 := by rwa [dotSwapActual]
  change dot (u 0 • e+u 1 • f+u 2 • n) (v 0 • e+v 1 • f+v 2 • n)=_
  simp [dotAddLeft,dotAddRight,dotSmulLeft,dotSmulRight,he,hf,hn,hef,hne,hnf,hfe,hen,hfn]
  simp [dot,Fin.sum_univ_succ,add_assoc,mul_comm]

theorem su2FrameInverseLeft (e f n : Vec (Fin 3))
    (he : dot e e=1) (hf : dot f f=1) (hn : dot n n=1)
    (hef : dot e f=0) (hne : dot n e=0) (hnf : dot n f=0)
    (u : Vec (Fin 3)) :
    su2FrameInverse e f n (su2FrameRotation e f n u)=u := by
  have hfe : dot f e=0 := by rwa [dotSwapActual]
  have hen : dot e n=0 := by rwa [dotSwapActual]
  have hfn : dot f n=0 := by rwa [dotSwapActual]
  funext i
  fin_cases i <;> simp [su2FrameRotation,su2FrameInverse,dotAddRight,dotSmulRight,
    he,hf,hn,hef,hne,hnf,hfe,hen,hfn]

theorem su2FrameInverseRight (e f n : Vec (Fin 3))
    (he : dot e e=1) (hf : dot f f=1) (hn : dot n n=1)
    (hef : dot e f=0) (hne : dot n e=0) (hnf : dot n f=0)
    (hor : su2BodyCross e f=n) (u : Vec (Fin 3)) :
    su2FrameRotation e f n (su2FrameInverse e f n u)=u := by
  change dot e u • e+dot f u • f+dot n u • n=u
  have h := su2OrientedFullFrameDecomposition n e f u hn he hf hef hne hnf hor
  refine Eq.trans ?_ h.symm
  abel

theorem su2BodyCrossAntisymm (a b : Vec (Fin 3)) : su2BodyCross a b= -su2BodyCross b a := by
  funext i
  fin_cases i <;> simp [su2BodyCross,imagCoordinates,imag3,Q4.cross,Pi.neg_apply] <;> ring

theorem su2BodyCrossSelf (a : Vec (Fin 3)) : su2BodyCross a a=0 := by
  funext i
  fin_cases i <;> simp [su2BodyCross,imagCoordinates,imag3,Q4.cross] <;> ring

theorem su2BodyCrossAddLeft (a b c : Vec (Fin 3)) :
    su2BodyCross (a+b) c=su2BodyCross a c+su2BodyCross b c := by
  funext i
  fin_cases i <;> simp [su2BodyCross,imagCoordinates,imag3,Q4.cross,Pi.add_apply] <;> ring

theorem su2BodyCrossAddRight (a b c : Vec (Fin 3)) :
    su2BodyCross a (b+c)=su2BodyCross a b+su2BodyCross a c := by
  funext i
  fin_cases i <;> simp [su2BodyCross,imagCoordinates,imag3,Q4.cross,Pi.add_apply] <;> ring

theorem su2BodyCrossSmulLeft (a b : Vec (Fin 3)) (r : ℝ) :
    su2BodyCross (r • a) b=r • su2BodyCross a b := by
  funext i
  fin_cases i <;> simp [su2BodyCross,imagCoordinates,imag3,Q4.cross,Pi.smul_apply,smul_eq_mul] <;> ring

theorem su2BodyCrossSmulRight (a b : Vec (Fin 3)) (r : ℝ) :
    su2BodyCross a (r • b)=r • su2BodyCross a b := by
  funext i
  fin_cases i <;> simp [su2BodyCross,imagCoordinates,imag3,Q4.cross,Pi.smul_apply,smul_eq_mul] <;> ring

theorem su2FrameRotationCross (e f n : Vec (Fin 3))
    (he : dot e e=1) (hf : dot f f=1) (hef : dot e f=0)
    (hor : su2BodyCross e f=n) (u v : Vec (Fin 3)) :
    su2BodyCross (su2FrameRotation e f n u) (su2FrameRotation e f n v)=
      su2FrameRotation e f n (su2BodyCross u v) := by
  have hfe : dot f e=0 := by rwa [dotSwapActual]
  have hne : su2BodyCross n e=f := by
    rw [←hor,su2BodyCrossTripleLeft,he,hfe,one_smul,zero_smul,sub_zero]
  have hnf : su2BodyCross n f= -e := by
    rw [←hor,su2BodyCrossTripleLeft,hef,hf,zero_smul,one_smul,zero_sub]
  have hfn : su2BodyCross f n=e := by rw [su2BodyCrossAntisymm f n,hnf,neg_neg]
  have hen : su2BodyCross e n= -f := by rw [su2BodyCrossAntisymm e n,hne]
  have hfe' : su2BodyCross f e= -n := by rw [su2BodyCrossAntisymm f e,hor]
  change su2BodyCross (u 0 • e+u 1 • f+u 2 • n) (v 0 • e+v 1 • f+v 2 • n)=_
  simp only [su2BodyCrossAddLeft,su2BodyCrossAddRight,su2BodyCrossSmulLeft,
    su2BodyCrossSmulRight,su2BodyCrossSelf,hor,hne,hnf,hfn,hen,hfe']
  funext i
  simp [su2FrameRotation,su2BodyCross,imagCoordinates,imag3,Q4.cross,
    Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem su2FrameRotationNorth (e f n : Vec (Fin 3)) :
    su2FrameRotation e f n su2North=n := by simp [su2FrameRotation,su2North]

theorem su2FrameRotationSouth (e f n : Vec (Fin 3)) :
    su2FrameRotation e f n su2South= -n := by simp [su2FrameRotation,su2South]

end
end HomogeneousRanders
