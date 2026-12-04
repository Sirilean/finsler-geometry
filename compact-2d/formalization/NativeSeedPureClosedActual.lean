import Compact2D.NativeSeedPureActualGate
import Compact2D.NativeSeeleyPureScaleUniform

namespace Compact2D

/-- The actual pure-scale gate on the original calibrated native
projective residual, with no assumed analytic inequality. -/
theorem compactTorusNativePureScaleGate_actual (B : NativePlateauBase)
    (X : CompactTorusNativeData B) : CompactTorusNativePureScaleGate X :=
  compactTorusNativePureScaleGate_of_uniform_seed_cert X X.actual_seed_uniform_pure_scale

/-- A smooth, strongly convex, nonreversible Landsberg non-Berwald
energy on the closed two-torus, represented as a doubly periodic
covering-plane energy. This route uses the common pure-scale estimate
for the diagonal, not the two-profile radial comparison. -/
theorem closedTorusCounterexample_pureScale : ClosedTorusCounterexample :=
  closedTorusCounterexample_of_uniform_nativePureScale compactTorusNativePureScaleGate_actual

#print axioms compactTorusNativePureScaleGate_actual
#print axioms closedTorusCounterexample_pureScale
end Compact2D
