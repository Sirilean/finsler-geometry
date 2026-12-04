# Three-dimensional noncompact Landsberg–Berwald problem: central sections and a fold continuation estimate

**Research checkpoint: 2026-12-04 (UTC).** This note records two partial results and their proofs. It does **not** prove the Landsberg–Berwald implication on arbitrary noncompact three-manifolds. The first result is intrinsic to a single tangent norm; the second is an explicitly conditional continuation estimate. Date labels refer to this snapshot, not to a claim of priority over other work.

## 1. A distortion clock on a central section

Let $F$ be a smooth strongly convex Minkowski norm on a real three-dimensional vector space $V$. Put $g=D^2(F^2/2)$, $C=\tfrac12 Dg$, $\Sigma=\{F=1\}$, and $h=g|_{T\Sigma}$. Write $D$ for the ambient flat derivative. Fix a linear volume on $V$ and write $\tau=\frac12\log\det g$ in linear coordinates of that volume. At $y\in\Sigma$, $g(y,y)=1$ and $C(y,\cdot,\cdot)=0$ by homogeneity. Thus $d\tau=\operatorname{tr}_h C$ on $\Sigma$.

Let $P\subset V$ be a two-plane through the origin, let $n=y'$ be the $h$-unit tangent to $\Sigma\cap P$, and complete it to an oriented orthonormal pair $e,n$ in $T\Sigma$. Set
$$
  (a,b,c,d)=(C(e,e,e),C(e,e,n),C(e,n,n),C(n,n,n)).
$$
Let $\ell\ne0$ be a fixed covector vanishing on $P$. Then $\ell(e)\ne0$: the tangent line to the section is $T_y\Sigma\cap P$, whereas $e$ is independent of $n$.

For tangent fields $u,v$, the ambient and intrinsic derivatives satisfy
$$
 D_u v=\nabla^h_u v-C(u,v,\cdot)^{\sharp_h}-h(u,v)y.
$$
Indeed $g(D_u v,y)=-h(u,v)$ follows by differentiating $g(v,y)=0$. The tangential connection induced by $D$ is torsion-free with metric derivative $2C$, so it equals $\nabla^h-C^{\sharp_h}$. Since $D_n n\in P$, the $e$-component of $D_n n$ is zero. It follows that $\nabla^h_n n=ce$, $\nabla^h_n e=-cn$, and
$$
 D_n e=-be-2cn,\qquad
 (\log|\ell(e)|)'=-b,\qquad \tau'=b+d.
$$
Consequently the globally single-valued section function
$$
 \Phi=\tau+3\log|\ell(e)|
 \quad\text{satisfies}\quad
 \Phi'=d-2b.
$$
In particular $\oint (d-2b)\,ds=0$. The two terms have zero integral separately: this holds for $b$ by the covector identity, and for $d$ because $d=(\frac12\log\det(g|_P))'$ in fixed linear coordinates on $P$ (the radial part of the planar trace is zero).

**Consequence for a simple critical root.** For an oriented unit root vector $e$, use $L_C(r)=C(r,Jr,Jr)$ where $Je=n$; let $k$ denote its projective slope derivative in this frame. Expansion gives
$$
 L_C(e+tn)=c+(d-2b)t+(a-2c)t^2+bt^3.
$$
Suppose an actual unit-speed curve in the indicatrix has velocity $n=Je$, $c=0$, $k=d-2b\ne0$, and $M=(\nabla^h_nC)(e,n,n)=0$ everywhere. Differentiating $C(e,n,n)=0$ gives $M+k\langle\nabla^h_n e,n\rangle=0$. Thus $\nabla^h_n e=0$, and the ambient equation becomes $y''=-y-dy'$. The solution stays in the plane spanned by $y,y'$ at one point. Along this central section $\Phi'=k$ has strict constant sign as long as the same root remains simple. The curve therefore cannot complete even one trip around the section. The inverse radial map from an auxiliary Euclidean unit sphere onto $\Sigma$ gives a uniform upper bound for the $h$-length of all central sections, namely $2\pi\sup\|d(\text{inverse radial map})\|$. No uniform positive lower bound on $|k|$ is needed. The argument does **not** identify the exit: the root can collide, criticality can cease, or the actual curve can leave the region in which the hypotheses hold.

## 2. Physical transverse crossing of an ordinary double root

The following is the energy step of a continuation argument. Stating its inputs explicitly is important: supplying them at a general transition point remains part of the geometric problem.

Let $\delta$ be a smooth local discriminant defining an ordinary double-root wall. Work on a smooth two-dimensional physical screen, with any angular labels treated as parameters in a compact smaller patch. Suppose the actual centered two-component state $\Omega$ is smooth and satisfies
$$
 (D_p-M_\delta N_p)\Omega=L_p\Omega,\qquad
 M_\delta=\begin{pmatrix}0&1\\\delta&0\end{pmatrix}
$$
with smooth coefficients. Suppose $\Omega=0$ on the **joint open** side $\delta<0$ and $|D_p\delta|$ is bounded away from zero on the wall. In the Landsberg application $\Omega$ consists of two centered moments vanishing when the two merging modes vanish. The transverse condition comes from a separate geometric calculation when the surviving far mode is active and nonorthogonal to the repeated root; it is not an assumption about angular transversality.

Use coordinates $(\delta,s)$ on the screen and write $D_p=d_0\partial_\delta+d_1\partial_s$, $N_p=b_0\partial_\delta+b_1\partial_s$. On the real side put $t=\sqrt\delta$, $S=\operatorname{diag}(t,1)$, $w=S\Omega$, and $J_0=\begin{pmatrix}0&1\\1&0\end{pmatrix}$. Since $S M_\delta S^{-1}=tJ_0$, the exact equation is
$$
 (d_0I-tb_0J_0)\partial_\delta w+(d_1I-tb_1J_0)\partial_s w
 =SL_pS^{-1}w+(d_0I-tb_0J_0)(\partial_\delta S)S^{-1}w.
$$
The time matrix is uniformly invertible after shrinking the box. Both principal matrices are symmetric and commute. Multiplying by the inverse and passing from $\delta$ to $t$ gives a symmetric system $\partial_t w+A\partial_s w=Lw$ with $A,\partial_s A=O(t)$ and $L=O(1/t)$. These bounds are uniform on compact smaller parameter patches. Choose a lateral interval shrinking with speed $C_0t$, so the boundary energy flux is nonpositive. Integration by parts gives $\mathcal E'(t)\le C_1t^{-1}\mathcal E(t)$. Smoothness and vanishing on the open negative side give $\mathcal E(\varepsilon)=O(\varepsilon^N)$ for every $N$. Then
$$
 \mathcal E(t)\le (t/\varepsilon)^{C_1}\mathcal E(\varepsilon)
 \longrightarrow0
 \qquad(\varepsilon\downarrow0, N>C_1).
$$
The lateral loss is $O(t^2)$, so this proves vanishing on a full smaller product in adapted coordinates, not only along a ray or at a wall label.

**What is still missing.** The estimate does not produce the first joint open pure region. Nor does it guarantee that an arbitrary flat component reaches an ordinary fold with an active, nonorthogonal far mode, or that all remaining modes vanish after the two merging modes have been controlled. In particular no complete noncompact three-dimensional theorem is asserted here.
