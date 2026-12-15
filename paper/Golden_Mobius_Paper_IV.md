# Finite-Horizon Optimality and Uniform Separation in Irrational Rotations

**Kota Akima**  
FICTOSYNTH (independent research project), Japan  
<contact@fictosynth.com>

December 2026 · v1.0.0

**Abstract.** A rotation that maximizes the minimum separation of its first $N$ points repeats its initial point at observation $N+1$. We consider the alternative requirement of a lower bound valid at every stopping time. With the sample count fixed as the normalization, we classify the maximizers for a continuous family of distances between circular arc and chord. Four reflection pairs survive for arc length. A single constraint, at the fourth observation, eliminates one pair beyond an explicit parameter and leaves three pairs for the chord. For the reciprocal plastic basis, we prove that the classical asymptotic simultaneous approximation constant is also a strict lower bound at every finite denominator. We give two endings for the finite-exception argument and a separate computation of local minima of a frozen repulsive potential.

### Two ways a finite observation can matter

Write $\lVert x\rVert=\min_{p\in\mathbb{Z}}|x-p|$ and $X_N(\alpha)=(k\alpha\bmod 1)_{0\le k<N}$. We keep multiplicity. For $0\le s\le1$ define

$$
f_s(d)=\begin{cases}\sin(\pi s d)/(\pi s)&s>0,\\ d&s=0,\end{cases}
\qquad
 A_s(\alpha)=\inf_{q\ge1}(q+1) f_s(\lVert q\alpha\rVert).
$$

The maximum is $1/\sqrt5$ for every $s$. The graph tracks one of the four maximizing angles at $s=0$. Its departure from the optimum can be attributed to one denominator.

[![Figure 1. Four reflection pairs up to the threshold, three thereafter.](transition.png)](transition.pdf)

**Figure 1.** The solid horizontal line gives the optimum. The dashed curve is the all-horizon score of $(9+\sqrt5)/38$. Dots continue its $q=3$ constraint above the optimum. The vertical scale is expanded.

For $t^3+t^2=1$, $0<t<1$, let $E_m=\max(\lVert mt\rVert,\lVert mt^2\rVert)$. The other result concerns a possible exception below an asymptotic threshold. We prove

$$
\inf_{m\ge1}mE_m^2=\liminf_{m\to\infty}mE_m^2
 =\frac{1}{8t^2+7t-4},
$$

with strict inequality at each finite $m$. The four individual angles occur in [2], and the cubic asymptotic result is covered by [4]. Our focus is on the finite constraints. Priority for the two refinements remains under review.

## 1. What is held fixed?

**A known stopping time (T1a).** Set $\Delta_N=\min_{1\le q<N}\lVert q\alpha\rVert$ for $N\ge2$. A repeated point gives zero. Otherwise the $N$ circular gaps sum to one, so $\Delta_N\le1/N$, with equality exactly for a regular polygon. In a rotation orbit this is equivalent to $\alpha=p/N\bmod 1$ with $\gcd(p,N)=1$. All such steps produce a collision at observation $N+1$. At $N=233$, the unit-radius chord score $2N\sin(\pi\Delta_N)$ is $6.282995$ for $89/233$ and $4.546500$ for $g=(3-\sqrt5)/2$.

**An unknown stopping time.** The first prefix containing lag $q$ has $q+1$ points. Each $f_s$ is increasing on $[0,1/2]$. It follows by minimizing over the pairs $(N,q)$ with $N\ge q+1$ that $A_s=\inf_{N\ge2}Nf_s(\Delta_N)$. The lab's chord score is $2\pi A_1$. Keeping $N$ fixed as the multiplier isolates the effect of changing the distance. The functions $f_s$ are increasing concave transforms of the circular metric vanishing at zero, hence define metrics. They decrease strictly with $s$ for $d>0$.

**A distinct normalization (T1b).** By the same argument, $\inf_N(N-1)\Delta_N=\inf_q q\lVert q\alpha\rVert$. The maximum here is $g$, attained only at $\pm g$ modulo one [1]. For completeness, $d=\lVert qg\rVert$ obeys $1\le\sqrt5 qd+d^2$ by the integer norm $p^2-3pq+q^2$ for a nearest $p$. If $q\ge2$ and $qd\le g$, the right side is at most $\sqrt5g+g^2/4<1$. Equality holds at $q=1$. Conversely, a score at least $g>19/50$ excludes radii $19/(50q^2)$ around $p/q$. Denominators $1,2,5,8$ confine $x=\lVert\alpha\rVert$ to $(3/8,2/5)$. The one-sided chains in Section 2 cover this interval except for $g$, since $(19/50)(r/q+q/r)>1$ for their successive denominators.

### Theorem A. The arc-to-chord transition (T1c)

Put $C=1/\sqrt5$. Use one representative $x\in[0,1/2]$ per reflection pair. Define $H(p,q)=Ap^2+Bpq+q^2$ by the coefficients in the table.

|  | $x$ | Degrees | $(A,B)$ | Initial fractions | Continued fraction |
| --- | --- | --- | --- | --- | --- |
| $g$ | $(3-\sqrt5)/2$ | 137.507764 | $(1,-3)$ | $2/5,\ 3/8$ | $[0;2,\overline{1}]$ |
| $\ell$ | $(5-\sqrt5)/10$ | 99.501553 | $(5,-5)$ | $2/7,\ 3/11$ | $[0;3,\overline{1}]$ |
| $a$ | $(7+\sqrt5)/22$ | 151.135658 | $(11,-7)$ | $5/12,\ 8/19$ | $[0;2,2,\overline{1}]$ |
| $b$ | $(9+\sqrt5)/38$ | 106.446960 | $(19,-9)$ | $5/17,\ 8/27$ | $[0;3,2,\overline{1}]$ |

For every $s\in[0,1]$ the maximum of $A_s$ is $C$. The complete list of representatives is $g,\ell,a,b$ for $0\le s\le s_*$ and $g,\ell,a$ for $s_*<s\le1$. More precisely,

$$
A_s(b)=\min\{C,4 f_s(1-3b)\},\qquad
 4f_{s_*}(1-3b)=C,\qquad 0.69420454955<s_*<0.69420454956.
$$

The first three angles never attain their infimum at a finite lag. At $s=s_*$, the fourth attains it at $q=3$. King, Beck and Lüttge [2, Table 1] list the same four continued fractions in a study of light interception. Their table also lists other angles. Here the sieve proves exhaustion for a specified worst-prefix score.

## 2. Proof of Theorem A

**A finite sieve.** If $A_s\ge C$, then $(q+1)\lVert qx\rVert\ge C>4/9$, since $f_s(d)\le d$. From $[0,1/2]$ remove the open intervals of radius $4/(9q(q+1))$ about $p/q$ for $1\le q\le23$ and $0\le p\le\lfloor q/2\rfloor$. Four closed intervals remain, in the order $\ell,b,g,a$:

$$
\left[\frac{82}{297},\frac{851}{3078}\right],\
 \left[\frac{407}{1377},\frac{293}{990}\right],\
 \left[\frac{794}{2079},\frac{313}{819}\right],\
 \left[\frac{589}{1404},\frac{359}{855}\right].
$$

This is a rational calculation. At each step replace a surviving $[l,r]$ by its intersections with $(-\infty,p/q-h]$ and $[p/q+h,\infty)$, discarding empty pieces, where $h$ is the stated radius. Each interval lies strictly between the two fractions in its row.

**Covering the tails.** Starting with each row, append the sum of the last two numerator-denominator vectors. Consecutive determinants alternate between $\pm1$, and the same absolute determinant holds two steps apart. The quadratic form takes opposite signs of unit magnitude on the two seeds $v,w$, with $H(v+w)=H(v)$. The identity $H(v+2w)=2H(v+w)+2H(w)-H(v)$ propagates this rule. Successive mediants give nested intervals with width tending to zero. Their common limit is the root of $H(x,1)=0$ in the starting interval.

On either side of this root the successive denominators $q,r$ have $q\ge5$ and $5/2\le r/q\le8/3$. Check the first ratio on each side from the table. Subsequent ratios follow the map $u\mapsto3-1/u$, which preserves these bounds. The centers are $1/(qr)$ apart, and the sum of the excluded radii is larger, since

$$
\frac49\left(\frac r{q+1}+\frac q{r+1}\right)
 \ge\frac49\left(\frac{25}{12}+\frac{15}{43}\right)>1.
$$

Thus the chains cover everything strictly between either seed and the root. This eliminates every other possible maximizer. Along the seeds and their successors $|H(p,q)|=1$ and $p/q\to x$, so $q|qx-p|\to C$ by factorization. This proves $A_s(x)\le C$ for all four roots.

**One exceptional lag.** For a nearest $p$, write $d=\lVert qx\rVert$. The discriminant is five, whence $1\le |H(p,q)|\le\sqrt5 qd+A d^2$. For $q\ge8$ put $y=1/(\sqrt5(q+1/2))$. Substitution gives $\sqrt5 qy+19y^2<1$, so $d>y$. Therefore

$$
(q+1) f_s(d)\ge(q+1) f_1(d)>(q+1)(y-2y^3)> C.
$$

The last inequality reduces to $5(q+1/2)^2>4(q+1)$. For $1\le q\le7$ the same last bound with $y=\min(d,1/3)$ holds in all cases except $(b,3)$, by rational bounds on $\sqrt5$ or the supplied finite check. For this exception $4d=0.451768\ldots>C$ and $4f_1(d)=0.442348\ldots<C$. Strict monotonicity gives the unique threshold. The stated bracket follows from alternating Taylor bounds for $\sin u/u$ through degrees 16 and 18.  □

## 3. The cubic basis and the first denominator

**Rank and weights (T2a).** For a pair $(\alpha,\gamma)$ the section consists of $k(\alpha,\gamma)$ in $\mathbb{T}^2$, with $\mathbb{T}=\mathbb{R}/\mathbb{Z}$. The golden pair $(g,1-g)$ lies on $x+y=0$ modulo one. For a pair in any one real quadratic field there is an integer relation involving $1,\alpha,\gamma$. The closure can be finite or a finite union of circles. For $P(X)=X^3+X^2-1$ let $t$ be the positive root. Rational-root testing proves irreducibility. The pair $(1-t,1-t^2)=(t^5,t^3)$ has no such relation, so the geometric-series test for every nonzero Fourier mode gives equidistribution.

With fixed positive weights $B_1,B_2$ define the raw distance

$$
D_N=\min_{1\le m<N}2\sqrt{B_1^2\sin^2(\pi m\alpha)+B_2^2\sin^2(\pi m\gamma)} .
$$

For the golden pair $D_N=\Theta(N^{-1})$ by T1b and the circle bound. For the cubic pair $D_N=\Theta(N^{-1/2})$. The lower bound follows from Theorem B and $\sin(\pi d)\ge2d$ on $[0,1/2]$. For the upper bound place $N$ points into $\lfloor\sqrt{N-1}\rfloor^2$ equal square cells. Thus the ratio of raw minima grows as $\Theta(\sqrt N)$ at fixed weights. No such conclusion follows for an arbitrary projection.

### Theorem B. No finite exceptions for the plastic basis

Let $\rho=t^{-1}$, so $\rho^3=\rho+1$. Put $D=2t+t^4$, $K=3+t-t^2$. For every integer $m\ge1$,

$$
mE_m^2>\frac{1}{DK}=\frac{1}{8t^2+7t-4},\qquad
  \liminf_{m\to\infty}mE_m^2=\frac1{DK}.
$$

In the square-root convention the common infimum and lower limit are $0.413701444345\ldots$. We use exact rational bounds throughout. All terminating decimals in inequalities denote rationals.

**Factorization (T2b).** Choose nearest integers $p,q$ to $mt,mt^2$. Write $e=p-mt$, $f=q-mt^2$, $E=\max(|e|,|f|)$, $B=1-t^2$. For either nonreal conjugate $z$ of $t$, $z+t+t^2 z^2=0$. The three embeddings of the algebraic integer $L=mt+p+qt^2$ give

$$
\begin{gathered}
 L=Dm+e+t^2 f, \qquad Q=|e+fz^2|^2=e^2+Bef+(1+t)f^2,\\
 F=\operatorname{Norm}(L)=LQ
 =m^3-m^2q-mp^2-3mpq+p^3+p^2q+2pq^2+q^3 .
\end{gathered}
$$

Here $F$ is nonzero by irreducibility. Alternatively $F\bmod2$ is one on all seven nonzero triples, so a zero gives descent by two. The exact box bound $Q\le KE^2$ gives the useful preliminary certificate

$$
1\le |F|\le m\left(D+(1+t^2)/2\right) K E^2.
$$

The asymptotic literature [3--5] typically asks for infinitely many solutions and uses the squared constant. Chevallier's best-approximation results [6] also track the choice of norm. The distinction between the maximum norm here and a fitted Euclidean norm matters because the maximum of $Q$ over the unit square occurs at two corners.

The preliminary certificate yields $0.346212\ldots$ in the square-root convention. To remove the slack we must exclude a finite violation by an error vector close to a corner of the box.

## 4. Excluding the corner

**A narrow strip (T2c).** Set $l=0.754877666$, $u=0.754877667$. Then $P(l)<0<P(u)$ and $l<t<u$. For $1\le m<100$ take the distances from $[ml,mu]$ and $[ml^2,mu^2]$ to $\mathbb{Z}$ and their maximum $r$. In all 99 cases $mr^2(8l^2+7l-4)>1$. This finite test uses only rational arithmetic.

Suppose $m\ge100$ and $mDKE^2\le1$. We have $E^2<0.172/m$, $E<0.415/\sqrt m$, $D>1.83$, $B>0.42$, $K<3.186$, and $0<L<1.836m$. Since

$$
1\le LQ=DmQ+e^3+e^2 f+2ef^2+f^3\le DmQ+5E^3,
 \qquad Dm(KE^2-Q)\le5E^3,
$$

putting $\delta=|e-f|$ gives

$$
KE^2-Q=(E^2-e^2)+(1+t)(E^2-f^2)+BE\delta.
$$

The last term uses $E^2-ef=E\delta$. Thus $\delta/E\le5E/(DmB)<0.003$. Now $e,f$ have the same sign and the first two terms sum to at least $(2-\delta/E)E\delta$. Consequently

$$
\delta\le\frac{5E^2}{Dm(2+B-0.003)}<\frac{0.195}{m^2}.
$$

**The real and complex bounds.** Let $h=t-t^2$ and $Y=L^2(p-q-mh)$. This algebraic integer is nonzero. Indeed the last factor is the negative of $L$ evaluated on $(m,q-p,-m)$. The real embedding satisfies $|Y|<1.836^2\cdot0.195<0.68$. Since $h$ has minimal polynomial $X^3+2X^2+5X-1$, we have $|h-(z-z^2)|^2=3h^2+4h+5=DK$. Using $mQ\le1/D$ gives

$$
|Y(z)|\le Q\delta+mQ\sqrt{DK}\le Q\delta+\sqrt{K/D}.
$$

The gap to the critical conjugate is an exact square:

$$
(1+t)D-K=4t^2+t-3=(t-t^2)^2>0,\qquad |z^2|^2=1+t.
$$

In particular $Q\delta<1.1\cdot10^{-7}$ and $\sqrt{K/D}<1.31765457$ by $l<t<u$. Hence $|Y(z)|<1.3177<|z^2|$.

**An integer box.** Write $Y=a+bt+ct^2$. For each root $v$ of $P$ the interpolation polynomial is $(X^2+(1+v)X+1/v)/P'(v)$. We have $P'(t)>3.2$, $|P'(z)|>2.65$ by $P'(t)|P'(z)|^2=23$, $1+t<1.76$, $|1+z|<0.76$, $1/t<1.33$ and $1/|z|<0.87$. Thus

$$
\max(|a|,|b|,|c|)\le0.68\cdot1.76/3.2+2\cdot1.3177/2.65<2.
$$

Only the 27 triples in $\{-1,0,1\}^3$ need be considered.

## 5. Closing the proof and identifying the classical part

**Two endings with a shared reduction.** The real test $|a+bt+ct^2|<0.68$ leaves, up to an overall sign, just five nonzero candidates. Their complex squared moduli are as follows.

| Polynomial | Squared modulus at $z$ | Lower bound |
| --- | --- | --- |
| $X^2$ | $1+t$ | $1.754$ |
| $X-X^2$ | $(1/t)\vert 1-z\vert ^2$ | $5$ |
| $1-X^2$ | $1+t+t^2$ | $2.32$ |
| $1-X$ | $2+t+1/t$ | $4$ |
| $1-X-X^2$ | $\vert 1-z-z^2\vert ^2$ | $3$ |

For an immediate check, $|a+bz+cz^2|^2$ equals

$$
a^2+b^2(t+t^2)+c^2(1+t)-ab(1+t)+ac(1-t^2)-bc(1+t+t^2).
$$

Substitute the rational bounds on $t$. The sharpened bound $1.3177^2$ rules out each row. Alternatively even the relaxed bound $1.34^2$ leaves only $\pm t^2$. In the quotient by $T^3+T^2-1$ over $\mathbb F_3$, the 27 triples $(m,p,q)$ give no value $\pm T^2$ for

$$
(p+mT+qT^2)^2(p-q-mT+mT^2).
$$

This second ending uses only polynomial reduction and enumeration. It needs no identification of the quotient with a named finite field. Both endings contradict $Y\ne0$.

**Sharpness.** Let $A$ have rows $(0,1,0),(0,0,1),(1,0,-1)$. The integer triples $u_n=A^{-n}(1,0,0)^T$ satisfy $L_v(u_n)=v^{1-n}$, where $L_v(m,p,q)=mv+p+qv^2$ and $P(v)=0$. Indeed $\det A=1$ and $L_v A=vL_v$. As $|z|>1$, the errors tend to zero by the real-linear isomorphism $(e,f)\mapsto e+fz^2$. Also $m_n\to+\infty$, so eventually $p_n,q_n$ are nearest integers. Here $LQ=1$ and $m_n Q\to1/D$.

If $z^k$ were real for a positive integer $k$, two embeddings of $t^k$ would agree. A subfield of a cubic field has degree one or three. The latter is impossible by separability and the former contradicts $|z|^k\ne t^k$. Thus $\arg z/\pi$ is irrational. A subsequence of error directions approaches $(1,1)/\sqrt2$, whence $Q/E^2\to K$. This proves sharpness.  □

**Corollary using Cusick [4].** For pairs $(\alpha,\beta)$ with $1,\alpha,\beta$ an integral basis of a cubic field with one real embedding, the supremum of $\inf_{m\ge1}m\max(\lVert m\alpha\rVert,\lVert m\beta\rVert)^2$ equals $1/(DK)$ and is attained. Indeed each infimum is bounded by its lower limit. Cusick's Theorem 4 and the paragraph following it give the supremum of those lower limits at $(\rho^2,\rho^2-\rho)\equiv(t,-t^2)\pmod1$. The two pairs differ only by integer translations and a coordinate sign reversal ($\rho^2=1+t$, $\rho^2-\rho=1-t^2$), preserving each coordinate distance for every positive integer $m$; the field discriminant is $-23$. Theorem B supplies the matching all-denominator bound. No uniqueness is asserted.

Briggs [10] found long initial stretches of low scores for asymptotically badly approximable pairs in the totally real cubic field of discriminant $49$. Even for $(t,t^2)$, the lag-normalized Euclidean score $m(\lVert mt\rVert^2+\lVert mt^2\rVert^2)$ at $m=1$ is $(1-t)^2+(1-t^2)^2\approx0.245122$, strictly below its lower limit $1/(D\lambda_{\max}(Q))\approx0.300860$ by the same direction argument. Weighting by the sample count $N=m+1$ gives $0.490245$ to six decimal places at $m=1$, so both the norm and the multiplier matter in finite comparisons.

## 6. A frozen potential and its local minima

**Protocol (E2).** The terminal objective in Golden Möbius Lab 001, in turns, is

$$
U(x,y)=\sum_{m=1}^{N}\frac{e^{-m/220}}{d_m},\quad
 d_m=\sin^2(\pi m x)+\eta\sin^2(\pi m y)+0.004^2 .
$$

The two settings are $(N,\eta)=(233,0)$ with $y$ omitted and $(256,81/319)$. The latter corresponds to thickness $0.45$. The displayed repulsion uses triangular weights, cutoff $N-1$, and regularizer $0.012$. Those scores cannot be used as a convergence test for this experiment.

We reproduced the 1,080-step schedule of the reference implementation, then held its final parameters fixed for 32,768 additional updates. For $g=\nabla U$, use $v=(g_1,(1+19e^{-10})g_2)$ and $H_0=\sum_{m=1}^N e^{-m/220}(\pi m)^2/d_m^2$. Subtract $\min\{r/(4H_0),0.00216/\lVert v\rVert_2\}\,v$ modulo one, with $r=1$ in one dimension and $r=0.005 e^4$ in two. A zero gradient leaves the state unchanged. An unchanged floating-point iterate allows the remaining identical updates to be skipped.

**Matched initial states.** Rows B start from $(68,131)$ degrees. Rows C start from $P=360(1-t,1-t^2)$ degrees. In both groups the five offsets in order are $(0,0),(-1,0),(1,0),(0,-1),(0,1)$ in degrees. D2 starts at $P$ with the terminal objective from the outset. $\Delta$ is the largest absolute coordinate change from the start of the fixed phase to its end. $D_N$ uses $(B_1,B_2)=(\sqrt{1-0.45^2},0.45)$.

| Run | Final $360x$ | Final $360y$ | $\Delta$ (deg) | $U$ | $D_N$ |
| --- | --- | --- | --- | --- | --- |
| B1 | 88.403394 | 155.012145 | 0.000079 | 580.30156 | 0.216788 |
| B2 | 87.801620 | 154.149245 | 0.000224 | 609.07981 | 0.182321 |
| B3 | 91.467616 | 154.778505 | 0.003974 | 597.29026 | 0.200906 |
| B4 | 88.523094 | 154.631687 | 0.001505 | 595.81094 | 0.203944 |
| B5 | 88.311205 | 155.111947 | 0.000021 | 595.15135 | 0.188824 |
| C1 | 109.261735 | 169.489307 | 0.000078 | 562.85356 | 0.245776 |
| C2 | 109.358122 | 169.188696 | 0.001196 | 591.46233 | 0.196937 |
| C3 | 108.958713 | 169.655095 | 0.000089 | 567.60455 | 0.239212 |
| C4 | 109.393604 | 168.911556 | 0.106132 | 580.22655 | 0.190045 |
| C5 | 109.091620 | 169.698941 | 0.000588 | 586.21482 | 0.213928 |
| D2 | 88.300444 | 154.848902 | 0.056404 | 570.14541 | 0.236073 |

The same initial plastic pair leads to different neighborhoods in C1 and D2. The scheduled dynamics change the objective before it freezes. In one dimension the scheduled starts $107^\circ,108^\circ,109^\circ$ and a fixed-only start at $360g$ all end near $137.506433782^\circ$, about $0.001330268^\circ$ from the golden angle. The schedule had been calibrated on selected inputs. This is an exploratory comparison, with no sampling interpretation for basin sizes.

## 7. What the computation certifies

### Local existence and uniqueness

For each final numerical point we round the coordinates to 11 decimal places in degrees, divide by 360, and call the resulting rational point $c$. Set $R=10^{-10}$ turns. We verify on the box $c+[-R,R]^d$ that

$$
\nabla^2 U\succ\lambda I,\qquad
 \lVert \nabla U(c)\rVert_2<\lambda R,\qquad
 \lambda=\begin{cases}10^{14}&d=1,\\4\cdot10^8&d=2.\end{cases}
$$

The first inequality is uniform, the second a point evaluation. For $\lVert w\rVert_2=R$, integrating the Hessian along the segment gives

$$
w\cdot\nabla U(c+w)\ge-\lVert \nabla U(c)\rVert_2 R+\lambda R^2>0 .
$$

A minimizer on the closed ball therefore lies in the interior. Strict convexity gives uniqueness there. Distinct centers have disjoint boxes. This proves the existence of **at least eleven distinct strict local minima for the same two-dimensional potential** and one local minimum shared by the four one-dimensional enclosures. The conclusions are local. The calculation does not certify a basin assignment for an exact infinite trajectory.

**Audit trail.** The file `certify.py` uses integer endpoints scaled by $10^{42}$ and outward rounding. Machin's formula encloses $\pi$. Range reduction to quarter turns precedes Taylor enclosures for sine and cosine. The exponential arguments are nonpositive. For the degree $j$ truncations the remainder bound $2^{j+1}/(j+1)!$ applies after reduction. For each summand the derivative expressions are

$$
-c_m d_m^{-2}\nabla d_m,\qquad
 c_m(2d_m^{-3}\nabla d_m\nabla d_m^{\mathsf T}-d_m^{-2}\nabla^2d_m),\quad c_m=e^{-m/220}.
$$

The two-dimensional test checks the first leading minor and determinant of the shifted Hessian. All 15 finite decimal centers pass. Repeated centers count once. The exact algebraic targets also admit a direct test. On turn boxes of radius $10^{-15}$ enclosing the roots, the first partial derivative lies in $(819780530,819780532)$ at $g$ and in $(-919377,-919376)$ at $(1-t,1-t^2)$. Thus neither target is stationary for its terminal potential. The certificates concern $U$ only.

### Weights, projection and recurrence (E1, E3)

At 256 observations and thickness $0.45$, the section score improves by a factor of $12.41753$ from the golden pair to the plastic pair. Using the actual coordinate radii of the unit-sphere embedding at $\chi=\pi/4$ changes the first weight to $\sqrt{1-0.45^2}\sin\chi$ and the factor to $14.16044$. The laboratory's sampled nonlocal distance after projection instead gives $0.92759$. That last figure is a reported estimate with a different domain and cutoff.

For the 12 equal half-open bins of the golden rotation, the 221 within-bin successive gaps over 233 points are $8,13,21$ with counts $75,128,18$. Put $a=8g-3$, $b=5-13g$, $h=1/12$. The only lags below 21 moving by less than $h$ are 8 and 13. The left interval $[0,h-a)$ returns in 8, the right interval $[b,h)$ in 13, and the middle in 21 by displacement $a-b$ [7]. This is a statement on interval returns. The full twelve-symbol sequence is not a binary Sturmian word.

## 8. Geometric scope and verification status

**One boundary, two surfaces (T3).** On the product torus in $S^3$,
$(\cos\chi\, e^{i\theta},\sin\chi\, e^{i\phi})$, constant angular velocities give intrinsic geodesics. For the mean curvature defined as the average of the principal curvatures, $\int(1+H^2)\,dA=\pi^2/(\sin\chi\cos\chi)$, minimized in this family at $\chi=\pi/4$. The general Willmore theorem has a wider scope [9].

Use the band $|s|\le\chi<\pi/2$ of Lawson's surface [8] with

$$
\Psi(s,\psi)=(\cos s\,e^{i\psi},\sin s\,e^{i\psi/2}),\qquad
 \nu=\frac{(i\sin s\,e^{i\psi}/2,-i\cos s\,e^{i\psi/2})}{G},\quad
 G^2=\cos^2s+\sin^2s/4.
$$

The metric is $ds^2+G^2d\psi^2$, and both diagonal second derivatives of $\Psi$ are orthogonal to $\nu$. Thus the band is minimal. The identification $(s,\psi)\sim(-s,\psi+2\pi)$ reverses $\nu$. The boundary at $s=\chi$ is intrinsically geodesic on the product torus, while its geodesic curvature magnitude in the band is

$$
|G'/G|=\frac{3\sin\chi\cos\chi}{4\cos^2\chi+\sin^2\chi}=\frac35
 \quad\text{at }\chi=\pi/4 .
$$

The half-angle frame returns in $4\pi$. An irrational rotation need not return then.

**Formal scope.** Lean 4.36.0 and Mathlib `fc4f59e5` check both theorems. The names below omit the `GoldenMobius` namespace. The Cusick corollary takes the classical bound and class membership as hypotheses. Sections 6--7 use separate integer interval certificates in `certify.py` for the local minima and nonstationary targets.

| **Result** | **Lean declarations** |
| --- | --- |
| A. Prefixes, transition | `arc_shift`, `fourth_value`, `critical_spec`, `transition` |
| B. Two exclusions | `by_square`, `by_mod3` |
| B. Attainment in the limit | `plastic_constant`, `cusick_corollary` |

[Proofs and reproduction files](https://github.com/luxeterna-lub/golden-mobius-paper4) · [Interactive specimen](https://fictosynth.com/mobius/)

**AI assistance and author contributions.** Kota Akima conceived the study, inspected the hardware runs and retains final responsibility for the work and release decisions. LUX (OpenAI ChatGPT) audited P0, derived Theorems A and B and prepared the initial Lean and Python checks. HIBIKI (Google Gemini) designed the carrier and independently checked the square identity in Section 4. Codex completed the Lean 4.36.0 proofs, ran the extended experiments and typeset the manuscript in LaTeX.

### Selected references

1. A. V. Prasad (1948). Note on a theorem of Hurwitz. *J. London Math. Soc.* 23, 169--171. [10.1112/jlms/s1-23.3.169](https://doi.org/10.1112/jlms/s1-23.3.169).
2. S. King, F. Beck and U. Lüttge (2004). On the mystery of the golden angle in phyllotaxis. *Plant, Cell & Environment* 27, 685--695, Table 1. [10.1111/j.1365-3040.2004.01185.x](https://doi.org/10.1111/j.1365-3040.2004.01185.x).
3. W. W. Adams. Simultaneous Diophantine approximations and cubic irrationals. *Pacific J. Math.* 30(1) (1969), 1--14. [10.2140/pjm.1969.30.1](https://doi.org/10.2140/pjm.1969.30.1). Simultaneous asymptotic Diophantine approximations to a basis of a real cubic number field. *J. Number Theory* 1(2) (1969), 179--194. [10.1016/0022-314X(69)90036-5](https://doi.org/10.1016/0022-314X%2869%2990036-5). The best two-dimensional Diophantine approximation constant for cubic irrationals. *Pacific J. Math.* 91(1) (1980), 29--30. [10.2140/pjm.1980.91.29](https://doi.org/10.2140/pjm.1980.91.29).
4. T. W. Cusick (1983). The two-dimensional Diophantine approximation constant. II. *Pacific J. Math.* 105, 53--67, Theorem 4 and pp. 64--65. [10.2140/pjm.1983.105.53](https://doi.org/10.2140/pjm.1983.105.53).
5. T. W. Cusick and S. Krass (1988). Formulas for some Diophantine approximation constants. *J. Austral. Math. Soc. Ser. A* 44, 311--323. [10.1017/S1446788700032122](https://doi.org/10.1017/S1446788700032122).
6. N. Chevallier (2002). [Best simultaneous Diophantine approximations of some cubic algebraic numbers](https://www.numdam.org/item/JTNB_2002__14_2_403_0/). *J. Théor. Nombres Bordeaux* 14, 403--414. [10.5802/jtnb.365](https://doi.org/10.5802/jtnb.365).
7. N. B. Slater (1967). Gaps and steps for the sequence $n\theta$ mod 1. *Proc. Cambridge Philos. Soc.* 63, 1115--1123. [10.1017/S0305004100042195](https://doi.org/10.1017/S0305004100042195).
8. H. B. Lawson, Jr. (1970). Complete minimal surfaces in $S^3$. *Ann. of Math.* 92, 335--374. [10.2307/1970625](https://doi.org/10.2307/1970625).
9. F. C. Marques and A. Neves (2014). Min-max theory and the Willmore conjecture. [*Ann. of Math.* 179, 683--782](https://annals.math.princeton.edu/2014/179-2/p06). [10.4007/annals.2014.179.2.6](https://doi.org/10.4007/annals.2014.179.2.6).
10. K. Briggs (2003). Some explicit badly approximable pairs. *J. Number Theory* 103(1), 71--76. [10.1016/S0022-314X(03)00104-5](https://doi.org/10.1016/S0022-314X%2803%2900104-5) (arXiv:math/0211143).
