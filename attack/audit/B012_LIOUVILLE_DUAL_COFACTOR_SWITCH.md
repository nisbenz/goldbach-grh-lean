# B-012 - the range of the complementary cofactor

Research note for issue #9, based on main at commit 150e0e624c9c4a10f34b821716b8aa974871ab78. The local Python checks compare finite rational coefficients. The general bounds below are paper derivations. No Lean verdict or change of blocker status is claimed.

The [existing mixed-divisor audit](B012_LIOUVILLE_MIXED_DIVISOR_SWITCH.md) already writes \(p=t-dr\). Consider the further expansion \(d=em\) suggested for the surviving prime sum. Its large-\(e\) tail admits an elementary bound. In the small-\(e\) part, even \(e=1\) allows \(r/\sqrt N\) to be arbitrarily large. The missing estimate concerns the signed sum over actual primes at each target.

## The exact change of variables

Let \(I=[u,v]\) be an integer interval and \(1\le D<2M\) integers. In the unit part of the mixed sum, keep primes \(p\in I\), \(D<d\), \(M\le dk\le2M\), \((d,kt)=1\). The unswitched coefficient on each admissible pair \((d,k)\) is
\[
  \frac{\mu(d)d\,\mu^2(k)}{\varphi(d)\varphi(k)}.
\]
Expand \(d/\varphi(d)=\sum_{e\mid d}\mu^2(e)/\varphi(e)\). For each nonzero summand set \(m=d/e\), \(r=(t-p)/d\). The new indices satisfy
\[
 D<em,\quad M\le emk\le2M,\quad (em,kt)=(e,m)=1,\qquad
 \left\lceil\frac{t-v}{em}\right\rceil\le r\le
 \left\lfloor\frac{t-u}{em}\right\rfloor .
\]
Keep \(p=t-emr\) prime. The signed coefficient is
\(\mu(e)\mu(m)\mu^2(k)/(\varphi(e)\varphi(k))\).
The factor \(\mu^2(e)\) from the expansion is redundant after multiplication by \(\mu(e)\). Recover the original **marked** term from \(d=em\) and \(p=t-emr\). A single original unmarked term can produce several marked terms. Any prime weight \(w(p)\), including the original exponential phase, is preserved. When \(t\) is even, \(t>2\), and \(v-t<D\), the prime terms have \(r\ge1\). The signed interval above works without that size condition.

## An admissible family with unbounded switched modulus

For a small example take \(N=t=360,\ M=\sqrt{360},\ D=\sqrt{360}/\log 360\). The indices \(d=11,\ k=2,\ p=19,\ e=1\) give \(q=22\in[M,2M]\) and \(360-19=11\cdot31\). Here \(r=31>\sqrt{360}\), both Möbius weights are nonzero, and \((d,kt)=1\).

More generally fix any \(B>0\) in \(D=\sqrt N/(\log N)^B\). Choose any odd prime \(k\ge3\) and then an arbitrarily large prime \(d>k^2\). By Bertrand's postulate choose a prime \(d<p<2d\). Set
\[
 r=(k^2-2)d,\qquad N=t=dr+p,\qquad M=\sqrt N,\qquad q=kd,\qquad e=1.
\]

* \(N\) is even and \(N<k^2d^2\le4N\). Thus the original denominator \(q\) lies in the stated dyadic interval.
* \(d^3>N\), so \(N^{1/3}<p<N\). Both \(d,k\) are distinct primes, \((d,kt)=1\), and \((r,t)=1\) since every prime factor of \(r\) is at most \(d<p\).
* For fixed \(k,B\), take \(d\) so large that \((\log N)^B>k\). Then \(D<d\).
* Since \(\sqrt N<kd\), \(r/\sqrt N>(k^2-2)/k>k-1\).

Taking \(k\) arbitrarily large rules out any absolute bound \(er\le C\sqrt N\) on all these rows, already with \(e=1\). The construction concerns the support only. It gives no lower bound on the total signed prime sum. At fixed \(k\), the elementary estimate \(r\ll k\sqrt N\) remains consistent with the construction.

## Bounding the large-\(e\) tail in absolute value

Write \(Y=v-u\), let \(E\ge1\) be an integer, \(K=\lfloor2M/(D+1)\rfloor\), \(H_K=\sum_{k=1}^K1/k\) (zero if \(K=0\)), and assume \(|w(p)|\le1\). Let \(T_{>E}^{\rm abs}\) be the sum of the absolute values of the expanded terms with \(e>E\), before cancellation. Then
\[
 T_{>E}^{\rm abs}\le \frac{4 C^2(Y+M)H_K}{E},
 \qquad
 C=\sum_{j\ge1}\frac{\mu^2(j)}{j\varphi(j)}
 =\prod_\ell\left(1+\frac{1}{\ell(\ell-1)}\right)\le \exp(1)<3 ,
\]
where the product is over primes. The product bound follows from \(\log(1+x)\le x\) and \(\sum_{n\ge2}1/(n(n-1))=1\).

1. For fixed \(k\), put \(T=M/k\). At most \(1+Y/T\) integers of \(I\) lie in a given progression modulo \(d\ge T\). At most \(2T/e\) positive multiples of \(e\) are available for \(d\le2T\). Dropping all unit and primality restrictions gives
\[
 T_{>E}^{\rm abs}\le 2(Y+M)
 \left(\sum_{k\le K}\frac{1}{\varphi(k)}\right)
 \sum_{e>E}\frac{1}{e\varphi(e)} .
\]
2. Expanding \(n/\varphi(n)\) by divisors gives \(\sum_{n\le x}n/\varphi(n)\le Cx\) and \(\sum_{k\le K}1/\varphi(k)\le C H_K\).
3. Using \(n^{-2}=\int_n^\infty 2x^{-3}\,dx\) with the first estimate gives \(\sum_{e>E}1/(e\varphi(e))\le2C/E\). Combining yields the bound.

In the original window \(Y=O(N),\ M\asymp\sqrt N,\ K=O((\log N)^B)\). Choosing \(E=\lceil(\log N)^{A+1}\rceil\) for fixed \(A>0\) gives \(T_{>E}^{\rm abs}=O_{A,B}(N/(\log N)^A)\), uniformly in the target and the unit-modulus twist. The argument bounds the large-\(e\) tail of the prime term before multiplication by the outer analytic factors. For \(e\le E\), the remaining progression still carries \(\mu(m)\) at \(m=(t-p)/(er)\). A bound on ordinary unweighted prime progressions alone does not establish the required signed center-minus-window estimate.

## Reproduce the finite checks

Run from the repository root using Python 3.

~~~sh
python attack/src/check_liouville_dual_cofactor_switch.py
~~~

The script compares each prime's rational coefficient from two independent loop orders. This covers every choice of complex twist on those finite inputs without rounding. It also checks the large-\(e\) inequality with rational arithmetic using \(4C^2<36\), empty sums, endpoints, and four members of the family. The six targets are \(360,1024,2310,4096,8192,10000\); the finite tests deliberately include primes slightly above the target to exercise the signed endpoint. There are 13,754 expanded nonzero terms, including 2,738 with \(e=1\) and \(r^2>t\). Counts refer to terms with multiplicity, across the six selected targets.

[Bertrand's postulate, Stanford lecture notes](https://math.stanford.edu/~ksound/Math155W10/Bertrand.pdf) — [Bombieri-Vinogradov, Theorem 20.2](https://websites.umich.edu/hlm/math775/ch20.pdf)