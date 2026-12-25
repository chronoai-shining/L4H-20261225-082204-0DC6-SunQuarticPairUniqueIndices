# Unique representations with two fourth powers and two squares

## Original statement

For each nonnegative integer $n$, let $r(n)$ count the ordered quadruples $(a,b,c,d)$ of nonnegative integers satisfying
$$n=a^4+b^2+\frac{c^4+d^2}{25}.$$

If $r(n)=1$, must either $n=0$ or $n=16^k m$ for some integer $k\ge 0$ and some $m\in\{7,8,23,44,47\}$?

## Source or original work

Zhi-Wei Sun gave the counts and posed the two questions. JeremyDevs formalized the counting rule and eltociear separated the two claims. The scaling observation is due to kimihiro64. Smaran Reddy Damugatla reports a finite existence check.

## Definitions and assumptions

The fraction is exact, so $25\mid c^4+d^2$. Zero is allowed in every position. The notation $r(n)$ denotes the source count $a(n)$.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Sun on two fourth powers and two squares with denominator twenty-five

https://raw.githubusercontent.com/oeis/oeisdata/1e1949b90910bdfb004d00629912506087e5a27a/seq/A349/A349942.seq

Paper 6b2d9755a3bf4a321ae908a3 / 3 / root

SHA-256: 2dbcaebd21451e31f095464fd66660a890d5ff1b9d8a983a5468576711672ce8

Zhi-Wei Sun, OEIS A349942, revision thirteen, lines five and six, second part of the conjecture on line six.

%N A349942 Number of ways to write n as a^4 + b^2 + (c^4 + d^2)/25 with a,b,c,d nonnegative integers.
%C A349942 Conjecture: a(n) > 0 for all n >= 0, and a(n) = 1 only for n = 0, 16^k*m (k = 0,1,2,... and m = 7, 8, 23, 44, 47).
