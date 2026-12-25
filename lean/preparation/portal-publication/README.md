# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Unique representations with two fourth powers and two squares

## Original statement

    For each nonnegative integer $n$, let $r(n)$ count the ordered quadruples $(a,b,c,d)$ of nonnegative integers satisfying
    $$n=a^4+b^2+\frac{c^4+d^2}{25}.$$
    
    If $r(n)=1$, must either $n=0$ or $n=16^k m$ for some integer $k\ge 0$ and some $m\in\{7,8,23,44,47\}$?

## Source or original work

    Zhi-Wei Sun gave the counts and posed the two questions. JeremyDevs formalized the counting rule and eltociear separated the two claims. The scaling observation is due to kimihiro64. Smaran Reddy Damugatla reports a finite existence check.

## Definitions and assumptions

    The fraction is exact, so $25\mid c^4+d^2$. Zero is allowed in every position. The notation $r(n)$ denotes the source count $a(n)$.
