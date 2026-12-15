# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    One missing bit and Stirling numbers of the second kind (OEIS A329369, Conjecture 5)

## Original statement

    Does the following identity hold for every triple of integers $n,m,p$ with $n>2$, $m\ge 0$, and $0<p<n-1$?
    
    $$
    \begin{aligned}
    a\bigl(2^m(2^n-2^p-1)\bigr)
     &= \sum_{i=1}^{n} i!\,i^m\,(-1)^{n-i}\, C_{n,p}(i),\\
    C_{n,p}(i)
     &= (i-p+1)S(n,i)-S(n-p,i-p)\\
     &\quad + \sum_{j=0}^{p-2}
           \frac{(p-j-1)S(n-p,i-j)}{j!}
           \left(\sum_{k=0}^{j}(i-k)^p\binom{j}{k}(-1)^k\right).
    \end{aligned}
    $$

## Source or original work

    Mikhail Kurkov, OEIS A329369. Conjecture 5 was contributed on 23 January 2023. Revision 239, FORMULA, line 33. The contribution begins on line 29.

## Definitions and assumptions

    For a nonnegative integer $q$, let $b_r$ be its bit at position $r$, counting from zero at the right. Take a positive integer $M$ with $q<2^{M-1}$. The term $a(q)$ counts the permutations $\sigma$ of $\{1,\ldots,M\}$ whose strict excedance set $\{s:\sigma(s)>s\}$ is exactly $\{M-r:1\le r<M,\ b_{r-1}=1\}$. This count is independent of the choice of $M$. Increasing $M$ by one adds a leading zero, so the new first position is fixed and can be deleted. In particular $a(0)=1$.
    
    For $u,v\ge 0$, $S(u,v)$ is the Stirling number of the second kind, counting partitions of a set of size $u$ into $v$ nonempty blocks. It has $S(0,0)=1$, $S(u,0)=0$ for $u>0$, and $S(u,v)=0$ for $v>u$. For $u\ge 0$ and $v<0$, use $S(u,v)=0$ as in the source. All sum limits are inclusive, and the sum over $j$ is empty at $p=1$. Subtraction inside the formula is signed, and division by $j!$ is in $\mathbb Q$.
