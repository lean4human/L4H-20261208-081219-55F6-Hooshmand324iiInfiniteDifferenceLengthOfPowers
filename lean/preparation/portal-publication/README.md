# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hooshmand’s Problem 3.24(ii) on the Infinite Difference Length of Fixed-Base Powers

## Original statement

    Fix an integer $k\ge 2$ and let $A[k]=\{k^m:m\in\mathbb{N}\}$, where $\mathbb{N}$ includes zero. For a set $S\subseteq\mathbb{Z}$ define its iterated differences by
    $$
    \operatorname{Dif}^0(S)=S,\qquad
    \operatorname{Dif}^{n+1}(S)=\{b-a:a,b\in\operatorname{Dif}^n(S)\}.
    $$
    Write $\operatorname{Dif}^{\infty}(S)=\bigcup_{n\ge 1}\operatorname{Dif}^n(S)$. The infinite difference length of $S$ is infinite if every finite iterate, including the zeroth, differs from this union.
    
    For every $k\ge 2$, is the infinite difference length of $A[k]$ infinite, and does $\mathbb{Z}=\langle A[k]\rangle^{(\infty)}$ hold in Hooshmand’s notation? The second clause means that adjoining zero gives
    $$
    \operatorname{Dif}^{\infty}(A[k]\cup\{0\})=\mathbb{Z},
    $$
    and every finite iterate of $A[k]\cup\{0\}$ differs from this union.

## Source or original work

    Mohammad Hadi Hooshmand, Subindices and subfactors of infinite groups and numbers, arXiv:2604.08724v1 (9 April 2026), DOI 10.48550/arXiv.2604.08724. Section 3.1, p. 24, Problem 3.24(ii). Definitions in Section 1, pp. 1–2.

## Definitions and assumptions

    $k\in\mathbb{Z}$ and $k\ge 2$. All differences are taken in $\mathbb{Z}$.
