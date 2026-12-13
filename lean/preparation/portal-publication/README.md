# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Blattner’s Conjecture on Quadratic and Cubic Matching Polynomials

## Original statement

    Prove that exactly $3\cdot 2^{K-1}$ ordered sign sequences $s$ have $\deg D_s=2$, and that no ordered sign sequence has $\deg D_s=3$. Consequently, zero never has algebraic multiplicity $m-6$ for any matrix $T_m(u)$ in this family.

## Source or original work

    Marcel Blattner (2026), Nilpotent tridiagonal matrices with entries restricted to minus one, zero and one. First arXiv version, page 13, Conjecture Five dot Three, restated in Question 2 on page 14.

## Definitions and assumptions

    Let $K\ge 4$ be an integer and set $m=2^K-1$. For each $s=(s_1,\ldots,s_{m-1})\in\{-1,1\}^{m-1}$, define $D_s=D_m$ in $\mathbb Z[x]$ by
    $$D_0=D_1=1,\qquad D_j=D_{j-1}+s_{j-1}xD_{j-2}\quad(2\le j\le m).$$
    
    For $u=(u_1,\ldots,u_{m-1})\in\{1,\mathrm i\}^{m-1}$, where $\mathrm i^2=-1$, let $T_m(u)$ be the complex tridiagonal matrix with zero diagonal, superdiagonal $u$ and subdiagonal $-u$. Its associated sign sequence satisfies $s_j=u_j^2$. The algebraic multiplicity of zero is its multiplicity as a root of $\det(\lambda I-T_m(u))$.
