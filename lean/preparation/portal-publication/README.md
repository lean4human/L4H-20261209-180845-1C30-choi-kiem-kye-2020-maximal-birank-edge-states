# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Choi–Kiem–Kye Conjecture 6.4 on PPT edge states of maximal bi-rank

## Original statement

    For every integer $n\ge 3$, show that the open set of phase parameters for the construction in §6 is nonempty. Specifically, exhibit admissible $\alpha,\beta$ such that at the largest real root $\hat r>1$ of $\det D_n^{\alpha,\beta}(r)$ the constructed operator $\rho$ is a PPT entangled edge state and has
    $$
    \bigl(\operatorname{rank}\rho,\operatorname{rank}\rho^\Gamma\bigr)
        = (n^2-1,n^2-2n+3).
    $$
    The Lean target records a witness with a simple largest root and uses a nonzero positive operator as the representative of the state.

## Source or original work

    Jinwon Choi, Young-Hoon Kiem and Seung-Hyeok Kye, Entangled edge states of corank one with positive partial transposes, J. Math. Phys. 61, 062202 (2020), DOI 10.1063/1.5122836, arXiv:1903.10745v2. §6, p. 13, Conjecture 6.4. The construction is on pp. 10–11 and the discussion of openness is on p. 12.

## Definitions and assumptions

    The phase vectors $\alpha,\beta\in\mathbb C^n$ have $|\alpha_i|=|\beta_i|=1$, $\alpha_1=\beta_n=1$, and $\alpha_i^{-1}\alpha_j\ne\beta_i^{-1}\beta_j$ for all $1\le i<j\le n$. Form $\rho^\Gamma$ from the blocks (i)–(viii) on p. 10 of §6, with diagonal block $r I_n$ on $e_i\otimes e_i$. Use the first-factor partial transpose $\Gamma$ to form $\rho=(\rho^\Gamma)^\Gamma$. The matrix $D_n^{\alpha,\beta}(r)$ is the principal block of $\rho$ on those same diagonal basis vectors, given in §6(v) on p. 11.
    
    PPT means that both $\rho$ and $\rho^\Gamma$ are positive semidefinite. The edge criterion excludes nonzero $x,y\in\mathbb C^n$ with $x\otimes y\in\operatorname{im}\rho$ and $\overline{x}\otimes y\in\operatorname{im}\rho^\Gamma$. Dividing a nonzero positive semidefinite operator by its trace preserves both ranks and both ranges.
