# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Do weight-preserving isometries of stabilizer codes of distance greater than two extend?

## Original statement

    For every prime power $q$ and every positive length $n$, let $C,D\subseteq(\mathbb{F}_q^2)^n$ be trace-symplectically self-orthogonal additive codes. Suppose that both stabilizer codes have distance greater than two. Does every additive bijection $f\colon C\to D$ with $\operatorname{wt}(f(u))=\operatorname{wt}(u)$ for every $u\in C$ extend to a monomial transformation of the ambient space?
    
    More precisely, must there exist a permutation $\pi$ of the $n$ coordinates and matrices $\tau_i\in\operatorname{Sp}(2,q)=\operatorname{SL}(2,\mathbb{F}_q)$, one for each coordinate, such that
    $$
    (f(u))_i=\tau_i u_{\pi^{-1}(i)}
    \qquad\text{for every }u\in C\text{ and every }i?
    $$

## Source or original work

    Ali Assem Mahmoud, Minimal Counterexamples of the MacWilliams Extension Theorem for Stabilizer Codes, first arXiv version, 2026. Page twelve, section six dot two, item three, the question on distance and purity.

## Definitions and assumptions

    Write $q=p^e$ with $p$ prime and $e\ge 1$. The codes are additive subgroups, equivalently $\mathbb{F}_p$-linear subspaces. For labels $u_i=(a_i,b_i)$ and $v_i=(a_i',b_i')$, the pairing and weight are
    $$
    \langle u,v\rangle=\operatorname{Tr}_{\mathbb{F}_q/\mathbb{F}_p}\!\left(\sum_{i=1}^{n}(a_i b_i'-a_i'b_i)\right),
    \qquad
    \operatorname{wt}(u)=\#\{i:u_i\ne 0\}.
    $$
    The trace-symplectic dual $C^\perp$ consists of the labels orthogonal to every element of $C$. Self-orthogonality means $C\subseteq C^\perp$. For $C\subsetneq C^\perp$, distance greater than two means that every label in $C^\perp\setminus C$ has weight greater than two. For a self-dual code, use the stabilizer-state convention that every nonzero label in $C^\perp$ must have weight greater than two. Apply the same definitions to $D$.
