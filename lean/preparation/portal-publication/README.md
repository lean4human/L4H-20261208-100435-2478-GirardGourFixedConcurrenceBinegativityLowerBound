# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Girard and Gour’s Fixed-Concurrence Lower Bound on Two-Qubit Binegativity

## Original statement

    Let $\sigma$ be a two-qubit density matrix and let $\Gamma$ denote partial transpose on the second qubit, so $(\sigma^\Gamma)_{ij,kl}=\sigma_{il,kj}$. For a Hermitian matrix $X$, write $X_-$ for its positive semidefinite negative part. Define
    $$
    N(\sigma)=2\operatorname{Tr}[(\sigma^\Gamma)_-],\qquad
    N_2(\sigma)=\operatorname{Tr}[(\sigma^\Gamma)_-]+2\operatorname{Tr}[(((\sigma^\Gamma)_-)^\Gamma)_-].
    $$
    Let $C$ be the standard two-qubit concurrence. On a unit vector $\psi$ it is $2|\psi_{00}\psi_{11}-\psi_{01}\psi_{10}|$. On a mixed state it is the infimum of the weighted average of this quantity over finite pure-state decompositions.
    
    For $c\in[0,1]$ set
    $$
    \nu_c=\sqrt{(1-c)^2+c^2}-(1-c),\qquad
    B(c)=\frac{\nu_c}{2}\left(1+\frac{c}{\sqrt{(1-c)^2+c^2}}\right).
    $$
    Equation (5) gives $\nu_{C(\sigma)}\le N(\sigma)$, with $\nu_c$ the minimum negativity at concurrence $c$. Girard and Gour conjecture after Eq. (7) that every two-qubit density matrix satisfies
    $$
    B(C(\sigma))\le N_2(\sigma).
    $$
    The paper gives the attaining family in Eq. (6),
    $$
    \sigma_c=c|\phi^+\rangle\langle\phi^+|+(1-c)|10\rangle\langle10|,\qquad
    |\phi^+\rangle=(|00\rangle+|11\rangle)/\sqrt{2}.
    $$
    For every $c\in[0,1]$ these density matrices satisfy $C(\sigma_c)=c$, $N(\sigma_c)=\nu_c$, and $N_2(\sigma_c)=B(c)$ by Eqs. (5)–(7). Thus the proposed universal inequality makes $B(c)$ the exact minimum binegativity at fixed concurrence $c$.

## Source or original work

    Mark W. Girard and Gilad Gour, The binegativity of two qubits, arXiv:1701.02724v3 (10 February 2017), DOI 10.48550/arXiv.1701.02724. arXiv:1701.02724v3, printed and PDF p. 2, paragraph immediately after Eq. (7), Fig. 1, and Eqs. (5)–(7).

## Definitions and assumptions

    $\sigma$ is an arbitrary positive semidefinite complex $4\times4$ matrix of trace one, with indices in $\{0,1\}^2$. The attaining family is indexed by every $c\in[0,1]$.
