# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Lee–Yang radius above one for ground states of phase-shifted EPR-like Hamiltonians

## Original statement

    For $z\in\mathbb C$, define the two-qubit operator
    $$
    h(z)=\lvert 00\rangle\langle 00\rvert+z\lvert 11\rangle\langle 00\rvert
    +\overline z\lvert 00\rangle\langle 11\rvert+|z|^2\lvert 11\rangle\langle 11\rvert .
    $$
    For $e=\{p,q\}$, let $h_e(z)$ act as $h(z)$ on the qubits at $p,q$ and as the identity on the others. Set
    $$
    H_s(\theta)=-\sum_{e\in E}h_e\bigl(s e^{i\theta_e}\bigr).
    $$
    Let $P_{\min}$ be the orthogonal projector onto the eigenspace of the smallest eigenvalue of $H_s(\theta)$, and set $v=P_{\min}\lvert 0^n\rangle$. The paper shows that $v\ne 0$ and chooses the ground state by normalizing this vector. A nonzero scalar factor leaves the zeros of its generating polynomial unchanged. Use the computational-basis coefficients $v_x=\langle x\mid v\rangle$ to define
    $$
    f_v(w)=\sum_{x\in\{0,1\}^{V}}v_x\prod_{\{p\in V:x_p=1\}}w_p .
    $$
    For every graph, parameter and edge-phase assignment above, does there exist a real $r>1$ such that $f_v(w)\ne 0$ for every $w\in\mathbb C^{V}$ satisfying $|w_p|<r$ for all $p\in V$?
    
    This is the strict radius bound in the phase-shifted extension of Conjecture One. The conjecture also proposes the exact radius $s^{-1/2}$ for $0<s<1$, meaning zero-freeness on the open polydisk of that radius and failure of zero-freeness on every larger open polydisk.

## Source or original work

    Benjamin Wong, Sergey Bravyi, David Gosset and Yinchen Liu, Lee-Yang tensors and Hamiltonian complexity (2026). Section Five point Six, page twenty-six, the open question after Equation Seventy-seven and the two-qubit discussion.

## Definitions and assumptions

    Let $G=(V,E)$ be a finite connected simple graph with $n=|V|\ge 2$. Use one qubit at each vertex, take $0\le s<1$, and choose an angle $\theta_e\in[0,2\pi)$ independently for each edge $e\in E$.
