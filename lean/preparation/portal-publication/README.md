# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Abdelkhalek et al.’s Conjecture V.6 on Rényi entropy pairs of product states

## Original statement

    Suppose two orthonormal-basis measurements on a finite bipartite quantum system have overlap matrix $U=U_1\otimes U_2$. For each fixed pair of Rényi orders $\alpha,\beta\in[1/2,\infty]$ and every joint density state $\rho$, does there exist a product of local density states $\sigma_1\otimes\sigma_2$ such that
    
    $$
    \bigl(H_\alpha(p_X^\rho), H_\beta(p_Y^\rho)\bigr)
    =
    \bigl(H_\alpha(p_X^{\sigma_1\otimes\sigma_2}), H_\beta(p_Y^{\sigma_1\otimes\sigma_2})\bigr).
    $$

## Source or original work

    Kais Abdelkhalek, René Schwonnek, Hans Maassen, Fabian Furrer, Jörg Duhme, Philippe Raynal, Berthold-Georg Englert and Reinhard F. Werner, Optimality of entropic uncertainty relations, arXiv:1509.00398v1 (1 September 2015). §V.E, Conjecture V.6, p. 20. See §II, eqs. (6)–(7), p. 4 for the entropy orders and pair map.

## Definitions and assumptions

    The two complex factor spaces have arbitrary positive dimensions $d_1,d_2$, and $U_1,U_2$ are arbitrary unitaries of those sizes. For the measurement bases $X=(x_i)$ and $Y=(y_j)$, use the overlap $U_{ij}=\langle x_i,y_j\rangle$ and the outcome laws $p_X^\rho(i)=\langle x_i,\rho x_i\rangle$ and $p_Y^\rho(j)=\langle y_j,\rho y_j\rangle$. A density state is positive semidefinite with trace one and may be pure or mixed. For finite $a\ne1$, $H_a(p)=\log(\sum_i p_i^a)/(1-a)$. Use Shannon entropy $H_1(p)=-\sum_i p_i\log p_i$ with $0\log0=0$ and min-entropy $H_\infty(p)=-\log\max_i p_i$. Use the same logarithm base throughout.
