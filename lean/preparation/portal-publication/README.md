# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Fukai–Yoshida–Katsura conjecture on generic coprimality after simplicial clique deletion

## Original statement

    Let $G$ be a finite simple graph that is claw-free and even-hole-free, and let $K_s$ be a simplicial clique of $G$. For a real coupling vector $b=(b_j)_{j\in V(G)}$ and $U\subseteq V(G)$, define
    $$
    P_{G[U],b}(x)=
    \sum_{\substack{S\subseteq U\\S\text{ independent in }G}}
    (-x)^{|S|}\prod_{j\in S}b_j^2.
    $$
    Write $P_{G,b}=P_{G[V(G)],b}$ and $G\setminus K_s=G[V(G)\setminus K_s]$. For every such pair $(G,K_s)$, does there exist a nonzero polynomial $Q\in\mathbb R[t_j:j\in V(G)]$ such that for every $b\in\mathbb R^{V(G)}$ with $Q(b)\ne 0$, the polynomials $P_{G,b}$ and $P_{G\setminus K_s,b}$ have no common zero in $\mathbb C$?

## Source or original work

    Kohei Fukai, Hironobu Yoshida and Hosho Katsura, Dissipative free fermions in disguise, arXiv:2603.22163v1 (23 March 2026). DOI 10.48550/arXiv.2603.22163. Printed and PDF p. 7, the opening sentence of note [80]. It refers to the common-root exclusion for $P_G$ and $P_{G\setminus K_s}$ immediately after Eq. (26). Eq. (7) and the simplicial-clique definition are on p. 3. Note [63] on p. 6 discusses generic couplings in terms of excluding fine-tuned degeneracies.

## Definitions and assumptions

    An independent set has pairwise nonadjacent vertices. A claw is an induced $K_{1,3}$. An even hole is an induced even cycle of length at least four. A clique $K_s$ is simplicial when $N_G[j]\setminus K_s$ is a clique for every $j\in K_s$, where $N_G[j]$ denotes the closed neighborhood of $j$. The graph class includes disconnected graphs. Here generic couplings mean couplings outside the zero set of a nonzero real polynomial chosen for the fixed graph and clique.
