# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Do clique-expanded flag graphs exhaust the regular graphs with the same degree and maximum geodesic multiplicity?

## Original statement

    For every $k$ and $K$ for which the construction is defined, is every finite connected simple graph $H$ that is regular of degree $k+K-1$ and has maximum geodesic multiplicity $K$ isomorphic to the expanded flag graph $G_K(\mathcal D')$ of some finite symmetric $2$-$(v,k,1)$ design $\mathcal D'$?

## Source or original work

    Carlos E. Frasser, From Projective Planes to Symmetric Designs, arXiv:2612.17499v1 (2026). Section 6.4, third item, printed and PDF page 20.

## Definitions and assumptions

    Let $k\ge 3$ and $K\ge 1$ be integers, and assume that a finite symmetric $2$-$(v,k,1)$ design exists, where $v=k(k-1)+1$. The design has $v$ points and $v$ blocks. Every block has $k$ points, every point belongs to $k$ blocks, two distinct points share exactly one block, and two distinct blocks meet in exactly one point. In $G_K(\mathcal D')$, replace each point by a clique of size $K$. Join each flag to all vertices of its point clique. Join any two distinct flags in the same block. These are all the edges. Maximum geodesic multiplicity is the maximum count of shortest paths over distinct nonadjacent pairs of vertices. Equality to $K$ requires both the upper bound and a pair attaining it.
