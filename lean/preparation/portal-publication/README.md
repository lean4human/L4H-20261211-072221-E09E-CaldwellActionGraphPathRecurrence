# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Caldwell and coauthors’ conjecture on the per-label action graph path recurrence

## Original statement

    Consider the super Catalan action graph sequence defined below. For natural numbers $\ell,v,n$, let $K_{\ell,v,n}$ count the directed paths of length $\ell$ in $G_n$ that start at any vertex labeled $v$ and end at any vertex labeled $n$.
    
    Prove or disprove the following identity for every $n,\ell,v\in\mathbb{N}$ with $\ell\ge 1$ and $\ell+v\le n+1$:
    $$
    K_{\ell,v,n+1}=\sum_{i=0}^{n+1-\ell-v}\frac{2}{2^i}K_{\ell-1+i,v,n}.
    $$
    In positive-length rows with $\ell+v>n+1$, the path count is zero and the corresponding sum has no terms. The conjecture concerns the positive-length recurrence, including the stage $n=0$.

## Source or original work

    Drew Caldwell, Ali Cochran, Nathan Glisson, Bryce Jennings, Katy McDicken, Luke Proctor, Sarah Klanderman and Amelia Tebbe, Catalan Number Sequences and Generalized Action Graphs, arxiv:2507.22719v1, July 2025. Conjecture Five dot Five on page seventeen, with the positive-length restriction explained on page sixteen and the graph and table definitions on pages fifteen and sixteen.

## Definitions and assumptions

    The natural numbers include zero. The graphs are the following fixed inductively constructed directed rooted trees.
    
    - $G_0$ consists of a single vertex labeled $0$.
    - Given $G_n$, for each vertex $x$ in this old graph and each $r\in\{0,\ldots,n\}$ let $p_n(x,r)$ be the number of directed paths of length $r$ from $x$ to vertices labeled $n$ in $G_n$. Form $G_{n+1}$ by retaining all old vertices and edges and adjoining
      $$
      p_n(x,r)\frac{2}{2^r}
      $$
      distinct new vertices labeled $n+1$, each with a directed edge from $x$, for each such pair $x,r$. All these counts are computed in $G_n$ before any new vertices are adjoined. Repeated isomorphic child subtrees represent distinct vertices.
    - A zero-length path stays at its starting vertex. All directed edges go from a parent to a child and strictly increase the vertex label, so a path from label $v$ to label $n+1$ of length $\ell$ can occur only if $v+\ell\le n+1$. Counts on both sides of the identity are taken over every applicable starting and ending vertex, with the weights interpreted in $\mathbb{Q}$.
    
    The fixed growth construction has integral attachment counts. The identity is asserted for the specified graphs, with no hypothesis that the weighted total conjecture or the generalized action graph axioms hold.
