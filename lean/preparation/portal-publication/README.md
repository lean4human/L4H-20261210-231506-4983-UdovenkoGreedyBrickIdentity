# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Udovenko’s greedy-brick identity for OEIS A395531

## Original statement

    Prove that every positive row gets a first brick and that, for every integer $m\ge 1$,
    
    $$a(a(m))=\frac{a(m)\bigl(a(m)+3\bigr)}{2}-m.$$
    
    Equivalently, whenever $n=a(m)$, the first brick of row $n$ has length $\frac{n(n+3)}{2}-m$.

## Source or original work

    OEIS A395531, revision 30. Aleksei Udovenko’s conjecture comment dated May 7, 2026. Christian Perfect contributed the sequence entry.

## Definitions and assumptions

    Start with an empty first quadrant and place unit-height bricks of lengths $1,2,3,\ldots$ in order. Place each brick as far left as possible on the highest row on which it fits with full support and without overlap. The floor supports the bottom row. Equivalently, test the new top row first, then the existing rows from top to bottom. In an existing row the brick is appended at its right edge. It fits if the new right edge lies within the row immediately below, and it always fits on the floor. Number the rows from the bottom starting at one and let $a(m)$ be the length of the first brick in row $m$.
