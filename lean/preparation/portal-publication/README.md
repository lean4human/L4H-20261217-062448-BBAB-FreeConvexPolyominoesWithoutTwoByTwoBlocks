# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Free convex polyominoes with no square of four cells

## Original statement

    Prove for every integer $k\ge0$ that $a_{k+1}+P_k=2^k+2^{\lfloor k/2\rfloor}$.

## Source or original work

    TOPP points to OEIS A204804. The formula is the residue-class version of Andrei Zabolotskii’s conjecture there.

## Definitions and assumptions

    Count $n=k+1$ edge-connected unit squares up to translation, rotation and reflection. Require every occupied row and column to be an interval and forbid a full $2\times2$ block. Write $a_n$ for the count. Write $k=4q+r$ with $0\le r<4$ and put $P_k=4q^3+(q^2+4q+1,4q^2+5q+2,7q^2+8q+4,10q^2+12q+6)_r$, numbering the four entries from zero.
