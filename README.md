# Free convex polyominoes with no square of four cells

## Original statement

Prove for every integer $k\ge0$ that $a_{k+1}+P_k=2^k+2^{\lfloor k/2\rfloor}$.

## Source or original work

TOPP points to OEIS A204804. The formula is the residue-class version of Andrei Zabolotskii’s conjecture there.

## Definitions and assumptions

Count $n=k+1$ edge-connected unit squares up to translation, rotation and reflection. Require every occupied row and column to be an interval and forbid a full $2\times2$ block. Write $a_n$ for the count. Write $k=4q+r$ with $0\le r<4$ and put $P_k=4q^3+(q^2+4q+1,4q^2+5q+2,7q^2+8q+4,10q^2+12q+6)_r$, numbering the four entries from zero.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Counting Polyominoes

https://raw.githubusercontent.com/edemaine/topp/a60f0f12450cbb508a86c6608fe88c4dc8774553/Problems/P.000037

File SHA-256: 2adc145af6f3aa6d52bb409ae407edd5dd87185fa923755bccac5a376225549a

Problem 37, Related Open Problems, restricted shapes in A204804

There are many related problems involving 
polyominoes with restricted geometric shapes (e.g., \cite{s-oeis-A204804}),
