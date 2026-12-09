# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Fokkink–Rust question on finitely many steps in a-Splythoff Nim

## Original statement

    Let $a\in\mathbb{Z}_{>0}$. For $a$-Splythoff Nim, list the nonzero $P$-positions as pairs $(x,y)$ with $0<x\le y$, in increasing order of $x$. A single-pile move connects any two distinct positions with the same smaller pile size, so each smaller pile size occurs at most once among the $P$-positions. For consecutive positions $(x,y)$ and $(x',y')$ in this order, take the step vector $(x'-x,y'-y)\in\mathbb{Z}^2$. Does the set of distinct step vectors have finite cardinality for every $a$?

## Source or original work

    Robbert Fokkink and Dan Rust, A Modification of Wythoff Nim, arXiv:1904.08339v2 (2019). §10, printed p. 19, Question, first sentence.

## Definitions and assumptions

    The two piles are interchangeable and either may be empty. In normal play the player without a legal move loses. A $P$-position is losing for the player to move. A single move removes a positive number of counters from one pile. A double move removes $r$ and $s$ counters from the respective piles, with $r,s>0$ and $|r-s|<a$. Each removal is bounded by the size of its pile. If a double move empties a pile, the player may split the remainder into two nonempty piles in the same move. The terminal position $(0,0)$ is omitted from the table.
