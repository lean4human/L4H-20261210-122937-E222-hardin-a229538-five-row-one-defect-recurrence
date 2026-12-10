# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin’s recurrence for five-row one-defect colorings (OEIS A229538)

## Original statement

    For each integer $n\ge 1$, let $a(n)$ count the $5\times n$ arrays with entries in $\{0,1,2\}$ that satisfy the following conditions. Two cells form a bond when their columns are consecutive and their row indices differ by at most one. Exactly one bond has equal entries at its two cells. When the array is read row by row from top to bottom and from left to right within each row, the distinct colors appear for the first time in the order $0,1,2$, stopping after the last color used.
    
    Does Hardin’s empirical recurrence hold for every integer $n\ge 23$?
    
    $$
    \begin{aligned}
    a(n)={}&12a(n-1)+26a(n-2)-566a(n-3)\\
    &-123a(n-4)+8804a(n-5)-4121a(n-6)\\
    &-59620a(n-7)+55115a(n-8)+183692a(n-9)\\
    &-256127a(n-10)-211910a(n-11)+498819a(n-12)\\
    &-48036a(n-13)-371692a(n-14)+214008a(n-15)\\
    &+43848a(n-16)-64656a(n-17)+8640a(n-18)\\
    &+5184a(n-19)-1296a(n-20).
    \end{aligned}
    $$

## Source or original work

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences, A229538 (entry dated 25 September 2013), FORMULA (“Empirical”), sequence description and OFFSET. Bibkey hardin2013a229538.

## Definitions and assumptions

    Bonds are horizontal or run in either diagonal direction between adjacent columns, with both cells in the array. The recurrence is an equality over $\mathbb{Z}$.
