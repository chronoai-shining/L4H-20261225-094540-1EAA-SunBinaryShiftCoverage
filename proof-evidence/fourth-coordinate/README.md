# No fixed bound on the fourth-power coordinate

For any nonnegative bound $B$, there is an arithmetic progression of positive inputs on which every representation in [Sun’s two-shift conjecture](https://github.com/oeis/oeisdata/blob/1e1949b90910bdfb004d00629912506087e5a27a/seq/A349/A349957.seq#L5-L6) requires $x>B$.

For each choice of $x\le B$ and either shift, select a distinct prime $p>60$ with Jacobi symbol $\left(\frac{-60}{p}\right)=-1$. Impose the congruence $60n-60x^4-11\cdot16^w\equiv p\pmod {p^2}$. If the difference were $60y^2+z^2$, divisibility by $p$ would force $p$ to divide both square coordinates and give divisibility by $p^2$. The Chinese remainder theorem combines the input congruences. Arbitrarily large eligible primes follow from the Jacobi symbol of $240B!-1$ and prime factorization.

Lean also checks a smaller explicit progression $n\equiv 783291916\pmod {842682841}$ using the primes $7,11,13,29$. Every representation on this progression needs $x\ge2$. Its least positive input is represented by $(x,y,z,w)=(2,27757,27757,0)$.

Compile `SunBinaryCoverageBounds.lean` and `SunBinaryCoverageAudit.lean` with Lean 4.35.0 and the admitted Mathlib revision. Lean checked the proof at trust level zero, and `leanchecker` replayed it. Sun’s unrestricted conjecture remains open.
