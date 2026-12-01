# Five additional responses to LeftToSolve problems

Prepared for **@diam5752**, 1 December 2026, with ChatGPT/Codex (GPT-6 Astra Pro).

This collection contains proposed statements, complete Lean proofs, and mathematical explanations for five distinct MathOverflow questions listed on LeftToSolve. The original, earlier problem `mo-138605` is not counted here.

## Results

| Problem | Proved response | Files |
|---|---|---|
| [MO 436469: Transcendence measure](https://mathoverflow.net/questions/436469) | The stated approximation condition, for positive integers n, holds exactly for real transcendental numbers. Uniform choices of the constants on an interval admit Liouville counterexamples to a common positive lower bound. | [Statement](../statements/mo-436469.lean), [complete proof](../proofs/mo-436469.lean), [explanation](mo-436469.md) |
| [MO 297662: Functional Taylor expansion for differential entropy](https://mathoverflow.net/questions/297662) | The exact remainder is minus relative entropy. A quadratic bound requires additional control; for every Gaussian smoothing with positive variance of a compactly supported probability density, a sequence of positive, normalized, integrable perturbations violates every local unweighted L2 quadratic constant. | [Statement](../statements/mo-297662.lean), [complete proof](../proofs/mo-297662.lean), [explanation](mo-297662.md) |
| [MO 39063: Order of the Jacobi method](https://mathoverflow.net/questions/39063) | For the actual maximal-pivot Jacobi method on an n-by-n Hermitian matrix with simple spectrum, n≥3 and N=n(n−1)/2, the eventual quadratic estimate holds after N−1 steps. This gives R-order at least 2^(1/(N−1)), strictly improving the bound asked about. | [Statement](../statements/mo-39063.lean), [complete proof](../proofs/mo-39063.lean), [explanation](mo-39063.md) |
| [MO 428237: Inverse variational identification](https://mathoverflow.net/questions/428237) | For every nonzero σ, the injective family f_d(x)=−σ² tanh(x−d) consists of smooth nonconstant functions with identical global minimizing paths for every endpoint pair and duration. Each positive-duration problem has the unique straight-line minimizer on its time interval. Thus the requested data do not identify f. | [Statement](../statements/mo-428237.lean), [complete proof](../proofs/mo-428237.lean), [explanation](mo-428237.md) |
| [MO 222365: A recursively defined sequence of functions](https://mathoverflow.net/questions/222365) | The erroneous elimination freezes the diagonal exactly. Its first iterate is not an ordinary bivariate power series. Exact residual identities explain the lost information; the opposite elimination retains the fixed-point equation, and keeping the next-stage diagonal restores the original update. | [Statement](../statements/mo-222365.lean), [complete proof](../proofs/mo-222365.lean), [explanation](mo-222365.md) |

The Jacobi result is an improved lower bound on R-order, not a claim to have identified the optimal exact order. The entropy result addresses the claimed unweighted L2 remainder estimate; its explanation distinguishes this from valid directional expansions and weighted bounds. The inverse variational result uses the actual Lagrangian displayed in the question and explicitly discusses the sign discrepancy in the source's subsequent differential equation.

## Verification

The verification environment is pinned to:

- Lean **4.33.1**.
- `formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.
- LeftToSolve checker commit `5ae5ed71f0a77c04691f0ceaae9ba7c17c293917`.

Each proposed statement uses the platform's required single placeholder for the body of `main`. Its accompanying proof supplies the complete theorem, with the type taken from that statement. The proof files contain no admitted steps or custom axioms. The audited dependency set is limited to Lean's standard `propext`, `Classical.choice`, and `Quot.sound`.

The explanations state the verification scope of supplemental mathematics explicitly. In particular, a written general formal-series convergence argument is distinct from the exact operator and power-series obstruction theorems checked in Lean. Likewise, general inverse-variational reconstruction is distinguished from the complete formally verified nonidentifiability theorem.

Local compilation and checker acceptance establish the reported verification results. Platform registration, human review of the proposed statement, and upstream acceptance are separate events; publishing this collection does not assert that those reviews have finished.

## Submission status

At the final submission check on 1 December 2026, all five statement-registration PRs were open for review, with no review comments or merges yet. The complete checked proof files and explanations are already public in the [verified collection](https://github.com/diam5752/open-math-agents/tree/948bfdb5bfe849929993e2fc7e6df2d819ec8d32). The [submission record](verification/submission-state-2026-12-01.json) records the exact PR links and release details.

1. [MO436469 — statement PR #169278](https://github.com/lefttosolve2/open-math-agents/pull/169278)
2. [MO297662 — statement PR #169306](https://github.com/lefttosolve2/open-math-agents/pull/169306)
3. [MO39063 — statement PR #169325](https://github.com/lefttosolve2/open-math-agents/pull/169325)
4. [MO428237 — statement PR #169341](https://github.com/lefttosolve2/open-math-agents/pull/169341)
5. [MO222365 — statement PR #169360](https://github.com/lefttosolve2/open-math-agents/pull/169360)

These are statement-registration submissions. The separate proof submissions follow the platform's workflow after the corresponding statements have been reviewed and merged.

## Selection and attribution

At selection, searches found no earlier all-state pull request for these problem IDs and no desk notes on their problem boards. Original questions, comments, crossposts where identified, and related primary literature were checked. The explanations credit the source authors and relevant prior observations, including the comments on transcendence bounds and the noninvertible denominator in the generating-function problem.

This is a collection of verified responses to the listed questions. Classical ingredients such as Riccati substitutions, relative entropy identities, and fixed-point iteration are not presented as new discoveries. Public checks cannot establish that nobody has considered a problem privately, and no such claim is made.
