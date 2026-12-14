# AI involvement and verification

Mick Darling directed the work at Dollhouse Research. The project,
*From Curve Periods to Two-Sided Finite-Prime Digit Bounds*,
used a cross-family, multi-agent workflow with OpenAI Codex, Anthropic
Claude and Google Antigravity. AI systems contributed to mathematical
development, Lean proofs, literature comparison, critical review and
manuscript preparation. The manuscript text was primarily AI-generated.

DollhouseMCP supplied two portable modular ensembles.
`lean4-paper-alignment-redteam` compared the paper's claims and hypotheses
with the Lean declarations. `lean4-proof-rigor-team` examined the
proofs. Review roles included `proof-skeptic`, `research-claims-fact-checker`,
`diophantine-transcendence-referee` and `lean4-formalization-auditor`.
Dollhouse Research describes the general workflow in
[Mathematical Tooling and Formal Verification](https://dollhouseresearch.com/research/mathematical-tooling/).

The formalization extends OpenAI's `CurvePeriods` development in
`openai/math` at `0a7d702b`. It uses Lean 4.34.1 and Mathlib at `d13f23b7`.
The project contains zero `sorry` proofs. The recorded axiom inspections
found only the standard axioms `[propext, Classical.choice, Quot.sound]`.
The `leanchecker -v` runs replayed the 17 modules listed in
[the verification record](verification.json) against compiled imports.
No external Comparator or Nanoda check was run.

For $\pi/\Omega$, Lean proves field membership and derives the digit
bounds under an irrationality hypothesis. Section 5 of the paper supplies
the classical proof of irrationality outside Lean. The kernel checks
formal statements and proofs. The exposition and attribution require
separate review. We make no claim of line-by-line human verification
of every proof script.
