# From Curve Periods to Two-Sided Finite-Prime Digit Bounds

Mick Darling · Dollhouse Research · [ORCID 0009-0008-7116-1393](https://orcid.org/0009-0008-7116-1393) · 14 December 2026

OpenAI's [CurvePeriods](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/CurvePeriods)
formalization in Lean 4 proves a subspace theorem for the curve-period field.
Its integer theorem places all exceptional vectors in a finite union of
proper rational subspaces. OpenAI also proves ordinary approximation
results and polynomial and simultaneous approximation results for $\pi$.
The development at `0a7d702b` stops short of the two-sided digit
inequalities, general beta construction and separated-tuple bounds here.

We extend that foundation with classical Diophantine approximation and
geometry. A rational line through the origin has at most one finite slope.
For an irrational real element $x$ of the field, the finitely many slopes
leave a gap. Applying the theorem to $(q,p)$ and keeping both coordinates
at every prime in $S$ gives, for $\varepsilon>0$, all sufficiently large
written denominators $q$ and all nonzero integer numerators $p$,

$$
\left|x-\frac pq\right|>s_S(|p|)s_S(q)q^{-2-\varepsilon},
\qquad s_S(n)=\prod_{\ell\in S}\ell^{v_\ell(n)}.
$$

For equal base-$d$ blocks of length $L$ at $i$ and $i+s$, put
$p=\lfloor d^{i+s}x\rfloor-\lfloor d^ix\rfloor$. If $S$ contains every
prime divisor of $d$, then for all sufficiently large $i+s$,

$$
L+\log_d s_S(|p|)+\log_d s_S(d^s-1)<s+\varepsilon(i+s).
$$

The cutoff is uniform in the shift and overlap. Reducing the fraction
could erase information about the two prefixes.

## What the Lean statements prove

| Development | Result |
| --- | --- |
| `Ridout2` | A two-dimensional cover implies the written bound for an irrational target. The arithmetic core also proves the digit, periodic, mixed-radix and fixed-base results. |
| `BetaPeriodsDirect` | The smooth affine cover $Z^m=(t^m+(1-t)^m)^{-1}$ carries a compact nonsingular path and a regular differential for every $B(a/m,b/m)$ with positive integers $a,b,m$. Six direct imports use 43 unchanged OpenAI modules. |
| `Ridout2Oai` | The public subspace theorem supplies the cover. The digit theorems for $\pi$, $\log 2$ and $\arctan(1/2)$ are unconditional. |
| `Ridout2Beta` | Membership holds for positive rational beta arguments, $\Omega$ and $\pi/\Omega$. The approximation statements require irrationality. The rational example $B(1,1)=1$ fails the bound. |
| `Ridout2Omega` | An independent [lemniscate theorem](https://github.com/DollhouseMCP/lemniscate-partly-smooth/tree/812931454528363fd8485e6e27dd76af69b1d962) gives the unconditional bounds for $\Omega=B(1/4,1/2)/2$. |
| `LemniscateDyadic.SignedBins` | Disjoint rounded valuation bins reduce the color count from $(4k+1)^{\lvert S\rvert}$ to $(3k+1)^{\lvert S\rvert}$. This excludes $(m-1)(3k+1)^{\lvert S\rvert}+1$ reduced approximants to $\Omega$ under the stated height and separation hypotheses. |

The paper completes the quotient case outside Lean using Chudnovsky's
transcendence result for the gamma value at one quarter
([Vidūnas, p. 11](https://arxiv.org/abs/math/0403510)).
The tuple theorem gives no last exceptional denominator.

[Declaration index](DECLARATIONS.md) · [Verification data](anc/verification.json) · [Source hashes](anc/sources.sha256) · [Related CM formalization](https://github.com/DollhouseMCP/cm-periods-ridout)

## Reproduce the builds

Use Elan, Git, Python 3.9 or later, Bash, curl and tar. Each of the three
Lake packages pins Lean `4.34.1` and Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`. Keep the checked-in
manifests. Start each code block at the repository root. On macOS,
`taskpolicy -b` can prefix the heavy commands. The source check works
offline, including before downloading dependencies.

### Portable arithmetic

```sh
python3 scripts/check_sources.py
lake exe cache get
lake build Ridout2
lake env lean Inspect.lean
```

### Beta periods and the OpenAI adapter

The public [openai/math](https://github.com/openai/math) revision is
`0a7d702ba75db81ba09de7600adeefcd637588c1` (Apache-2.0).
Only the two unmodified upstream source files indexed in the paper are
tracked here. The fetcher streams the pinned archive and verifies each
selected source against [the manifest](anc/openai.tsv). To use an existing
checkout, append `--lean-dir` and the path to its `lean` directory.
The sets are nested. The 951 main modules include the 43 direct modules.
The optional check adds one more.

```sh
python3 scripts/fetch_openai.py direct
cd periods
lake exe cache get
lake build BetaPeriodsDirect
lake env lean VerifyAll.lean
```

```sh
python3 scripts/fetch_openai.py main
cd periods
lake exe cache get
lake build Ridout2Oai Ridout2Beta
lake env lean InspectAdapter.lean
lake env lean InspectBeta.lean
```

```sh
python3 scripts/fetch_openai.py optional
cd periods
lake build OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation
lake env lean InspectOai.lean
```

The last check inspects seven upstream results. Run it after the main
build. The standalone examples in `periods/checks` are outside the library.
In particular `BaseTest.lean` tests an intermediate construction in
isolation and should not be imported with `CurveMembership`.

### Signed bins and the independent lemniscate adapter

This package uses Gregory V. Chudnovsky's [arXiv source](https://arxiv.org/abs/2610.26539v1).
The fetcher checks the archive and manifest hashes and runs the snapshot
verifier. It also accepts a local copy of the source archive as its argument.
This dependency has its own earlier OAI sources, so its Lake package is
separate from `periods`.

```sh
cd lemniscate
scripts/fetch_chudnovsky.sh
lake exe cache get
lake build LemniscateDyadic.SignedBins LemniscateDyadic.SignedBinsAxiomsCheck
lake build Ridout2Omega
lake env lean Inspect.lean
lake env lean checks/Inspect.lean
```

## Verification scope

The Mac Studio build of the 951 OpenAI modules took 8,708.99 seconds
(2 h 25 min 8.99 s) over two timed segments. Peak sampled group RSS was
15.53 GiB. The unified beta build reused those dependencies and took
413.25 seconds. See the receipt for the separate direct, optional and
replay measurements. These are observations on an Apple M4 Max with
128 GiB of memory.

The recorded axiom inspections found only `propext`, `Classical.choice`
and `Quot.sound` in their union. The receipt lists the specific targets
replayed by `leanchecker -v` against compiled imports. No external
Comparator or Nanoda check was run. With the paper source available,
`python3 scripts/check_sources.py main.tex` checks every index row,
including the file, namespace, declaration, starting line and conclusion.
[AI involvement and verification](anc/AI-METHODOLOGY.md) describes the
roles of AI in the formalization, writing and review, and the scope of
the Lean checks. See [NOTICE](NOTICE) and [LICENSE](LICENSE) for
provenance and licensing.
