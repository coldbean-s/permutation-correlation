# Correlation under displacement weights and local inversion constraints

**Ziyun Jing** · Independent Researcher · Preprint v1.0.0 · 26 December 2026

[Paper (PDF)](paper/Correlation.pdf) · [TeX source](paper/Correlation.tex) · [Formal statements](Audit.lean) · [Verification log](verification.log) · [Citation](CITATION.cff) · [Licenses](LICENSING.md)

This project addresses Questions 1, 2 and 4 in Section 5 of J. Robert Johnson, Imre Leader and Eoin Long, [*Correlation for permutations*](https://arxiv.org/abs/1909.03770). A family is sorted-closed if sorting any inverted pair preserves membership. The two weighted results use $0<q\le 1$.

| Result | Formal statement | Conclusion |
| --- | --- | --- |
| General cost | [`JLL.real_counterexample`](JLL/Counterexample.lean) | Positive association can fail for a nondecreasing function of absolute distance. |
| Question 1 | [`JLL.question1`](JLL/Questions.lean) | The weight $q^{\sum_i |i-\pi_i|}$ gives positive association. |
| Question 2 | [`JLL.question2`](JLL/Questions.lean) | The weight $q^m$ gives positive association when $m$ counts left-to-right crossings of the middle cut. |
| Question 4 | [`JLL.question4`](JLL/Main.lean) | For each $\alpha>0$ there exists $\beta>0$ uniform in $n$. Two families of density at least $\alpha$ closed under sorting inversions at positional distance at most $\lceil\alpha n\rceil$ intersect in density at least $\beta$. |

On three equally spaced sites take $q=1/4$ and give distance $t$ cost $1$ if $t>1$, otherwise $0$. Fixing the first entry and fixing the last entry are sorted-closed events. Each has mass 2, their intersection has mass 1 and the total mass is $57/16$. Positive association would imply $4\le57/16$. This addresses the broader suggestion preceding Question 1. Question 3 on fixed points is outside this work.

## How the proofs fit together

* The [interval argument](JLL/Block.lean) conditions on the first entry of a shuffled interval. It gives both conditional association and a comparison when one shuffle interval is enlarged.
* For the weighted problems, [sort the deadlines](JLL/Count.lean) assigned to the matched pairs. Conditional on this list the permutation comes from two [passes of interval shuffles](JLL/Reverse.lean). The [weight of the list](JLL/Weight.lean) is log-supermodular. The [four functions theorem](JLL/Mixture.lean) then gives the mixture inequality. The general result [`JLL.cut_assoc`](JLL/Questions.lean) permits a separate penalty in $[0,1]$ at each cut.
* For the uniform problem, [encode consecutive position blocks as colors](JLL/WindowReduce.lean). [Order a path of improvements by right endpoints](JLL/Sorted.lean) and [simulate it](JLL/WindowSim.lean) with a bounded supply of sites at the ends. The [preparation](JLL/Prepare.lean), [second-moment estimate](JLL/Boundary.lean) and [common output](JLL/Bridge.lean) give a dimension-free lower bound. [`JLL.positive_window`](JLL/Main.lean) allows separate parameters for density and window width.

The paper uses one-based indices. In [Lean](JLL/Basic.lean), a permutation sends positions to entries of `Fin n`, starting at zero. Association is stated as the cross-multiplied inequality on event masses. The [window condition](JLL/WindowBase.lean) uses positions. The bounds can be very small. There is no claim of optimality or priority.

## Reproduce

Use the pinned Lean 4.19.0 toolchain, mathlib v4.19.0, Git and Bash. From a fresh checkout run

```sh
lake update
lake exe cache get
bash scripts/check.sh
```

The first two commands obtain dependencies and precompiled mathlib files. The script builds the library, displays the statements and axiom dependencies, then runs [Replay.lean](Replay.lean). This uses Lean's kernel to replay all project logical declarations, including private declarations, against a fresh environment with the external Lean and mathlib imports. It rejects new axioms and dependencies beyond `propext`, `Classical.choice` and `Quot.sound`. Compiler runtime helpers are excluded.

The [recorded check](verification.log) used direct Lean invocations in a fresh project build directory with the same pinned toolchain and cached dependencies. The totals include automatically generated declarations. Kernel checking covers the formal statements. Interpretation of the source questions, the prose, and the literature review still merit independent review.

To rebuild the PDF, run `xelatex Correlation.tex` twice inside `paper/`.

## Project statement

Ziyun Jing posed the original parent-pointer history counting problem, set the computational goals, directed the search for connections to open problems in combinatorics and requested formal verification. This repository concerns permutation correlation.

**Competitive programming background.** In 2025, Jing won silver at an ICPC Asia Regional Contest, qualified for the ICPC Asia East Continent Final and won silver at the China Collegiate Programming Contest Final.

**AI assistance and review.** OpenAI ChatGPT and Codex were used extensively in mathematical exploration, proof discovery, Lean formalization, testing, writing and reference checking. This preprint has not been peer reviewed. Independent human review is pending.

## Reuse

The paper and TeX sources are available under [CC BY 4.0](paper/LICENSE). The Lean project, scripts and accompanying documentation are available under [Apache 2.0](LICENSE).
