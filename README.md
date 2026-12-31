# decision-theory

[![CI](https://github.com/moenarch-research/decision-theory/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/decision-theory/actions/workflows/ci.yml)

Expected utility, risk aversion, Dutch books and admissible choice, in Lean 4 on top of Mathlib.

**[Tour with examples](https://moenarch-research.github.io/decision-theory/)** · [all definitions and theorems](https://moenarch-research.github.io/decision-theory/reference/)

## Contents

| Module | What it covers |
| --- | --- |
| [`DecisionTheory.Lottery`](DecisionTheory/Lottery.lean) | lotteries with finite support on any type of outcomes, mixtures, expected values |
| [`DecisionTheory.Preference`](DecisionTheory/Preference.lean) | weak orders, Independence, the Archimedean axiom, continuity, representation by expected utility |
| [`DecisionTheory.Cone`](DecisionTheory/Cone.lean) | a convex cone that is total and closed along lines is a half space |
| [`DecisionTheory.Representation`](DecisionTheory/Representation.lean) | the theorem of von Neumann and Morgenstern in both directions, and uniqueness up to a positive affine transformation |
| [`DecisionTheory.Models`](DecisionTheory/Models.lean) | a preference for each axiom that violates it and satisfies the others; lexicographic preferences; infinite utilities |
| [`DecisionTheory.Paradoxes`](DecisionTheory/Paradoxes.lean) | Allais, Ellsberg with the maxmin rule of Gilboa and Schmeidler, St Petersburg |
| [`DecisionTheory.Risk`](DecisionTheory/Risk.lean) | risk aversion and concave utility, certainty equivalents, Pratt’s comparison of two agents |
| [`DecisionTheory.Hull`](DecisionTheory/Hull.lean) | convex hulls as expected values, finitely generated cones are closed |
| [`DecisionTheory.DutchBook`](DecisionTheory/DutchBook.lean) | de Finetti’s theorem for finitely many gambles and for events in a Boolean algebra of sets, conditional bets |
| [`DecisionTheory.Admissibility`](DecisionTheory/Admissibility.lean) | Bayes options, and options that are not dominated by a mixture |

For example:

```lean
theorem exists_represents_iff :
    (IsWeakOrder R ∧ Independence R ∧ Archimedean R) ↔ ∃ u, Represents u R
```

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "DecisionTheory"
git = "https://github.com/moenarch-research/decision-theory"
rev = "v0.1.0"
```

Then `import DecisionTheory`, or a single module. Version 0.1.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

Lotteries have finite support, and a decision problem has finitely many states. The outcomes may form an infinite set, and the events of a Dutch book may belong to an infinite algebra. The St Petersburg gamble is treated as a series and not as a lottery.

Missing are:

* the theorems of Savage and of Anscombe and Aumann, which derive the probability from the preference;
* the axioms of Gilboa and Schmeidler for the maxmin rule. Only the rule and the example of Ellsberg are here;
* Hausner’s representation of preferences that violate the Archimedean axiom. Only the examples are here;
* the Arrow–Pratt coefficient and stochastic dominance;
* strict coherence, which also excludes bets that may lose and cannot win;
* countable additivity, and Dutch books against rules for changing prices over time.

## Related work

These Lean 4 projects treat neighbouring material:

* [LeanEconomics/LeanMicroeconomics](https://github.com/LeanEconomics/LeanMicroeconomics): textbooks of microeconomics. The part on Gilboa’s *Theory of Decision under Uncertainty* proves the theorem of von Neumann and Morgenstern for lotteries with finite support over any set of outcomes, with uniqueness, and a theorem of de Finetti that derives probabilities from preferences between bets. It also proves the representation theorems for Savage’s axioms, Choquet utility and maxmin utility, which are missing here.
* [formal-applied-math/mathfinlib](https://github.com/formal-applied-math/mathfinlib): financial mathematics, with the theorem of von Neumann and Morgenstern for finite sets of outcomes, certainty equivalents, risk aversion and stochastic dominance.
* [geometrikz/econlib](https://github.com/geometrikz/econlib): economic theory, with the theorem of von Neumann and Morgenstern for finite sets of outcomes, Pratt’s comparison of risk aversion with the Arrow–Pratt coefficient, and the model of Gilboa and Schmeidler.
* [arXiv:2506.07066](https://arxiv.org/abs/2506.07066): a paper by Jingyuan Li on the theorem of von Neumann and Morgenstern in Lean 4.

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`.

Some tests compute both sides of the theorem on admissible options with rational numbers, for all 729 decision problems with two states, three options and utilities 0, 1 or 3. These tests use `#guard`: the results are computed by Lean’s evaluator and not checked by its kernel.

A second workflow runs `lake check --paranoid`. It replays the library, with everything it uses from Lean and Mathlib, through Lean’s kernel and the independent checkers lean4lean, nanoda, con-leche and con-ron.

To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
lake check --paranoid # slow, needs bubblewrap
```

## References

* J. von Neumann and O. Morgenstern, *Theory of Games and Economic Behavior*, second edition, 1947
* I. N. Herstein and J. Milnor, *An axiomatic approach to measurable utility*, Econometrica 21, 1953
* P. C. Fishburn, *Utility Theory for Decision Making*, 1970
* A. Mas-Colell, M. D. Whinston and J. R. Green, *Microeconomic Theory*, 1995
* M. Hausner, *Multidimensional utilities*, in *Decision Processes*, 1954
* M. Allais, *Le comportement de l’homme rationnel devant le risque*, Econometrica 21, 1953
* D. Ellsberg, *Risk, ambiguity, and the Savage axioms*, The Quarterly Journal of Economics 75, 1961
* I. Gilboa and D. Schmeidler, *Maxmin expected utility with non-unique prior*, Journal of Mathematical Economics 18, 1989
* K. Menger, *Das Unsicherheitsmoment in der Wertlehre*, Zeitschrift für Nationalökonomie 5, 1934
* J. W. Pratt, *Risk aversion in the small and in the large*, Econometrica 32, 1964
* B. de Finetti, *La prévision : ses lois logiques, ses sources subjectives*, Annales de l’Institut Henri Poincaré 7, 1937
* S. Vineberg, *[Dutch Book Arguments](https://plato.stanford.edu/entries/dutch-book/)*, The Stanford Encyclopedia of Philosophy
* A. Wald, *Statistical Decision Functions*, 1950
* K. J. Arrow, E. W. Barankin and D. Blackwell, *Admissible points of convex sets*, in *Contributions to the Theory of Games II*, 1953
* T. S. Ferguson, *Mathematical Statistics: A Decision Theoretic Approach*, 1967

## Origin

Written for moenarch-research.

## Licence

[Apache 2.0](LICENSE)
