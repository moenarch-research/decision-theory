/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import DecisionTheory

/-!
Admissible options and Bayes options for all decision problems with two states, three options and
utilities 0, 1 or 3. Both sides of the theorem `DecisionTheory.mixedAdmissible_iff` are computed
with rational numbers. The computation does not use the definitions of the library, and checks that
the theorem says the right thing.

The `#guard` checks are evaluated by the Lean interpreter and not checked by the kernel.
-/

namespace DecisionTheoryTest.Exhaustive

/-- Payoffs in the two states. -/
abbrev Payoff := ℚ × ℚ

/-- All payoffs with values 0, 1 and 3. -/
def payoffs : List Payoff := [0, 1, 3].flatMap fun a => [0, 1, 3].map fun b => (a, b)

/-- All problems with three options. -/
def problems : List (List Payoff) :=
  payoffs.flatMap fun x => payoffs.flatMap fun y => payoffs.map fun z => [x, y, z]

/-- The payoffs `x` dominate the payoffs `y`. -/
def dominates (x y : Payoff) : Bool := y.1 ≤ x.1 && y.2 ≤ x.2 && (y.1 < x.1 || y.2 < x.2)

/-- The payoffs `x` strictly dominate the payoffs `y`. -/
def strictlyDominates (x y : Payoff) : Bool := y.1 < x.1 && y.2 < x.2

/-- Proportions for mixtures and priors. For differences of payoffs up to 3 these are enough: they
contain all solutions `t` of `t * a = (1 - t) * b` with `a` and `b` up to 3, and points between the
proportions at which a mixture has the same payoff as an option in one state. -/
def proportions : List ℚ :=
  [0, 1 / 6, 1 / 4, 1 / 3, 2 / 5, 5 / 12, 1 / 2, 7 / 12, 3 / 5, 2 / 3, 3 / 4, 5 / 6, 1]

/-- All mixtures of two options in these proportions. In the plane, if a mixture dominates a payoff,
then so does a mixture of two options. -/
def mixtures (l : List Payoff) : List Payoff :=
  l.flatMap fun x => l.flatMap fun y => proportions.map fun t =>
    (t * x.1 + (1 - t) * y.1, t * x.2 + (1 - t) * y.2)

/-- The option `d` is a Bayes option in `l` if the first state has the probability `t`. -/
def isBayes (l : List Payoff) (d : Payoff) (t : ℚ) : Bool :=
  l.all fun x => t * x.1 + (1 - t) * x.2 ≤ t * d.1 + (1 - t) * d.2

/-- Priors with full support. -/
def fullPriors : List ℚ := proportions.filter fun t => 0 < t && t < 1

-- There are 729 problems.
#guard problems.length = 729

/-- `mixedAdmissible_iff`: no mixture dominates if and only if there is a prior with full support.
-/
def agreesFull : Bool := problems.all fun l => l.all fun d =>
  !(mixtures l).any (dominates · d) == fullPriors.any (isBayes l d)

/-- `not_exists_strictlyDominates_iff`: the same for strict domination and arbitrary priors. -/
def agreesStrict : Bool := problems.all fun l => l.all fun d =>
  !(mixtures l).any (strictlyDominates · d) == proportions.any (isBayes l d)

#guard agreesFull
#guard agreesStrict

/-- Mixtures matter: some options are dominated by a mixture and not by an option. -/
def onlyByMixture : ℕ := (problems.flatMap fun l => l.filter fun d =>
  (mixtures l).any (dominates · d) && !l.any (dominates · d)).length

/-- Full support matters: some options are Bayes options and dominated. -/
def bayesDominated : ℕ := (problems.flatMap fun l => l.filter fun d =>
  proportions.any (isBayes l d) && l.any (dominates · d)).length

#guard 0 < onlyByMixture
#guard 0 < bayesDominated

end DecisionTheoryTest.Exhaustive
