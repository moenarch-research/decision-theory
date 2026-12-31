/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import DecisionTheory

/-!
# What is a coin toss worth?

A fair coin is tossed. If it shows heads you get 100 euros, and if it shows tails you get nothing.
On average that is 50 euros. Would you rather have this toss, or 40 euros for certain?

Many people take the 40 euros, and there is nothing wrong with that. The first euros help you more
than the later ones, so 100 euros need not be twice as good as 50. Decision theory describes this
with a **utility** `u`: the number `u x` says how good the amount `x` is for you. A gamble is then
judged by its **expected utility**, the average of the utilities, weighted with the probabilities.
-/

namespace DecisionTheoryTest.Tour

open DecisionTheory
open Convexity.StdSimplex (single)

/-- The toss. `single x` gives `x` for certain, and `mix half` chooses between two gambles with
equal chances. -/
noncomputable def toss : Lottery ℝ := mix half (single 100) (single 0)

/-- On average the toss gives 50 euros. -/
example : mean toss = 50 := by
  rw [toss, mean_mix, mean_single, mean_single, coe_half]
  norm_num

/-!
A `Lottery X` gives probabilities to finitely many outcomes. The outcomes can be amounts of money,
as here, or anything else.

# A bent curve means caution

Suppose that your utility is the square root. Then 100 euros have the utility 10, and nothing has
the utility 0. The toss has the expected utility 5, and that is the utility of 25 euros. So for you
the toss is worth 25 euros. This amount is called its **certainty equivalent**.
-/

theorem toss_worth : IsCertaintyEquivalent Real.sqrt toss 25 := by
  have h₁ : √(25 : ℝ) = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h₂ : √(100 : ℝ) = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [IsCertaintyEquivalent, toss, expect_mix, expect_single, expect_single, coe_half,
    h₁, h₂, Real.sqrt_zero]
  norm_num

/-!
![The square root and the straight line between its end points](docs/sqrt.svg)

The dashed line gives the expected utility of tosses between 0 and 100, for all chances of winning.
It reaches the height 5 at 50, the average of our toss, while the curve reaches it already at 25.
The curve lies above the line. So a certain amount is better than a toss with the same average.

Call an agent **averse to risk** if no gamble is better than its average for certain. This holds if
and only if the graph of the utility bends downward everywhere, or is straight. The word for such
functions is *concave*. In the theorem `s` is the range of amounts that can occur.
-/

example {s : Set ℝ} {u : ℝ → ℝ} (hs : Convex ℝ s) :
    RiskAverse s u ↔ ConcaveOn ℝ s u :=
  riskAverse_iff_concaveOn hs

/-!
# Where the numbers come from

Nobody feels a number when looking at 25 euros. But one can say which of two gambles one likes
better. Von Neumann and Morgenstern showed that this is enough, if the preferences are orderly. Read
`R p q` as “the gamble `p` is at least as good as `q`”. There are three conditions:

* `IsWeakOrder`: any two gambles can be compared, and the comparison is transitive.
* `Independence`: suppose that a coin decides between `p` and `r`, or between `q` and the same `r`.
  Then what you think of `p` and `q` decides which of the two you like better. The coin need not be
  fair.
* `Archimedean`: if `p` is better than `q`, and `q` better than `r`, then `p` with a tiny chance of
  `r` is still better than `q`. No outcome is infinitely bad. In the same way none is infinitely
  good.

These conditions hold exactly if some utility explains all preferences.
-/

example {X : Type} {R : Lottery X → Lottery X → Prop} :
    (IsWeakOrder R ∧ Independence R ∧ Archimedean R) ↔
      ∃ u : X → ℝ, ∀ p q, R p q ↔ expect u q ≤ expect u p :=
  exists_represents_iff

/-!
The utility is determined up to its zero and its unit, like a temperature in Celsius or Fahrenheit.
-/

example {X : Type} {R : Lottery X → Lottery X → Prop} {u v : X → ℝ}
    (hu : Represents u R) (hv : Represents v R) :
    ∃ a b : ℝ, 0 < a ∧ ∀ x, v x = a * u x + b :=
  hu.unique hv

/-!
# A common choice that no utility explains

Maurice Allais asked people to choose twice. The prizes are one million, five million or nothing.

| | nothing | one million | five million |
| --- | --- | --- | --- |
| A | | 100 % | |
| B | 1 % | 89 % | 10 % |
| C | 89 % | 11 % | |
| D | 90 % | | 10 % |

Many people take A rather than B, because they do not want to risk the million. And they take D
rather than C, because the chances are nearly the same and five million is more. Each choice sounds
sensible. But no utility at all gives A a larger expected utility than B, and D a larger one than C.
-/

open Allais in
example (u : Fin 3 → ℝ) :
    ¬ (expect u optionB < expect u optionA ∧ expect u optionC < expect u optionD) :=
  not_represents u

/-!
Why? In A and B, take away 89 % for one million. In C and D, take away 89 % for nothing. What is
left is the same pair of gambles. So by Independence the two choices must go the same way
(`Allais.iff_of_independence`). Whether the people or the axiom is mistaken is disputed to this day.

# Prices that lose in every case

Back to the coin. A bet on heads is a ticket that pays 1 euro if heads comes up. Suppose that
somebody thinks that a ticket for heads is worth 60 cents, and a ticket for tails 60 cents too. We
sell them both tickets for 1.20 euros. One of the tickets pays 1 euro, and the other nothing. So
they lose 20 cents, whatever the coin shows. This is called a **Dutch book**.
-/

/-- The coin shows heads or tails. -/
inductive Coin
  | heads | tails

open Coin

/-- One ticket of each kind, bought at 0.6. The library calls the payoff of a ticket `indicator`. -/
example : IsDutchBook ![indicator {heads}, indicator {tails}] ![0.6, 0.6] ![1, 1] := by
  intro ω
  cases ω <;> simp [indicator] <;> norm_num

/-!
The numbers `![1, 1]` say how many tickets are bought. Any real numbers are allowed, and a negative
number means that tickets are sold. If both prices were 0.4, one would lose by selling.

When are prices safe from this? De Finetti's answer is: exactly if they come from probabilities. The
theorem holds for all bets with finitely many possible results.
-/

example {Ω : Type} {n : ℕ} {ticket : Fin n → Ω → ℝ} {price : Fin n → ℝ}
    (h : (Set.range fun ω i => ticket i ω).Finite) :
    (¬ ∃ s, IsDutchBook ticket price s) ↔
      ∃ P : Lottery Ω, ∀ i, expect (ticket i) P = price i :=
  not_exists_isDutchBook_iff h

/-!
“Safe” only means that no combination of bets loses in *every* case. With the price 1 for heads and
0 for tails one can still lose and never win. But these prices are probabilities, and there is no
Dutch book against them.

# An option that is never best

You may bet on heads and win 3, bet on tails and win 3, or take 1 for certain. You do not know
whether the coin is fair. The numbers are utilities now.
-/

/-- The options are 0: bet on heads, 1: bet on tails, 2: the sure thing. The columns are heads and
tails. -/
def options : Fin 3 → Fin 2 → ℝ := ![![3, 0], ![0, 3], ![1, 1]]

/-!
The sure thing looks like a cautious choice: with either bet you may get nothing. But there is a
better way to be cautious. Toss a second, fair coin, and let it choose one of the two bets. Whatever
the first coin shows, you now expect 1.5.

![The sure thing lies below the line of mixtures](docs/options.svg)
-/

theorem sure_thing_loses :
    ∃ p, StrictlyDominates (mixedPayoff options p) (options 2) := by
  refine ⟨mix half (single 0) (single 1), fun θ => ?_⟩
  rw [mixedPayoff, expect_mix, expect_single, expect_single, coe_half]
  fin_cases θ <;> norm_num [options]

/-!
So whatever you believe about the first coin, the sure thing never has the largest expected utility.
The library calls an option with the largest expected utility for the beliefs `P` a **Bayes
option**.
-/

example : ¬ ∃ P, IsBayes P options 2 :=
  fun h => not_exists_strictlyDominates_iff.mpr h sure_thing_loses

/-!
The converse is more surprising. Say that a mixture dominates an option if it is at least as good in
every case and better in some. Suppose that there are finitely many options and cases, and that no
mixture dominates your option. Then there are beliefs for which your option is the best, and they
give every case a positive probability. So a choice that wastes nothing looks like the choice of
somebody who has probabilities in mind.
-/

example {D Θ : Type} [Finite D] [Fintype Θ] [Nonempty Θ] {U : D → Θ → ℝ} {d : D} :
    MixedAdmissible U d ↔
      ∃ P : Lottery Θ, (∀ θ, 0 < P.weights θ) ∧ IsBayes P U d :=
  mixedAdmissible_iff

end DecisionTheoryTest.Tour
