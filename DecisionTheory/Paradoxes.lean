/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import DecisionTheory.Preference
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Paradoxes of expected utility

* **Allais** (1953): a common pattern of choices between lotteries contradicts Independence.
* **Ellsberg** (1961): a common pattern of choices between bets on an urn contradicts expected
  utility for every probability distribution on the colours. The rule of Gilboa and Schmeidler,
  which looks at the worst of several distributions, accommodates the pattern.
* **St Petersburg** (D. Bernoulli 1738): a gamble whose payoff is always finite has no finite
  expected payoff. With logarithmic utility the expected utility is finite, but for every unbounded
  utility function `u ≥ 0` there is another gamble of the same kind.

## Main statements

* `DecisionTheory.Allais.iff_of_independence`, `DecisionTheory.Allais.not_represents`.
* `DecisionTheory.Ellsberg.not_expectedUtility`, `DecisionTheory.Ellsberg.maxmin`.
* `DecisionTheory.not_summable_petersburg`, `DecisionTheory.hasSum_log_petersburg`,
  `DecisionTheory.bddAbove_iff_summable`.

## References

* M. Allais, *Le comportement de l'homme rationnel devant le risque*, Econometrica 21 (1953)
* D. Ellsberg, *Risk, ambiguity, and the Savage axioms*, The Quarterly Journal of Economics 75
  (1961)
* I. Gilboa and D. Schmeidler, *Maxmin expected utility with non-unique prior*, Journal of
  Mathematical Economics 18 (1989)
* K. Menger, *Das Unsicherheitsmoment in der Wertlehre*, Zeitschrift für Nationalökonomie 5 (1934)
-/

@[expose] public section

namespace DecisionTheory

universe u

open Convexity.StdSimplex (single)

/-! ### Allais -/

namespace Allais

/-- The proportion 11/100. -/
noncomputable def eleven : unitInterval := ⟨11 / 100, by norm_num, by norm_num⟩

/-- The proportion 10/11. -/
noncomputable def ten : unitInterval := ⟨10 / 11, by norm_num, by norm_num⟩

/-- The outcomes are `0`: nothing, `1`: one million, `2`: five millions. In this lottery one wins
five millions with probability 10/11 and nothing otherwise. -/
noncomputable def gamble : Lottery (Fin 3) := mix ten (single 2) (single 0)

/-- One million for certain. -/
noncomputable def optionA : Lottery (Fin 3) := mix eleven (single 1) (single 1)

/-- Five millions with probability 0.10, one million with 0.89, nothing with 0.01. -/
noncomputable def optionB : Lottery (Fin 3) := mix eleven gamble (single 1)

/-- One million with probability 0.11, nothing with 0.89. -/
noncomputable def optionC : Lottery (Fin 3) := mix eleven (single 1) (single 0)

/-- Five millions with probability 0.10, nothing with 0.90. -/
noncomputable def optionD : Lottery (Fin 3) := mix eleven gamble (single 0)

/-- Option `A` is one million for certain. -/
theorem optionA_eq : optionA = single 1 := mix_self _ _

/-- The probabilities in the options `B`, `C` and `D`. -/
theorem weights_options :
    (optionB.weights 0 = 0.01 ∧ optionB.weights 1 = 0.89 ∧ optionB.weights 2 = 0.10) ∧
    (optionC.weights 0 = 0.89 ∧ optionC.weights 1 = 0.11 ∧ optionC.weights 2 = 0) ∧
    (optionD.weights 0 = 0.90 ∧ optionD.weights 1 = 0 ∧ optionD.weights 2 = 0.10) := by
  simp only [optionB, optionC, optionD, gamble, weights_mix, Convexity.StdSimplex.weights_single,
    add_apply, smul_apply, smul_eq_mul, eleven, ten, Finsupp.single_apply]
  norm_num

/-- **The Allais paradox.** Independence implies that `A` is at least as good as `B` if and only if
`C` is at least as good as `D`. The common choice is `A` over `B` and `D` over `C`. -/
theorem iff_of_independence {R : Lottery (Fin 3) → Lottery (Fin 3) → Prop} (hI : Independence R) :
    R optionA optionB ↔ R optionC optionD := by
  have h₀ : 0 < (eleven : ℝ) := by norm_num [eleven]
  have h₁ : (eleven : ℝ) < 1 := by norm_num [eleven]
  exact (hI _ _ _ _ h₀ h₁).trans (hI _ _ _ _ h₀ h₁).symm

/-- No utility function gives `A` a larger expected utility than `B` and `D` a larger one than
`C`. -/
theorem not_represents (u : Fin 3 → ℝ) :
    ¬ (expect u optionB < expect u optionA ∧ expect u optionC < expect u optionD) := by
  rintro ⟨h₁, h₂⟩
  have h : Represents u fun p q => expect u q ≤ expect u p := fun _ _ => Iff.rfl
  exact h₂.not_ge ((iff_of_independence h.independence).mp h₁.le)

end Allais

/-! ### Ellsberg -/

namespace Ellsberg

/-- The colours of the balls in the urn. It has 90 balls. 30 are red, and the others are black or
yellow in an unknown proportion. -/
inductive Colour
  /-- Red. -/
  | red
  /-- Black. -/
  | black
  /-- Yellow. -/
  | yellow
  deriving DecidableEq, Fintype

open Colour

/-- Win if the ball is red. -/
def betRed (c : Colour) : Bool := c = red
/-- Win if the ball is black. -/
def betBlack (c : Colour) : Bool := c = black
/-- Win if the ball is red or yellow. -/
def betRedYellow (c : Colour) : Bool := c ≠ black
/-- Win if the ball is black or yellow. -/
def betBlackYellow (c : Colour) : Bool := c ≠ red

/-- The expected value of a function of the colour, as a sum of three terms. -/
theorem expect_colour (f : Colour → ℝ) (P : Lottery Colour) :
    expect f P = P.weights red * f red + P.weights black * f black +
      P.weights yellow * f yellow := by
  have h : (Finset.univ : Finset Colour) = {red, black, yellow} := rfl
  rw [expect_eq_sum, h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, add_assoc]

/-- **The Ellsberg paradox.** The common choice is the bet on red over the bet on black, and the bet
on black or yellow over the bet on red or yellow. No probability distribution `P` on the colours and
no utility `u` of winning and losing give this choice. -/
theorem not_expectedUtility : ¬ ∃ (P : Lottery Colour) (u : Bool → ℝ),
    expect (u ∘ betBlack) P < expect (u ∘ betRed) P ∧
      expect (u ∘ betRedYellow) P < expect (u ∘ betBlackYellow) P := by
  rintro ⟨P, u, h₁, h₂⟩
  simp only [expect_colour, Function.comp, betRed, betBlack, betRedYellow, betBlackYellow,
    decide_true, reduceCtorEq, decide_false, ne_eq, not_true_eq_false, not_false_eq_true] at h₁ h₂
  linarith

/-- The distributions that agree with what is known: the chance of red is one third. -/
def priors : Set (Lottery Colour) := {P | P.weights red = 1 / 3}

/-- The payoff of a bet: one if it is won. -/
def payoff (b : Bool) : ℝ := if b then 1 else 0

/-- **The maxmin rule of Gilboa and Schmeidler gives the common choice.** The least expected payoffs
over all distributions in `priors` are 1/3 for red, 0 for black, 1/3 for red or yellow, and 2/3 for
black or yellow. -/
theorem maxmin :
    IsLeast ((fun P => expect (payoff ∘ betRed) P) '' priors) (1 / 3) ∧
    IsLeast ((fun P => expect (payoff ∘ betBlack) P) '' priors) 0 ∧
    IsLeast ((fun P => expect (payoff ∘ betRedYellow) P) '' priors) (1 / 3) ∧
    IsLeast ((fun P => expect (payoff ∘ betBlackYellow) P) '' priors) (2 / 3) := by
  have third : (1 / 3 : ℝ) ∈ unitInterval := ⟨by norm_num, by norm_num⟩
  -- The extreme distributions: all other balls are black, or all are yellow.
  have allBlack : mix ⟨1 / 3, third⟩ (single red) (single black) ∈ priors := by
    simp [priors]
  have allYellow : mix ⟨1 / 3, third⟩ (single red) (single yellow) ∈ priors := by
    simp [priors]
  have total (P : Lottery Colour) :
      P.weights red + P.weights black + P.weights yellow = 1 := by
    simpa only [expect_colour, mul_one] using expect_const 1 P
  refine ⟨⟨⟨_, allBlack, ?_⟩, ?_⟩, ⟨⟨_, allYellow, ?_⟩, ?_⟩, ⟨⟨_, allBlack, ?_⟩, ?_⟩,
    ⟨⟨_, allYellow, ?_⟩, ?_⟩⟩
  case refine_1 | refine_3 | refine_5 =>
    simp [payoff, betRed, betBlack, betRedYellow]
  case refine_7 =>
    simp only [expect_mix, expect_single, Function.comp, payoff, betBlackYellow]
    norm_num
  all_goals
    rintro _ ⟨P, hP, rfl⟩
    have h₁ := total P
    have h₂ := P.weights_nonneg black
    have h₃ := P.weights_nonneg yellow
    have h₄ : P.weights red = 1 / 3 := hP
    simp only [expect_colour, Function.comp, payoff, betRed, betBlack, betRedYellow,
      betBlackYellow, decide_true, reduceCtorEq, decide_false, ne_eq, not_true_eq_false,
      not_false_eq_true, ite_true, Bool.false_eq_true, ite_false]
    linarith

end Ellsberg

/-! ### St Petersburg

A fair coin is tossed until it shows heads. If this happens at toss number `n + 1`, which has the
probability `(1 / 2) ^ (n + 1)`, the payoff is `2 ^ (n + 1)`. -/

/-- The probabilities of the St Petersburg game have the sum one. -/
theorem hasSum_petersburg_prob : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) 1 := by
  have := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
    (1 / 2)
  convert this using 1
  · funext n
    ring
  · norm_num

/-- **The St Petersburg paradox**: the expected payoff is not finite. -/
theorem not_summable_petersburg :
    ¬ Summable fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * 2 ^ (n + 1) := by
  have h (n : ℕ) : (1 / 2 : ℝ) ^ (n + 1) * 2 ^ (n + 1) = 1 := by
    rw [← mul_pow]
    norm_num
  simp only [h]
  exact fun h => one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h.tendsto_atTop_zero)

/-- **Bernoulli's solution**: with logarithmic utility the expected utility is `2 log 2`, the
utility of the payoff four. -/
theorem hasSum_log_petersburg :
    HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * Real.log (2 ^ (n + 1))) (Real.log 4) := by
  have h₁ := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
  have h₂ := hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have h₃ := (h₁.add h₂).mul_left (1 / 2 * Real.log 2)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  convert h₃ using 1
  · funext n
    rw [Real.log_pow]
    push_cast
    ring
  · rw [h4]
    ring

/-- **Menger's observation.** A utility function `u ≥ 0` is bounded if and only if all gambles with
the probabilities of the St Petersburg game have a finite expected utility. So a concave utility
function like the logarithm does not solve the problem in general. -/
theorem bddAbove_iff_summable {X : Type u} {u : X → ℝ} (hu : ∀ x, 0 ≤ u x) :
    BddAbove (Set.range u) ↔
      ∀ x : ℕ → X, Summable fun n => (1 / 2 : ℝ) ^ (n + 1) * u (x n) := by
  constructor
  · rintro ⟨c, hc⟩ x
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (hu _)) (fun n => ?_)
      (hasSum_petersburg_prob.summable.mul_right c)
    exact mul_le_mul_of_nonneg_left (hc ⟨x n, rfl⟩) (by positivity)
  · intro h
    by_contra hb
    have (n : ℕ) : ∃ x, (2 : ℝ) ^ (n + 1) < u x := by
      by_contra! hn
      exact hb ⟨2 ^ (n + 1), by rintro _ ⟨x, rfl⟩; exact hn x⟩
    choose x hx using this
    refine not_summable_petersburg ((h x).of_nonneg_of_le (fun n => by positivity) fun n => ?_)
    exact mul_le_mul_of_nonneg_left (hx n).le (by positivity)

end DecisionTheory
