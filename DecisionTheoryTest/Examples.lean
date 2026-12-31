/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import DecisionTheory

/-! Textbook examples. -/

namespace DecisionTheoryTest.Examples

open DecisionTheory
open Convexity.StdSimplex (single)

/-! ### 1. A coin toss for 100, and the square root utility -/

/-- Zero or one hundred with equal chances. -/
noncomputable def coin : Lottery ℝ := mix half (single 0) (single 100)

example : mean coin = 50 := by
  rw [coin, mean_mix, mean_single, mean_single, coe_half]
  norm_num

/-- The certainty equivalent is 25, so the risk premium is 25. -/
example : IsCertaintyEquivalent Real.sqrt coin 25 := by
  have h₁ : √(25 : ℝ) = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h₂ : √(100 : ℝ) = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [IsCertaintyEquivalent, coin, expect_mix, expect_single, expect_single, coe_half, h₁, h₂,
    Real.sqrt_zero]
  norm_num

/-! ### 2. Risk aversion and risk seeking -/

/-- The identity is neutral to risk: the expected utility is the utility of the mean. -/
example (p : Lottery ℝ) : expect id p = id (mean p) := rfl

/-- The square is not averse to risk on the interval from 0 to 100. -/
example : ¬ RiskAverse (Set.Icc 0 100) fun x => x ^ 2 := by
  intro h
  have := h coin ((lotteryOn_single (by norm_num)).mix (lotteryOn_single (by norm_num)) _)
  rw [coin, mean_mix, mean_single, mean_single, expect_mix, expect_single, expect_single,
    coe_half] at this
  norm_num at this

/-! ### 3. Calibration of utilities

The utility of an outcome is the chance of the best outcome in an equivalent gamble. -/

example {X : Type} {R : Lottery X → Lottery X → Prop} {u : X → ℝ} (hu : Represents u R)
    {best worst x : X} (h₁ : u best = 1) (h₀ : u worst = 0) (t : unitInterval)
    (ht : Indifferent R (single x) (mix t (single best) (single worst))) : u x = t := by
  have := hu.indifferent_iff.mp ht
  simpa [h₁, h₀] using this

/-- Two utility functions for the same preference that agree on two outcomes of different value are
equal. -/
example {X : Type} {R : Lottery X → Lottery X → Prop} {u v : X → ℝ} (hu : Represents u R)
    (hv : Represents v R) {x y : X} (hxy : u x ≠ u y) (hx : u x = v x) (hy : u y = v y) :
    u = v := by
  obtain ⟨a, b, -, h⟩ := hu.unique hv
  have h₁ := h x
  have h₂ := h y
  have ha : a = 1 := by
    have : (a - 1) * (u x - u y) = 0 := by linear_combination h₂ - h₁ + hy - hx
    have := (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hxy)
    linarith
  subst ha
  funext z
  linarith [h z]

/-! ### 4. Allais -/

/-- Who prefers one million for certain to option `B` must prefer option `C` to option `D`. -/
example (u : Fin 3 → ℝ) (h : expect u Allais.optionB < expect u Allais.optionA) :
    expect u Allais.optionD ≤ expect u Allais.optionC :=
  not_lt.mp fun h' => Allais.not_represents u ⟨h, h'⟩

/-! ### 5. A Dutch book

The prices 0.6 for an event and 0.6 for its complement are too high. Whoever buys both bets loses
0.2 in any case. -/

example (A : Set Bool) : IsDutchBook ![indicator A, indicator Aᶜ] ![0.6, 0.6] ![1, 1] := by
  intro ω
  by_cases h : ω ∈ A <;> simp [indicator, h] <;> norm_num

/-- The prices 0.6 and 0.4 are fair. -/
example : ¬ ∃ s, IsDutchBook ![indicator {true}, indicator {true}ᶜ] ![0.6, 0.4] s := by
  refine (not_exists_isDutchBook_iff (Set.toFinite _)).mpr
    ⟨mix ⟨0.6, by norm_num, by norm_num⟩ (single true) (single false), fun i => ?_⟩
  fin_cases i <;> norm_num [indicator]

/-! ### 6. Conditional bets

A price for the conditional bet that differs from the conditional probability allows a Dutch book.
-/

example {Ω : Type} (A B : Set Ω) :
    ∃ s, IsDutchBook ![indicator (A ∩ B), indicator B, conditionalBet A B 0.3]
      ![0.1, 0.5, 0] s := by
  by_contra h
  have := (not_exists_isDutchBook_conditional_iff.mp h).2
  norm_num at this

/-! ### 7. The umbrella

The states are rain and sun. The options are to take an umbrella or not. -/

/-- Utilities: `0` is to take the umbrella, `1` is to leave it at home; state `0` is rain. -/
def umbrella : Fin 2 → Fin 2 → ℝ := ![![7, 7], ![0, 10]]

/-- With a chance of rain of one half it is best to take the umbrella. -/
example : IsBayes (mix half (single 0) (single 1)) umbrella 0 := by
  intro d
  rw [expect_mix, expect_mix, coe_half]
  fin_cases d <;> norm_num [umbrella]

/-- With a chance of rain of one tenth it is best to leave it at home. -/
example : IsBayes (mix ⟨1 / 10, by norm_num, by norm_num⟩ (single 0) (single 1)) umbrella 1 := by
  intro d
  rw [expect_mix, expect_mix]
  fin_cases d <;> norm_num [umbrella]

/-! ### 8. Domination by a mixture

The third option is not dominated by one of the others, but a fair coin toss between them is better
in both states. -/

/-- The payoffs of the three options. -/
def three : Fin 3 → Fin 2 → ℝ := ![![3, 0], ![0, 3], ![1, 1]]

example : Admissible three 2 := by
  rintro ⟨d, h, θ, hθ⟩
  fin_cases d
  · have := h 1
    norm_num [three] at this
  · have := h 0
    norm_num [three] at this
  · exact hθ.false

theorem strictlyDominated : ∃ p, StrictlyDominates (mixedPayoff three p) (three 2) := by
  refine ⟨mix half (single 0) (single 1), fun θ => ?_⟩
  rw [mixedPayoff, expect_mix, expect_single, expect_single, coe_half]
  fin_cases θ <;> norm_num [three]

/-- So it is not a Bayes option for any prior. -/
example : ¬ ∃ P, IsBayes P three 2 :=
  fun h => not_exists_strictlyDominates_iff.mpr h strictlyDominated

/-! ### 9. A Bayes option that is dominated

If the prior gives no chance to one state, then a dominated option can be a Bayes option. -/

/-- The second option is better in the second state, and the same in the first. -/
def weak : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![1, 1]]

example : IsBayes (single 0) weak 0 ∧ ¬ Admissible weak 0 := by
  refine ⟨fun d => ?_, fun h => h ⟨1, fun θ => ?_, 1, ?_⟩⟩
  · rw [expect_single, expect_single]
    fin_cases d <;> simp [weak]
  · fin_cases θ <;> simp [weak]
  · simp [weak]

/-- For priors with full support it is not a Bayes option. -/
example : ¬ ∃ P : Lottery (Fin 2), (∀ θ, 0 < P.weights θ) ∧ IsBayes P weak 0 := by
  rintro ⟨P, hP, h⟩
  refine (h.mixedAdmissible hP).admissible ⟨1, fun θ => ?_, 1, ?_⟩
  · fin_cases θ <;> simp [weak]
  · simp [weak]

/-! ### 10. Pascal's wager -/

/-- Outcomes: `0` infinite, `1` a pleasant life, `2` a dull life. The preference by expected value
does not distinguish a chance of one half of the infinite outcome from certainty. -/
example : expectInf ![⊤, 1, 0] (mix half (single 0) (single 2)) =
    expectInf ![⊤, 1, 0] (single 0) := by
  rw [expectInf_single, expectInf_eq_top (x := (0 : Fin 3)) rfl]
  · rfl
  · simp [coe_half]

end DecisionTheoryTest.Examples
