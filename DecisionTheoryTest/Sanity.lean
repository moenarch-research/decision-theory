/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import DecisionTheory

/-! Each central definition holds in one case and fails in another, and the hypotheses of the main
theorems can be satisfied together. -/

namespace DecisionTheoryTest.Sanity

open DecisionTheory
open Convexity.StdSimplex (single)

/-! ### Axioms -/

/-- The preference for a larger chance of `true` satisfies all axioms. -/
theorem represents_true : Represents (fun b : Bool => if b then 1 else 0)
    fun p q => q.weights true ≤ p.weights true := by
  intro p q
  simp [expect_eq_sum]

example : IsWeakOrder (fun p q : Lottery Bool => q.weights true ≤ p.weights true) ∧
    Independence (fun p q : Lottery Bool => q.weights true ≤ p.weights true) ∧
    Archimedean (fun p q : Lottery Bool => q.weights true ≤ p.weights true) :=
  exists_represents_iff.mpr ⟨_, represents_true⟩

/-- The strict preference is not empty, so the Archimedean axiom is not vacuous there. -/
example : Strict (fun p q : Lottery Bool => q.weights true ≤ p.weights true)
    (single true) (mix half (single true) (single false)) ∧
    Strict (fun p q : Lottery Bool => q.weights true ≤ p.weights true)
      (mix half (single true) (single false)) (single false) := by
  constructor <;> constructor <;> simp [coe_half] <;> norm_num

/-- Equality is not a weak order on lotteries with two outcomes. -/
example : ¬ IsWeakOrder fun p q : Lottery Bool => p = q := by
  intro h
  rcases h.total (single true) (single false) with h | h <;>
    exact absurd (Convexity.StdSimplex.single_injective h) (by simp)

/-- The empty relation satisfies Independence and the Archimedean axiom, but it is not a weak
order. -/
example : Independence (fun _ _ : Lottery Bool => False) ∧
    Archimedean (fun _ _ : Lottery Bool => False) ∧ ¬ IsWeakOrder fun _ _ : Lottery Bool => False :=
  ⟨fun _ _ _ _ _ _ => Iff.rfl, fun _ _ _ h => h.1.elim,
    fun h => (h.total (single true) (single true)).elim id id⟩

/-- Continuity fails for the lexicographic preference. -/
example : ¬ IsContinuous (Lexicographic (X := Fin 3) ![1, 0, 0] ![0, 1, 0]) := fun h =>
  not_archimedean_lexicographic (u := ![1, 0, 0]) (v := ![0, 1, 0]) (x := 0) (y := 1) (z := 2)
    (by simp) (by simp) (by simp) (archimedean_of_isContinuous (isWeakOrder_lexicographic _ _) h)

/-- A negative multiple of a utility function does not represent the preference. -/
example : ¬ Represents (fun b : Bool => if b then -1 else 0)
    fun p q : Lottery Bool => q.weights true ≤ p.weights true := by
  intro h
  have := (h (single true) (single false)).mp (by simp)
  simp at this
  norm_num at this

/-- The theorem of von Neumann and Morgenstern for infinitely many outcomes, with an unbounded
utility. -/
example : ∃ u : ℕ → ℝ, Represents u fun p q => expect (↑) q ≤ expect (↑) p :=
  exists_represents (X := ℕ) (Represents.isWeakOrder (u := (↑)) fun _ _ => Iff.rfl)
    (Represents.independence (u := (↑)) fun _ _ => Iff.rfl)
    (Represents.archimedean (u := (↑)) fun _ _ => Iff.rfl)

/-! ### Risk -/

example : RiskAverse Set.univ fun x => 2 * x + 1 :=
  (riskAverse_iff_concaveOn convex_univ).mpr
    ⟨convex_univ, fun x _ y _ a b _ _ hab => by
      simp only [smul_eq_mul]
      exact le_of_eq (by linear_combination hab)⟩

/-- An affine utility function is not strictly averse to risk. -/
example : ¬ StrictlyRiskAverse Set.univ fun x => x := by
  intro h
  refine (h (mix half (single 0) (single 1)) (fun _ _ => trivial) fun x hx => ?_).false
  have h₀ := DFunLike.congr_fun (congrArg (·.weights) hx) 0
  simp [coe_half, Finsupp.single_apply] at h₀
  split_ifs at h₀ <;> norm_num at h₀

/-- The strictly concave function `-x²` is strictly averse to risk. -/
example : StrictlyRiskAverse Set.univ fun x => -x ^ 2 := by
  refine (strictlyRiskAverse_iff_strictConcaveOn convex_univ).mpr
    ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have : 0 < a * b * (x - y) ^ 2 := by
    have := sub_ne_zero.mpr hxy
    positivity
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith

/-- The comparison of agents: whoever maximises `-x²` for amounts below zero is more averse to risk
than an agent who is neutral, and not conversely. -/
example : MoreRiskAverse (Set.Iic 0) (fun x => -x ^ 2) id ∧
    ¬ MoreRiskAverse (Set.Iic 0) id fun x => -x ^ 2 := by
  constructor
  · refine (moreRiskAverse_iff_exists_concaveOn (convex_Iic 0) continuousOn_id
      (strictMono_id.strictMonoOn _)).mpr ⟨fun x => -x ^ 2, ?_, fun x _ => rfl⟩
    rw [Set.image_id]
    refine ⟨convex_Iic 0, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  · intro h
    -- The lottery on `-1` and `-7` has the certainty equivalent `-5`, but the mean `-4`.
    have := h (mix half (single (-1)) (single (-7)))
      ((lotteryOn_single (by norm_num)).mix (lotteryOn_single (by norm_num)) _) (-5) (by norm_num)
      (by
        rw [IsCertaintyEquivalent, expect_mix, expect_single, expect_single, coe_half]
        norm_num)
    rw [expect_mix, expect_single, expect_single, coe_half] at this
    norm_num at this

/-! ### Coherent prices -/

/-- The finite and the cofinite sets of natural numbers. -/
def finCofin : Set (Set ℕ) := {A | A.Finite ∨ Aᶜ.Finite}

theorem isAlgebra_finCofin : IsAlgebra finCofin where
  univ_mem := .inr (by simp)
  compl_mem h := by
    rcases h with h | h
    exacts [.inr (by rwa [compl_compl]), .inl h]
  union_mem := by
    rintro A B (hA | hA) (hB | hB)
    · exact .inl (hA.union hB)
    all_goals
      refine .inr ?_
      rw [Set.compl_union]
    · exact hB.subset Set.inter_subset_right
    · exact hA.subset Set.inter_subset_left
    · exact hA.subset Set.inter_subset_left

open Classical in
/-- **A probability that is finitely additive and not countably additive** is coherent: price zero
for finite sets and price one for cofinite sets. -/
example : Coherent finCofin fun A => if A.Finite then 0 else 1 := by
  refine (coherent_iff_isProbabilityOn isAlgebra_finCofin).mpr ⟨fun _ => ?_, ?_, ?_⟩
  · split_ifs <;> norm_num
  · exact ite_eq_right Set.infinite_univ
  · intro A B hA hB hAB
    by_cases h₁ : A.Finite
    · by_cases h₂ : B.Finite
      · simp [h₁, h₂]
      · simp [h₁, h₂]
    · by_cases h₂ : B.Finite
      · simp [h₁, h₂]
      · -- Two cofinite sets are not disjoint.
        refine absurd ?_ h₂
        exact (hA.resolve_left h₁).subset fun x hx hxA => Set.disjoint_left.mp hAB hxA hx

/-- Prices that are not additive are not coherent. -/
example : ¬ Coherent (Set.univ : Set (Set Bool)) fun _ => 1 := by
  intro h
  have hq := (coherent_iff_isProbabilityOn ⟨trivial, fun _ => trivial, fun _ _ => trivial⟩).mp h
  have := hq.union
    (A := {true}) (B := {false}) trivial trivial (by simp)
  norm_num at this

/-- Coherence only excludes a loss in every state. If the price of `{true}` is one, then who buys it
loses in one state and wins in none. The prices are coherent all the same. -/
example : Coherent (Set.univ : Set (Set Bool)) (indicator · true) ∧
    (∀ ω, 1 * (indicator {true} ω - indicator {true} true) ≤ 0) ∧
    1 * (indicator {true} false - indicator {true} true) < 0 := by
  refine ⟨(coherent_iff_isProbabilityOn ⟨trivial, fun _ => trivial, fun _ _ => trivial⟩).mpr
    ⟨fun _ => ?_, by simp [indicator], fun {A B} _ _ h => ?_⟩, fun ω => ?_, by simp [indicator]⟩
  · unfold indicator
    split_ifs <;> norm_num
  · unfold indicator
    by_cases hA : true ∈ A
    · rw [ite_eq_left (show true ∈ A ∪ B from .inl hA), ite_eq_left hA,
        ite_eq_right (Set.disjoint_left.mp h hA), add_zero]
    · by_cases hB : true ∈ B
      · rw [ite_eq_left (show true ∈ A ∪ B from .inr hB), ite_eq_right hA, ite_eq_left hB,
          zero_add]
      · rw [ite_eq_right (show true ∉ A ∪ B from not_or.mpr ⟨hA, hB⟩), ite_eq_right hA,
          ite_eq_right hB, zero_add]
  · cases ω <;> simp [indicator]

/-- Prices for a single event are coherent if they lie between zero and one. Both signs of the stake
are needed for this: a price above one is refuted by buying, and a price below zero by selling. -/
example : ¬ Coherent ({{true}} : Set (Set Bool)) (fun _ => 1.5) ∧
    ¬ Coherent ({{true}} : Set (Set Bool)) (fun _ => -0.5) := by
  refine ⟨fun h => h {{true}} (by simp) (fun _ => 1) fun ω => ?_,
    fun h => h {{true}} (by simp) (fun _ => -1) fun ω => ?_⟩ <;>
  · rw [Finset.sum_singleton]
    cases ω <;> norm_num [indicator]

/-- Not every collection of sets is an algebra. -/
example : ¬ IsAlgebra ({Set.univ} : Set (Set Bool)) := by
  intro h
  have : (Set.univ : Set Bool)ᶜ = Set.univ := h.compl_mem rfl
  simp at this

/-- Without any state everything is a Dutch book, and there is no probability. -/
example : IsDutchBook (Ω := Empty) (fun (_ : Fin 1) _ => 0) 0 0 := fun ω => ω.elim

/-! ### Domination -/

example : Dominates ![1, 1] ![1, (0 : ℝ)] ∧ ¬ StrictlyDominates ![1, 1] ![1, (0 : ℝ)] := by
  refine ⟨⟨fun θ => ?_, 1, by simp⟩, fun h => by simpa using h 0⟩
  fin_cases θ <;> simp

/-- Nothing dominates itself. -/
example (x : Bool → ℝ) : ¬ Dominates x x := fun ⟨_, _, h⟩ => h.false

/-- The cone generated by the number one is the closed half line. -/
example : coneOf (fun _ : Unit => (1 : ℝ)) Finset.univ = Set.Ici 0 := by
  ext x
  constructor
  · rintro ⟨c, hc, rfl⟩
    simpa using hc () (Finset.mem_univ _)
  · intro hx
    exact ⟨fun _ => x, fun _ _ => hx, by simp⟩

/-- An option that no other option dominates can be dominated by a mixture. The two extreme options
are not dominated by a mixture. -/
example : let U : Fin 3 → Fin 2 → ℝ := ![![3, 0], ![0, 3], ![1, 1]]
    ¬ MixedAdmissible U 2 ∧ MixedAdmissible U 0 := by
  intro U
  constructor
  · refine fun h => h ⟨mix half (single 0) (single 1), fun θ => ?_, 0, ?_⟩
    · rw [mixedPayoff, expect_mix, expect_single, expect_single, coe_half]
      fin_cases θ <;> norm_num [U]
    · rw [mixedPayoff, expect_mix, expect_single, expect_single, coe_half]
      norm_num [U]
  · refine IsBayes.mixedAdmissible (P := mix half (single 0) (single 1)) (fun d => ?_) fun θ => ?_
    · rw [expect_mix, expect_mix, coe_half]
      fin_cases d <;> norm_num [U]
    · fin_cases θ <;> norm_num [coe_half]

/-! ### Values of the functions -/

/-- Two lotteries with the same chance of `true` are indifferent, and `true` is not indifferent to
`false`. -/
example : Indifferent (fun p q : Lottery Bool => q.weights true ≤ p.weights true)
      (mix half (single true) (single false)) (mix half (single false) (single true)) ∧
    ¬ Indifferent (fun p q : Lottery Bool => q.weights true ≤ p.weights true)
      (single true) (single false) := by
  rw [represents_true.indifferent_iff, represents_true.indifferent_iff]
  norm_num [coe_half]

/-- The proportion belongs to the first lottery: `1/4` of `true` is a chance of `1/4`. -/
example : (mix ⟨1 / 4, by norm_num, by norm_num⟩ (single true) (single false)).weights true
    = 1 / 4 := by
  simp

/-- The probability of an event is the sum of the weights of its elements. -/
example {Ω : Type} [Fintype Ω] [DecidableEq Ω] (P : Lottery Ω) (A : Finset Ω) :
    prob P A = ∑ ω ∈ A, P.weights ω := by
  simp [prob, expect_eq_sum, indicator]

/-- A bet on `A` given `B` at the price `r`: one gets `1 - r` if both occur, loses `r` if only `B`
occurs, and nothing happens if `B` does not occur, whether `A` occurs or not. -/
example (r : ℝ) :
    [(true, true), (false, true), (true, false), (false, false)].map
      (conditionalBet {ω : Bool × Bool | ω.1 = true} {ω | ω.2 = true} r) = [1 - r, -r, 0, 0] := by
  simp [conditionalBet, indicator]

/-- The outcomes `1` and `2` are positive. A lottery with the outcomes `-1` and `2` is not one on
the positive numbers, even though its mean is positive. -/
example : LotteryOn (Set.Ioi 0) (mix half (single 1) (single 2)) ∧
    ¬ LotteryOn (Set.Ioi 0) (mix half (single (-1)) (single 2)) ∧
    0 < mean (mix half (single (-1)) (single 2)) := by
  refine ⟨(lotteryOn_single (by norm_num)).mix (lotteryOn_single (by norm_num)) _, fun h => ?_, ?_⟩
  · have := h (-1) (by norm_num [coe_half, Finsupp.single_apply])
    norm_num at this
  · rw [mean_mix, mean_single, mean_single, coe_half]
    norm_num

/-- For finite utilities `expectInf` is the usual expected value: here the mean of `3` and `5`. -/
example : expectInf ![3, 5] (mix half (single 0) (single 1)) = 4 := by
  have h (p : Lottery (Fin 2)) : expectInf ![3, 5] p =
      ENNReal.ofReal (p.weights 0) * 3 + ENNReal.ofReal (p.weights 1) * 5 := by
    rw [expectInf, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    rfl
  rw [h, ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_ofNat 5, ← ENNReal.ofReal_ofNat 4,
    ← ENNReal.ofReal_mul (by norm_num [coe_half]), ← ENNReal.ofReal_mul (by norm_num [coe_half]),
    ← ENNReal.ofReal_add (by norm_num [coe_half]) (by norm_num [coe_half])]
  congr 1
  norm_num [coe_half]

/-! ### The urn of Ellsberg -/

open Ellsberg Ellsberg.Colour

/-- There are three colours. -/
example : Fintype.card Colour = 3 := rfl

/-- The colours that win, for each of the four bets. -/
example : Finset.univ.filter (betRed · = true) = {red} ∧
    Finset.univ.filter (betBlack · = true) = {black} ∧
    Finset.univ.filter (betRedYellow · = true) = {red, yellow} ∧
    Finset.univ.filter (betBlackYellow · = true) = {black, yellow} := by decide

/-- The two pairs of bets differ only by the common winning colour yellow. This is why the
sure-thing principle asks for the same choice in both. -/
example (c : Colour) : betRedYellow c = (betRed c || decide (c = yellow)) ∧
    betBlackYellow c = (betBlack c || decide (c = yellow)) := by cases c <;> decide

/-- One gets one for a bet that is won and nothing for one that is lost. -/
example : payoff true = 1 ∧ payoff false = 0 := by simp [payoff]

/-- An urn with `n` black balls among 90, of which 30 are red. -/
noncomputable def urn (n : Fin 61) : Lottery Colour :=
  mix ⟨1 / 3, by norm_num, by norm_num⟩ (single red)
    (mix ⟨n / 60, by positivity, by
      rw [div_le_one (by norm_num)]
      exact_mod_cast Nat.le_of_lt_succ n.2⟩ (single black) (single yellow))

/-- The number of balls of each colour, divided by 90. -/
theorem weights_urn (n : Fin 61) : (urn n).weights red = 30 / 90 ∧
    (urn n).weights black = n / 90 ∧ (urn n).weights yellow = (60 - n) / 90 := by
  simp only [urn, weights_mix, Convexity.StdSimplex.weights_single, add_apply, smul_apply,
    smul_eq_mul, Finsupp.single_apply]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num <;> ring

/-- All these urns are allowed. An urn with red balls only is not, and neither is one without red
balls. -/
example : (∀ n, urn n ∈ priors) ∧ single red ∉ priors ∧ single yellow ∉ priors := by
  refine ⟨fun n => (weights_urn n).1.trans (by norm_num), fun h => ?_, fun h => ?_⟩
  all_goals
    have h : (single _ : Lottery Colour).weights red = 1 / 3 := h
    norm_num at h

/-- The expected payoff of a bet is the number of winning balls divided by 90. Only for red, and for
black or yellow, it does not depend on the urn. -/
example (n : Fin 61) : expect (payoff ∘ betRed) (urn n) = 30 / 90 ∧
    expect (payoff ∘ betBlack) (urn n) = n / 90 ∧
    expect (payoff ∘ betRedYellow) (urn n) = (90 - n) / 90 ∧
    expect (payoff ∘ betBlackYellow) (urn n) = 60 / 90 := by
  obtain ⟨h₁, h₂, h₃⟩ := weights_urn n
  simp only [expect_colour, h₁, h₂, h₃, Function.comp, payoff, betRed, betBlack, betRedYellow,
    betBlackYellow, decide_true, reduceCtorEq, decide_false, ne_eq, not_true_eq_false,
    not_false_eq_true, ite_true, Bool.false_eq_true, ite_false]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

end DecisionTheoryTest.Sanity
