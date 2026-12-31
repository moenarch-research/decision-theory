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

end DecisionTheoryTest.Sanity
