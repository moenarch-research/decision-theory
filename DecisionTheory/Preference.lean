/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import DecisionTheory.Lottery
public import Mathlib.Topology.Order.ProjIcc

/-!
# The axioms of von Neumann and Morgenstern

A preference is a relation on lotteries, where `R p q` says that `p` is at least as good as `q`. The
axioms are the usual ones: the preference is a weak order, and it satisfies Independence and the
Archimedean axiom.

Independence is stated here for the weak preference and as an equivalence, as in Definition 6.B.4 of
Mas-Colell, Whinston and Green. Other authors state it for the strict preference, or only as an
implication. The Archimedean axiom is the one of Fishburn and Kreps. It is
implied by the continuity axiom of Herstein and Milnor (`archimedean_of_isContinuous`).

## Main definitions

* `DecisionTheory.IsWeakOrder`, `DecisionTheory.Independence`, `DecisionTheory.Archimedean`,
  `DecisionTheory.IsContinuous`.
* `DecisionTheory.Strict`, `DecisionTheory.Indifferent`.
* `DecisionTheory.Represents`: the utility function `u` represents the preference by expected
  utility.

## References

* J. von Neumann and O. Morgenstern, *Theory of Games and Economic Behavior*, second edition, 1947
* I. N. Herstein and J. Milnor, *An axiomatic approach to measurable utility*, Econometrica 21
  (1953)
* P. C. Fishburn, *Utility Theory for Decision Making*, 1970
* A. Mas-Colell, M. D. Whinston and J. R. Green, *Microeconomic Theory*, 1995, ch. 6
-/

@[expose] public section

namespace DecisionTheory

universe u

variable {X : Type u} {R : Lottery X → Lottery X → Prop}

/-- A weak order: all lotteries are comparable, and the preference is transitive. -/
structure IsWeakOrder (R : Lottery X → Lottery X → Prop) : Prop where
  /-- Any two lotteries are comparable. -/
  total (p q : Lottery X) : R p q ∨ R q p
  /-- Transitivity. -/
  trans {p q r : Lottery X} : R p q → R q r → R p r

/-- Strict preference: `p` is at least as good as `q`, but not conversely. -/
def Strict (R : Lottery X → Lottery X → Prop) (p q : Lottery X) : Prop := R p q ∧ ¬ R q p

/-- Indifference. -/
def Indifferent (R : Lottery X → Lottery X → Prop) (p q : Lottery X) : Prop := R p q ∧ R q p

/-- **Independence**: the preference between two lotteries is the same after both are mixed with a
third lottery in the same proportion. -/
def Independence (R : Lottery X → Lottery X → Prop) : Prop :=
  ∀ (p q r : Lottery X) (t : unitInterval), 0 < (t : ℝ) → (t : ℝ) < 1 →
    (R (mix t p r) (mix t q r) ↔ R p q)

/-- **The Archimedean axiom**: if `p` is better than `q` and `q` better than `r`, then a mixture of
`p` with a little of `r` is still better than `q`, and a mixture of `r` with a little of `p` is
still worse. -/
def Archimedean (R : Lottery X → Lottery X → Prop) : Prop :=
  ∀ p q r : Lottery X, Strict R p q → Strict R q r →
    (∃ s : unitInterval, 0 < (s : ℝ) ∧ (s : ℝ) < 1 ∧ Strict R (mix s p r) q) ∧
      ∃ t : unitInterval, 0 < (t : ℝ) ∧ (t : ℝ) < 1 ∧ Strict R q (mix t p r)

/-- **Continuity** in the sense of Herstein and Milnor: the proportions for which a mixture is at
least as good as `q` form a closed set, and so do those for which it is at most as good. -/
def IsContinuous (R : Lottery X → Lottery X → Prop) : Prop :=
  ∀ p q r : Lottery X, IsClosed {t : unitInterval | R (mix t p r) q} ∧
    IsClosed {t : unitInterval | R q (mix t p r)}

/-- The utility function `u` represents the preference `R` by expected utility. -/
def Represents (u : X → ℝ) (R : Lottery X → Lottery X → Prop) : Prop :=
  ∀ p q, R p q ↔ expect u q ≤ expect u p

namespace IsWeakOrder

variable (hR : IsWeakOrder R)
include hR

/-- In a weak order every lottery is at least as good as itself. -/
theorem refl (p : Lottery X) : R p p := (hR.total p p).elim id id

/-- In a weak order `p` is better than `q` if and only if `q` is not at least as good as `p`. -/
theorem strict_iff {p q : Lottery X} : Strict R p q ↔ ¬ R q p :=
  ⟨And.right, fun h => ⟨(hR.total p q).resolve_right h, h⟩⟩

/-- What is better than something is better than everything that is at most as good. -/
theorem strict_of_strict_of_le {p q r : Lottery X} (h : Strict R p q) (h' : R q r) :
    Strict R p r :=
  hR.strict_iff.mpr fun hn => h.2 (hR.trans h' hn)

/-- What is at least as good as something is better than everything that is worse. -/
theorem strict_of_le_of_strict {p q r : Lottery X} (h : R p q) (h' : Strict R q r) :
    Strict R p r :=
  hR.strict_iff.mpr fun hn => h'.2 (hR.trans hn h)

/-- The opposite of a weak order. -/
theorem flip : IsWeakOrder (flip R) :=
  ⟨fun p q => hR.total q p, fun h₁ h₂ => hR.trans h₂ h₁⟩

/-- Under Independence the strict preference is also kept by mixtures. -/
theorem strict_mix_iff (hI : Independence R) {p q r : Lottery X} {t : unitInterval}
    (h₀ : 0 < (t : ℝ)) (h₁ : (t : ℝ) < 1) :
    Strict R (mix t p r) (mix t q r) ↔ Strict R p q := by
  rw [hR.strict_iff, hR.strict_iff, hI q p r t h₀ h₁]

end IsWeakOrder

/-- The opposite of a preference with Independence satisfies Independence. -/
theorem Independence.flip (hI : Independence R) : Independence (flip R) :=
  fun p q r t h₀ h₁ => hI q p r t h₀ h₁

/-- Independence in the second component of a mixture. -/
theorem Independence.right (hI : Independence R) {p q r : Lottery X} {t : unitInterval}
    (h₀ : 0 < (t : ℝ)) (h₁ : (t : ℝ) < 1) : R (mix t r p) (mix t r q) ↔ R p q := by
  rw [mix_symm t r p, mix_symm t r q]
  refine hI p q r _ ?_ ?_ <;> simp [h₀, h₁]

/-- The opposite of an Archimedean preference is Archimedean. -/
theorem Archimedean.flip (hA : Archimedean R) : Archimedean (flip R) := by
  intro p q r hpq hqr
  obtain ⟨⟨s, hs₀, hs₁, hs⟩, t, ht₀, ht₁, ht⟩ := hA r q p hqr hpq
  rw [mix_symm] at hs ht
  exact ⟨⟨_, by simp [ht₁], by simp [ht₀], ht⟩, _, by simp [hs₁], by simp [hs₀], hs⟩

/-- **Continuity implies the Archimedean axiom.** -/
theorem archimedean_of_isContinuous (hR : IsWeakOrder R) (hC : IsContinuous R) :
    Archimedean R := by
  -- Near `1` a mixture of `p` and `r` is outside a closed set that does not contain `p`.
  have key {S : Set unitInterval} (hS : IsClosed S) (h1 : (1 : unitInterval) ∉ S) :
      ∃ t : unitInterval, 0 < (t : ℝ) ∧ (t : ℝ) < 1 ∧ t ∉ S := by
    have hcont : Continuous fun x : ℝ => Set.projIcc (0 : ℝ) 1 zero_le_one x :=
      continuous_projIcc
    have hopen := (hS.preimage hcont).isOpen_compl
    have hmem : (1 : ℝ) ∈ ((fun x : ℝ => Set.projIcc (0 : ℝ) 1 zero_le_one x) ⁻¹' S)ᶜ := by
      change Set.projIcc (0 : ℝ) 1 zero_le_one 1 ∉ S
      rwa [Set.projIcc_right]
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 1 hmem
    have hδ₀ : 0 < min (ε / 2) (1 / 2) := by positivity
    have hδ₁ : min (ε / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    have hδ₂ : min (ε / 2) (1 / 2) < ε := (min_le_left _ _).trans_lt (by linarith)
    have hIcc : 1 - min (ε / 2) (1 / 2) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    refine ⟨⟨_, hIcc⟩, by linarith, by linarith,
      fun hn => ?_⟩
    refine hball (a := 1 - min (ε / 2) (1 / 2)) ?_ ?_
    · rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ₀]
      exact hδ₂
    · change Set.projIcc (0 : ℝ) 1 zero_le_one _ ∈ S
      rwa [Set.projIcc_of_mem zero_le_one hIcc]
  intro p q r hpq hqr
  constructor
  · obtain ⟨t, h₀, h₁, ht⟩ := key (hC p q r).2 (by simpa using hpq.2)
    exact ⟨t, h₀, h₁, hR.strict_iff.mpr ht⟩
  · obtain ⟨t, h₀, h₁, ht⟩ := key (hC r q p).1 (by simpa using hqr.2)
    refine ⟨unitInterval.symm t, by simp [h₁], by simp [h₀], hR.strict_iff.mpr ?_⟩
    rwa [← mix_symm]

namespace Represents

variable {u : X → ℝ} (hu : Represents u R)
include hu

/-- A preference that is represented by expected utility is a weak order. -/
theorem isWeakOrder : IsWeakOrder R :=
  ⟨fun p q => by rw [hu, hu]; exact le_total _ _, fun h₁ h₂ => by
    rw [hu] at h₁ h₂ ⊢
    exact h₂.trans h₁⟩

/-- If `u` represents the preference, then `p` is better than `q` if and only if its expected
utility is larger. -/
theorem strict_iff {p q : Lottery X} : Strict R p q ↔ expect u q < expect u p := by
  rw [hu.isWeakOrder.strict_iff, hu, not_le]

/-- If `u` represents the preference, then two lotteries are indifferent if and only if they have
the same expected utility. -/
theorem indifferent_iff {p q : Lottery X} : Indifferent R p q ↔ expect u p = expect u q := by
  rw [Indifferent, hu, hu, and_comm, le_antisymm_iff]

/-- A preference that is represented by expected utility satisfies Independence. -/
theorem independence : Independence R := by
  intro p q r t h₀ _
  rw [hu, hu, expect_mix, expect_mix, add_le_add_iff_right, mul_le_mul_iff_right₀ h₀]

/-- A preference that is represented by expected utility is continuous. -/
theorem isContinuous : IsContinuous R := by
  intro p q r
  have hcont : Continuous fun t : unitInterval => expect u (mix t p r) := by
    simp only [expect_mix]
    fun_prop
  simp only [hu _ _]
  exact ⟨isClosed_le continuous_const hcont, isClosed_le hcont continuous_const⟩

/-- A preference that is represented by expected utility is Archimedean. -/
theorem archimedean : Archimedean R :=
  archimedean_of_isContinuous hu.isWeakOrder hu.isContinuous

end Represents

end DecisionTheory
