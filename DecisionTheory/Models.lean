/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import DecisionTheory.Preference
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Topology.Order.LeftRightNhds

/-!
# Independence of the axioms

For each axiom of von Neumann and Morgenstern there is a preference that violates it and satisfies
the others:

* without Independence: how far the chance of the first outcome is from one half;
* without the Archimedean axiom: a lexicographic preference;
* without transitivity: better in at least one of two respects;
* without completeness: the same lottery, or better in both of two respects.

Two of the examples are of independent interest. Lexicographic preferences for two utility functions
always satisfy the other axioms. And expected utility with an infinite value, as in Pascal's wager,
violates Independence as well as the Archimedean axiom.

## Main definitions

* `DecisionTheory.Lexicographic`: the first utility function decides, and the second one breaks
  ties.
* `DecisionTheory.expectInf`: expected utility with values in `[0, ∞]`.

## Main statements

* `DecisionTheory.exists_not_independence`, `DecisionTheory.exists_not_archimedean`,
  `DecisionTheory.exists_not_transitive`, `DecisionTheory.exists_not_total`.
* `DecisionTheory.not_archimedean_lexicographic`.
* `DecisionTheory.not_independence_expectInf`, `DecisionTheory.not_archimedean_expectInf`.

## References

* P. C. Fishburn, *Utility Theory for Decision Making*, 1970
* M. Hausner, *Multidimensional utilities*, in: Decision Processes, 1954
-/

@[expose] public section

namespace DecisionTheory

universe u

open Convexity.StdSimplex (single)

variable {X : Type u}

/-! ### Without Independence -/

/-- The proportion one half. -/
noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

theorem coe_half : (half : ℝ) = 1 / 2 := rfl

/-- **Independence does not follow from the other axioms.** -/
theorem exists_not_independence : ∃ R : Lottery (Fin 2) → Lottery (Fin 2) → Prop,
    IsWeakOrder R ∧ Archimedean R ∧ ¬ Independence R := by
  let V (p : Lottery (Fin 2)) : ℝ := |p.weights 0 - 1 / 2|
  let R (p q : Lottery (Fin 2)) : Prop := V q ≤ V p
  have hR : IsWeakOrder R := ⟨fun p q => le_total _ _, fun h₁ h₂ => h₂.trans h₁⟩
  refine ⟨R, hR, archimedean_of_isContinuous hR fun p q r => ?_, fun h => ?_⟩
  · have hcont : Continuous fun t : unitInterval => V (mix t p r) := by
      simp only [V, weights_mix, add_apply, smul_apply, smul_eq_mul]
      fun_prop
    exact ⟨isClosed_le continuous_const hcont, isClosed_le hcont continuous_const⟩
  · have := (h (single 1) (single 0) (single 0) half (by norm_num [coe_half])
      (by norm_num [coe_half])).mpr (by
        change V _ ≤ V _
        simp [V]
        norm_num)
    change V _ ≤ V _ at this
    norm_num [V, coe_half] at this

/-! ### Without the Archimedean axiom -/

/-- **Lexicographic preference**: the expected value of `u` decides, and if it is the same, the
expected value of `v`. -/
def Lexicographic (u v : X → ℝ) (p q : Lottery X) : Prop :=
  expect u q < expect u p ∨ expect u q = expect u p ∧ expect v q ≤ expect v p

/-- A lexicographic preference is a weak order. -/
theorem isWeakOrder_lexicographic (u v : X → ℝ) : IsWeakOrder (Lexicographic u v) where
  total p q := by
    rcases lt_trichotomy (expect u q) (expect u p) with h | h | h
    · exact .inl (.inl h)
    · exact (le_total (expect v q) (expect v p)).imp (fun h' => .inr ⟨h, h'⟩)
        fun h' => .inr ⟨h.symm, h'⟩
    · exact .inr (.inl h)
  trans {p q r} := by
    rintro (h₁ | ⟨h₁, h₁'⟩) (h₂ | ⟨h₂, h₂'⟩)
    · exact .inl (h₂.trans h₁)
    · exact .inl (h₂.trans_lt h₁)
    · exact .inl (h₂.trans_eq h₁)
    · exact .inr ⟨h₂.trans h₁, h₂'.trans h₁'⟩

/-- A lexicographic preference satisfies Independence. -/
theorem independence_lexicographic (u v : X → ℝ) : Independence (Lexicographic u v) := by
  intro p q r t h₀ _
  simp only [Lexicographic, expect_mix, add_lt_add_iff_right, add_left_inj, add_le_add_iff_right,
    mul_lt_mul_iff_right₀ h₀, mul_le_mul_iff_right₀ h₀, mul_right_inj' h₀.ne']

/-- **Lexicographic preferences are not Archimedean**, if there are an outcome `x` that is better
than `y` in the first respect, and an outcome `z` that is worse than `y` in the second respect only.
No small chance of `x` instead of `z` is worse than `y`. -/
theorem not_archimedean_lexicographic {u v : X → ℝ} {x y z : X} (hxy : u y < u x)
    (hyz : u z = u y) (hv : v z < v y) : ¬ Archimedean (Lexicographic u v) := by
  intro h
  have hR := isWeakOrder_lexicographic u v
  have h₁ : Strict (Lexicographic u v) (single x) (single y) := by
    rw [hR.strict_iff]
    simp [Lexicographic, hxy.not_gt, hxy.ne']
  have h₂ : Strict (Lexicographic u v) (single y) (single z) := by
    rw [hR.strict_iff]
    simp [Lexicographic, hyz, hv]
  obtain ⟨-, t, h₀, -, -, ht⟩ := h _ _ _ h₁ h₂
  refine ht (.inl ?_)
  rw [expect_mix, expect_single, expect_single, expect_single, hyz]
  nlinarith

/-- **The Archimedean axiom does not follow from the other axioms.** -/
theorem exists_not_archimedean : ∃ R : Lottery (Fin 3) → Lottery (Fin 3) → Prop,
    IsWeakOrder R ∧ Independence R ∧ ¬ Archimedean R :=
  ⟨Lexicographic ![1, 0, 0] ![0, 1, 0], isWeakOrder_lexicographic _ _,
    independence_lexicographic _ _,
    not_archimedean_lexicographic (x := 0) (y := 1) (z := 2) (by simp) (by simp) (by simp)⟩

/-! ### Without transitivity or completeness -/

/-- A mixture of `a` and `c` with enough weight on `a` is larger than `b`, if `a` is. -/
private theorem eventually_lt {a b : ℝ} (h : b < a) (c : ℝ) :
    ∀ᶠ s in nhdsWithin (1 : ℝ) (Set.Iio 1), b < s * a + (1 - s) * c := by
  have hcont : ContinuousAt (fun s : ℝ => s * a + (1 - s) * c) 1 := by fun_prop
  exact (hcont.eventually (lt_mem_nhds (by simpa using h))).filter_mono nhdsWithin_le_nhds

/-- A preference is Archimedean if the strict preference says that two expected values are both
larger. -/
private theorem archimedean_of_strict_iff {R : Lottery X → Lottery X → Prop} {u v : X → ℝ}
    (hR : ∀ p q, Strict R p q ↔ expect u q < expect u p ∧ expect v q < expect v p) :
    Archimedean R := by
  have hIoo : ∀ᶠ s in nhdsWithin (1 : ℝ) (Set.Iio 1), s ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsLT one_pos
  intro p q r hpq hqr
  rw [hR] at hpq hqr
  constructor
  · obtain ⟨s, ⟨h₁, h₂⟩, hs⟩ := (((eventually_lt hpq.1 (expect u r)).and
      (eventually_lt hpq.2 (expect v r))).and hIoo).exists
    refine ⟨⟨s, hs.1.le, hs.2.le⟩, hs.1, hs.2, ?_⟩
    rw [hR, expect_mix, expect_mix]
    exact ⟨h₁, h₂⟩
  · obtain ⟨s, ⟨h₁, h₂⟩, hs⟩ := (((eventually_lt (neg_lt_neg hqr.1) (-expect u p)).and
      (eventually_lt (neg_lt_neg hqr.2) (-expect v p))).and hIoo).exists
    refine ⟨⟨1 - s, by linarith [hs.2], by linarith [hs.1]⟩, sub_pos.mpr hs.2,
      sub_lt_self 1 hs.1, ?_⟩
    rw [hR, expect_mix, expect_mix]
    constructor <;> dsimp only <;> linarith

/-- **Transitivity does not follow from the other axioms.** Here `p` counts as at least as good as
`q` if it gives at least the same chance to the first outcome or to the second. -/
theorem exists_not_transitive : ∃ R : Lottery (Fin 3) → Lottery (Fin 3) → Prop,
    (∀ p q, R p q ∨ R q p) ∧ Independence R ∧ Archimedean R ∧
      ¬ ∀ p q r, R p q → R q r → R p r := by
  let u : Fin 3 → ℝ := ![1, 0, 0]
  let v : Fin 3 → ℝ := ![0, 1, 0]
  let R (p q : Lottery (Fin 3)) : Prop := expect u q ≤ expect u p ∨ expect v q ≤ expect v p
  refine ⟨R, fun p q => (le_total (expect u q) (expect u p)).imp .inl .inl, ?_, ?_, fun h => ?_⟩
  · intro p q r t h₀ _
    simp only [R, expect_mix, add_le_add_iff_right, mul_le_mul_iff_right₀ h₀]
  · refine archimedean_of_strict_iff (u := u) (v := v) fun p q => ?_
    simp only [Strict, R, not_or, not_le]
    exact ⟨And.right, fun h => ⟨.inl h.1.le, h⟩⟩
  · -- The first lottery is worse in both respects than the third, but not than the second.
    let a : Lottery (Fin 3) := single 2
    let b : Lottery (Fin 3) := single 1
    let c : Lottery (Fin 3) := mix half (single 0) (single 1)
    have h₁ : R a b := .inl (by simp [a, b, u])
    have h₂ : R b c := .inr (by simp [b, c, v, coe_half])
    have h₃ := h a b c h₁ h₂
    simp only [R, a, c, u, v, expect_mix, expect_single, coe_half] at h₃
    norm_num at h₃

/-- **Completeness does not follow from the other axioms.** Here `p` counts as at least as good as
`q` if it is the same lottery, or if it gives a larger chance both to the first outcome and to the
second. -/
theorem exists_not_total : ∃ R : Lottery (Fin 3) → Lottery (Fin 3) → Prop,
    (∀ p, R p p) ∧ (∀ p q r, R p q → R q r → R p r) ∧ Independence R ∧ Archimedean R ∧
      ¬ ∀ p q, R p q ∨ R q p := by
  let u : Fin 3 → ℝ := ![1, 0, 0]
  let v : Fin 3 → ℝ := ![0, 1, 0]
  let R (p q : Lottery (Fin 3)) : Prop :=
    p = q ∨ expect u q < expect u p ∧ expect v q < expect v p
  refine ⟨R, fun _ => .inl rfl, ?_, ?_, ?_, fun h => ?_⟩
  · rintro p q r (rfl | h₁) (rfl | h₂)
    · exact .inl rfl
    · exact .inr h₂
    · exact .inr h₁
    · exact .inr ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩
  · intro p q r t h₀ _
    simp only [R, expect_mix, add_lt_add_iff_right, mul_lt_mul_iff_right₀ h₀]
    refine or_congr_left ⟨fun h => ?_, fun h => h ▸ rfl⟩
    ext x
    have := DFunLike.congr_fun (congrArg (·.weights) h) x
    simpa [h₀.ne'] using this
  · refine archimedean_of_strict_iff (u := u) (v := v) fun p q => ?_
    constructor
    · rintro ⟨rfl | h, hn⟩
      exacts [absurd (.inl rfl) hn, h]
    · refine fun h => ⟨.inr h, ?_⟩
      rintro (rfl | h')
      exacts [h.1.false, h.1.not_gt h'.1]
  · have := h (single 0) (single 1)
    simp [R, u, v, Convexity.StdSimplex.single_injective.eq_iff] at this
    exact this.not_gt one_pos

/-! ### Infinite utilities -/

/-- The expected value of a function with values in `[0, ∞]`. -/
noncomputable def expectInf (u : X → ENNReal) (p : Lottery X) : ENNReal :=
  p.weights.sum fun x a => ENNReal.ofReal a * u x

/-- The expected value for a certain outcome is the value of the outcome, finite or not. -/
theorem expectInf_single (u : X → ENNReal) (x : X) : expectInf u (single x) = u x := by
  simp [expectInf]

/-- An outcome of infinite value gives infinite value to every lottery in which it can occur. -/
theorem expectInf_eq_top {u : X → ENNReal} {p : Lottery X} {x : X} (hx : u x = ⊤)
    (hp : p.weights x ≠ 0) : expectInf u p = ⊤ := by
  refine ENNReal.sum_eq_top.mpr ⟨x, Finsupp.mem_support_iff.mpr hp, ?_⟩
  change ENNReal.ofReal _ * u x = ⊤
  rw [hx]
  exact ENNReal.mul_top (ENNReal.ofReal_pos.mpr
    ((p.weights_nonneg x).lt_of_ne' hp)).ne'

/-- **Pascal's wager against Independence.** With an outcome of infinite value and two outcomes of
different finite values the preference by expected value violates Independence: every chance of
the infinite value makes the other outcomes irrelevant. -/
theorem not_independence_expectInf {u : X → ENNReal} {x y z : X} (hx : u x = ⊤) (hyz : u z < u y) :
    ¬ Independence fun p q => expectInf u q ≤ expectInf u p := by
  intro h
  have htop (w : X) : expectInf u (mix half (single w) (single x)) = ⊤ := by
    refine expectInf_eq_top hx ?_
    have h₁ : 0 ≤ (Finsupp.single w (1 : ℝ)) x := Finsupp.single_nonneg.mpr zero_le_one x
    simp only [weights_mix, Convexity.StdSimplex.weights_single, add_apply, smul_apply,
      smul_eq_mul, coe_half, Finsupp.single_eq_same]
    linarith
  have := (h (single z) (single y) (single x) half (by norm_num [coe_half])
    (by norm_num [coe_half])).mp ((htop z).trans (htop y).symm).ge
  simp only [expectInf_single, expectInf_single] at this
  exact this.not_gt hyz

/-- **Pascal's wager against the Archimedean axiom.** With an outcome of infinite value and two
outcomes of different finite values, no small chance of the infinite value is worse than a finite
value. -/
theorem not_archimedean_expectInf {u : X → ENNReal} {x y z : X} (hx : u x = ⊤) (hyz : u z < u y)
    (hy : u y ≠ ⊤) : ¬ Archimedean fun p q => expectInf u q ≤ expectInf u p := by
  intro h
  obtain ⟨-, t, h₀, h₁, -, ht⟩ := h (single x) (single y) (single z)
    ⟨by simp [expectInf_single, hx], by simpa [expectInf_single, hx] using hy⟩
    ⟨by simpa [expectInf_single] using hyz.le, by simpa [expectInf_single] using hyz⟩
  refine ht (le_top.trans_eq (expectInf_eq_top hx ?_).symm)
  have h₂ : 0 ≤ (Finsupp.single z (1 : ℝ)) x := Finsupp.single_nonneg.mpr zero_le_one x
  simp only [weights_mix, Convexity.StdSimplex.weights_single, add_apply, smul_apply, smul_eq_mul,
    Finsupp.single_eq_same]
  nlinarith

end DecisionTheory
