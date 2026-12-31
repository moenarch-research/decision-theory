/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import DecisionTheory.Hull
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Admissible options and Bayes options

A decision under uncertainty is given by the utility `U d θ` of the option `d` in the state `θ`.
There are finitely many states. One option dominates another if it is at least as good in every
state and better in some. An option is a Bayes option for a prior distribution on the states if it
has the largest expected utility among all options.

A Bayes option for a prior with full support is not dominated, not even by a mixture of options. If
there are finitely many options, then the converse holds: an option that is not dominated by a
mixture is a Bayes option for a prior with full support. An option that is not strictly dominated by
a mixture, that is in every state, is a Bayes option for some prior, which need not have full
support. This holds for any number of options.

## Main definitions

* `DecisionTheory.Dominates`, `DecisionTheory.StrictlyDominates`.
* `DecisionTheory.Admissible`, `DecisionTheory.MixedAdmissible`: not dominated by another option, or
  by a mixture of options.
* `DecisionTheory.IsBayes`.

## Main statements

* `DecisionTheory.IsBayes.mixedAdmissible`: Bayes options for priors with full support.
* `DecisionTheory.IsBayes.admissible_of_unique`: Bayes options that are unique.
* `DecisionTheory.not_exists_strictlyDominates_iff`: options that are not strictly dominated.
* `DecisionTheory.mixedAdmissible_iff`: the equivalence for priors with full support.

## References

* A. Wald, *Statistical Decision Functions*, 1950
* K. J. Arrow, E. W. Barankin and D. Blackwell, *Admissible points of convex sets*, in:
  Contributions to the Theory of Games II, 1953
* T. S. Ferguson, *Mathematical Statistics: A Decision Theoretic Approach*, 1967
-/

@[expose] public section

namespace DecisionTheory

universe u v

variable {Θ : Type u} {D : Type v}

/-- The payoffs `x` dominate the payoffs `y`: they are at least as good in every state, and better
in some state. -/
def Dominates (x y : Θ → ℝ) : Prop := (∀ θ, y θ ≤ x θ) ∧ ∃ θ, y θ < x θ

/-- The payoffs `x` strictly dominate the payoffs `y`: they are better in every state. -/
def StrictlyDominates (x y : Θ → ℝ) : Prop := ∀ θ, y θ < x θ

/-- The expected payoffs of a mixture of options. -/
noncomputable def mixedPayoff (U : D → Θ → ℝ) (p : Lottery D) (θ : Θ) : ℝ :=
  expect (fun d => U d θ) p

/-- **Admissible options**: no other option dominates them. -/
def Admissible (U : D → Θ → ℝ) (d : D) : Prop := ¬ ∃ d', Dominates (U d') (U d)

/-- Options that no mixture of options dominates. -/
def MixedAdmissible (U : D → Θ → ℝ) (d : D) : Prop :=
  ¬ ∃ p : Lottery D, Dominates (mixedPayoff U p) (U d)

/-- **Bayes options** for the prior `P`: no option has a larger expected utility. -/
def IsBayes (P : Lottery Θ) (U : D → Θ → ℝ) (d : D) : Prop :=
  ∀ d', expect (U d') P ≤ expect (U d) P

/-- An option that no mixture dominates is dominated by no option. -/
theorem MixedAdmissible.admissible {U : D → Θ → ℝ} {d : D} (h : MixedAdmissible U d) :
    Admissible U d := by
  rintro ⟨d', hd'⟩
  refine h ⟨Convexity.StdSimplex.single d', ?_⟩
  simpa only [mixedPayoff, Dominates, expect_single] using hd'

/-- The two expected values in the utility of a mixture can be exchanged. -/
theorem expect_mixedPayoff (U : D → Θ → ℝ) (p : Lottery D) (P : Lottery Θ) :
    expect (mixedPayoff U p) P = expect (fun d => expect (U d) P) p := by
  simp only [expect, mixedPayoff, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun θ _ => mul_left_comm _ _ _

/-- A Bayes option is at least as good as every mixture of options. -/
theorem IsBayes.mixedPayoff_le {P : Lottery Θ} {U : D → Θ → ℝ} {d : D} (h : IsBayes P U d)
    (p : Lottery D) : expect (mixedPayoff U p) P ≤ expect (U d) P := by
  rw [expect_mixedPayoff]
  exact (expect_mono fun d' _ => h d').trans_eq (expect_const _ p)

/-- **Bayes options for priors with full support are not dominated**, not even by a mixture. -/
theorem IsBayes.mixedAdmissible {P : Lottery Θ} {U : D → Θ → ℝ} {d : D} (h : IsBayes P U d)
    (hP : ∀ θ, 0 < P.weights θ) : MixedAdmissible U d := by
  rintro ⟨p, hle, θ, hlt⟩
  refine (h.mixedPayoff_le p).not_gt ?_
  exact Finset.sum_lt_sum (fun θ _ => mul_le_mul_of_nonneg_left (hle θ) (P.weights_nonneg θ))
    ⟨θ, Finsupp.mem_support_iff.mpr (hP θ).ne', mul_lt_mul_of_pos_left hlt (hP θ)⟩

/-- **A unique Bayes option is admissible**, for any prior. It is enough that all Bayes options have
the same payoffs. -/
theorem IsBayes.admissible_of_unique {P : Lottery Θ} {U : D → Θ → ℝ} {d : D} (h : IsBayes P U d)
    (huniq : ∀ d', IsBayes P U d' → U d' = U d) : Admissible U d := by
  rintro ⟨d', hle, θ, hlt⟩
  have : IsBayes P U d' := fun e => (h e).trans (expect_mono fun θ _ => hle θ)
  exact hlt.ne (congrFun (huniq d' this) θ).symm

/-! ### From domination to priors -/

variable [Fintype Θ]

/-- Weights that are not negative and not all zero give a distribution. -/
theorem exists_lottery_of_weights {w : Θ → ℝ} (hw : ∀ θ, 0 ≤ w θ) (hsum : 0 < ∑ θ, w θ) :
    ∃ P : Lottery Θ, (∀ θ, P.weights θ = w θ / ∑ θ, w θ) ∧
      ∀ x : Θ → ℝ, expect x P = (∑ θ, w θ * x θ) / ∑ θ, w θ := by
  let P : Lottery Θ := ⟨Finsupp.equivFunOnFinite.symm fun θ => w θ / ∑ θ, w θ,
    fun θ => div_nonneg (hw θ) hsum.le, by
      rw [Finsupp.sum_fintype _ _ fun _ => rfl]
      change ∑ θ, w θ / ∑ θ, w θ = 1
      rw [← Finset.sum_div, div_self hsum.ne']⟩
  refine ⟨P, fun _ => rfl, fun x => ?_⟩
  rw [expect_eq_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun θ _ => div_mul_eq_mul_div _ _ _

open Classical in
/-- The coefficients of a linear functional on vectors of payoffs. -/
private theorem exists_coefficients (f : StrongDual ℝ (Θ → ℝ)) :
    ∃ w : Θ → ℝ, (∀ x, f x = ∑ θ, w θ * x θ) ∧ ∀ θ, f (Pi.single θ 1) = w θ := by
  have h (x : Θ → ℝ) : f x = ∑ θ, f (Pi.single θ 1) * x θ := by
    conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  exact ⟨fun θ => f (Pi.single θ 1), h, fun _ => rfl⟩

/-- **Options that are not strictly dominated.** An option is a Bayes option for some prior if and
only if no mixture of options is better in every state. There may be infinitely many options. -/
theorem not_exists_strictlyDominates_iff {U : D → Θ → ℝ} {d : D} :
    (¬ ∃ p : Lottery D, StrictlyDominates (mixedPayoff U p) (U d)) ↔
      ∃ P : Lottery Θ, IsBayes P U d := by
  classical
  constructor
  · intro h
    let O : Set (Θ → ℝ) := Set.univ.pi fun θ => Set.Ioi (U d θ)
    have hO : IsOpen O := isOpen_set_pi Set.finite_univ fun θ _ => isOpen_Ioi
    have hOc : Convex ℝ O := convex_pi fun θ _ => convex_Ioi _
    have hdisj : Disjoint O (convexHull ℝ (Set.range U)) := by
      refine Set.disjoint_left.mpr fun x hx hx' => ?_
      obtain ⟨p, hp⟩ := mem_convexHull_range_iff.mp hx'
      exact h ⟨p, fun θ => (hx θ trivial).trans_eq (hp θ).symm⟩
    obtain ⟨f, c, hf, hc⟩ := geometric_hahn_banach_open hOc hO (convex_convexHull ℝ _) hdisj
    obtain ⟨w, hw, -⟩ := exists_coefficients f
    have hc' (d' : D) : c ≤ f (U d') := hc _ (subset_convexHull ℝ _ ⟨d', rfl⟩)
    -- Move from `U d` into the open set in the direction `1 + t e`.
    have key {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) (θ : Θ) :
        f (U d) + ε * ∑ θ, w θ + t * w θ < c := by
      have hmem : (fun η => U d η + ε + if η = θ then t else 0) ∈ O := by
        intro η _
        change U d η < _
        dsimp only
        split_ifs <;> linarith
      have := hf _ hmem
      rw [hw] at this ⊢
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
      linarith
    obtain ⟨θ₀⟩ : Nonempty Θ := by
      by_contra hn
      exact h ⟨Convexity.StdSimplex.single d, fun θ => (hn ⟨θ⟩).elim⟩
    have hsum : ∑ θ, w θ < 0 := by
      have := key one_pos le_rfl θ₀
      linarith [hc' d]
    have hneg (θ : Θ) : w θ ≤ 0 := by
      by_contra! hpos
      have hle : 0 ≤ (c - f (U d) - ∑ θ, w θ) / w θ :=
        div_nonneg (by linarith [hc' d, key one_pos le_rfl θ₀]) hpos.le
      have := key one_pos hle θ
      rw [div_mul_cancel₀ _ hpos.ne'] at this
      linarith
    have hUd : f (U d) ≤ c := by
      by_contra! hlt
      have hε : 0 < (f (U d) - c) / -∑ θ, w θ := div_pos (by linarith) (by linarith)
      have := key hε le_rfl θ₀
      rw [div_mul_eq_mul_div, div_neg, mul_div_assoc, div_self hsum.ne] at this
      linarith
    obtain ⟨P, -, hP⟩ := exists_lottery_of_weights (w := fun θ => -w θ)
      (fun θ => neg_nonneg.mpr (hneg θ)) (by rw [Finset.sum_neg_distrib]; linarith)
    refine ⟨P, fun d' => ?_⟩
    rw [hP, hP]
    refine div_le_div_of_nonneg_right ?_ (by rw [Finset.sum_neg_distrib]; linarith)
    simp only [neg_mul, Finset.sum_neg_distrib, ← hw]
    linarith [hc' d']
  · rintro ⟨P, hP⟩ ⟨p, hp⟩
    refine (hP.mixedPayoff_le p).not_gt ?_
    exact Finset.sum_lt_sum_of_nonempty P.support_weights_nonempty fun θ hθ =>
      mul_lt_mul_of_pos_left (hp θ)
        ((P.weights_nonneg θ).lt_of_ne' (Finsupp.mem_support_iff.mp hθ))

/-- **Admissibility and priors with full support.** If there are finitely many options and finitely
many states, then no mixture dominates an option if and only if the option is a Bayes option for
some prior that gives positive probability to every state. Arrow, Barankin and Blackwell study the
same question for the admissible points of closed convex sets, where the equivalence can fail. -/
theorem mixedAdmissible_iff [Finite D] [Nonempty Θ] {U : D → Θ → ℝ} {d : D} :
    MixedAdmissible U d ↔
      ∃ P : Lottery Θ, (∀ θ, 0 < P.weights θ) ∧ IsBayes P U d := by
  classical
  refine ⟨fun h => ?_, fun ⟨P, hP, hd⟩ => hd.mixedAdmissible hP⟩
  have := Fintype.ofFinite D
  -- The cone of directions in which mixtures differ from `d` has no point in common with the
  -- simplex, because such a point would give a mixture that dominates `d`.
  let K : Set (Θ → ℝ) := coneOf (fun d' => U d' - U d) Finset.univ
  have hKconv : Convex ℝ K := by
    rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ a b ha hb -
    refine ⟨fun i => a * c i + b * c' i, fun i hi =>
      add_nonneg (mul_nonneg ha (hc i hi)) (mul_nonneg hb (hc' i hi)), ?_⟩
    simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
  let Δ : Set (Θ → ℝ) := convexHull ℝ (Set.range fun θ => Pi.single θ 1)
  have hΔ {x : Θ → ℝ} (hx : x ∈ Δ) : (∀ θ, 0 ≤ x θ) ∧ ∑ θ, x θ = 1 := by
    obtain ⟨p, hp⟩ := mem_convexHull_range_iff.mp hx
    have hval (θ : Θ) : x θ = p.weights θ := by
      rw [← hp, expect_eq_sum]
      simp [Pi.single_apply]
    exact ⟨fun θ => hval θ ▸ p.weights_nonneg θ, by simp only [hval, p.total_of_fintype]⟩
  have hdisj : Disjoint Δ K := by
    refine Set.disjoint_left.mpr fun x hx => ?_
    rintro ⟨c, hc, rfl⟩
    obtain ⟨hx0, hx1⟩ := hΔ hx
    have hval (θ : Θ) : (∑ d', c d' • (U d' - U d)) θ =
        ∑ d', c d' * U d' θ - (∑ d', c d') * U d θ := by
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
        Finset.sum_sub_distrib, Finset.sum_mul]
    have hcpos : 0 < ∑ d', c d' := by
      refine (Finset.sum_nonneg hc).lt_of_ne' fun h0 => ?_
      have hall := (Finset.sum_eq_zero_iff_of_nonneg hc).mp h0
      have : ∑ d', c d' • (U d' - U d) = 0 :=
        Finset.sum_eq_zero fun d' hd' => by rw [hall d' hd', zero_smul]
      rw [this] at hx1
      simp at hx1
    obtain ⟨p, -, hp⟩ := exists_lottery_of_weights (fun d' => hc d' (Finset.mem_univ d')) hcpos
    have hpval (θ : Θ) : mixedPayoff U p θ - U d θ =
        (∑ d', c d' • (U d' - U d)) θ / ∑ d', c d' := by
      rw [hval, mixedPayoff, hp, sub_div, mul_div_cancel_left₀ _ hcpos.ne']
    refine h ⟨p, fun θ => ?_, ?_⟩
    · have := div_nonneg (hx0 θ) hcpos.le
      rw [← hpval] at this
      linarith
    · by_contra! hn
      have hzero (θ : Θ) : (∑ d', c d' • (U d' - U d)) θ ≤ 0 := by
        have := hpval θ
        rw [eq_div_iff hcpos.ne'] at this
        rw [← this]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hn θ]) hcpos.le
      exact absurd (hx1.symm.trans_le (Finset.sum_nonpos fun θ _ => hzero θ)) (by norm_num)
  obtain ⟨f, a, b, ha, hab, hb⟩ := geometric_hahn_banach_compact_closed (convex_convexHull ℝ _)
    ((Set.finite_range _).isCompact_convexHull ℝ) hKconv (isClosed_coneOf _ _) hdisj
  obtain ⟨w, hw, hw'⟩ := exists_coefficients f
  have hb0 : b < 0 := by
    have : (0 : Θ → ℝ) ∈ K := ⟨0, fun _ _ => le_rfl, by simp⟩
    simpa using hb 0 this
  have hneg (θ : Θ) : w θ < 0 := by
    rw [← hw']
    exact ((ha _ (subset_convexHull ℝ _ ⟨θ, rfl⟩)).trans hab).trans hb0
  -- On the cone the functional is not negative, because the cone contains all multiples.
  have hcone (d' : D) : 0 ≤ f (U d' - U d) := by
    by_contra! hlt
    have hmem : (b / f (U d' - U d)) • (U d' - U d) ∈ K := by
      refine ⟨fun e => if e = d' then b / f (U d' - U d) else 0, fun e _ => ?_, by simp⟩
      dsimp only
      split_ifs
      exacts [(div_pos_of_neg_of_neg hb0 hlt).le, le_rfl]
    have := hb _ hmem
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hlt.ne] at this
    exact this.false
  have hsum : 0 < ∑ θ, -w θ :=
    Finset.sum_pos (fun θ _ => neg_pos.mpr (hneg θ)) Finset.univ_nonempty
  obtain ⟨P, hPw, hP⟩ := exists_lottery_of_weights (fun θ => (neg_pos.mpr (hneg θ)).le) hsum
  refine ⟨P, fun θ => ?_, fun d' => ?_⟩
  · rw [hPw]
    exact div_pos (neg_pos.mpr (hneg θ)) hsum
  · rw [hP, hP]
    refine div_le_div_of_nonneg_right ?_ hsum.le
    have := hcone d'
    rw [map_sub, hw, hw] at this
    simp only [neg_mul, Finset.sum_neg_distrib]
    linarith

end DecisionTheory
