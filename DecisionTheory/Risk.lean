/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import DecisionTheory.Lottery
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Risk aversion

The outcomes are real numbers, for example amounts of money, in a convex set `s`. An agent with the
utility function `u` is averse to risk if the expected utility of a lottery is never larger than the
utility of its mean. This is the case exactly if `u` is concave.

For a continuous and strictly increasing utility function every lottery has a unique certainty
equivalent, the sure amount that is as good as the lottery. Risk aversion says that it is at most
the mean. An agent whose certainty equivalents are always at most those of another agent has a
utility function that is a concave transformation of the other one. This is a theorem of Pratt.

## Main definitions

* `DecisionTheory.LotteryOn`: the outcomes that can occur are in a given set.
* `DecisionTheory.mean`: the expected amount.
* `DecisionTheory.RiskAverse`, `DecisionTheory.StrictlyRiskAverse`.
* `DecisionTheory.IsCertaintyEquivalent`.
* `DecisionTheory.MoreRiskAverse`: comparison of two utility functions.

## Main statements

* `DecisionTheory.riskAverse_iff_concaveOn`,
  `DecisionTheory.strictlyRiskAverse_iff_strictConcaveOn`.
* `DecisionTheory.existsUnique_certaintyEquivalent`.
* `DecisionTheory.riskAverse_iff_certaintyEquivalent_le_mean`.
* `DecisionTheory.moreRiskAverse_iff_exists_concaveOn`.

## References

* J. W. Pratt, *Risk aversion in the small and in the large*, Econometrica 32 (1964)
* A. Mas-Colell, M. D. Whinston and J. R. Green, *Microeconomic Theory*, 1995, ch. 6
-/

@[expose] public section

namespace DecisionTheory

open Convexity.StdSimplex (single)

variable {s : Set ℝ} {u v : ℝ → ℝ}

/-- All outcomes of the lottery that can occur are in `s`. -/
def LotteryOn (s : Set ℝ) (p : Lottery ℝ) : Prop := ∀ x ∈ p.weights.support, x ∈ s

/-- The mean of a lottery. -/
noncomputable def mean (p : Lottery ℝ) : ℝ := expect id p

/-- A certain outcome in `s` is a lottery on `s`. -/
theorem lotteryOn_single {x : ℝ} (hx : x ∈ s) : LotteryOn s (single x) := by
  intro y hy
  have : y ∈ ({x} : Finset ℝ) := Finsupp.support_single_subset hy
  exact Finset.mem_singleton.mp this ▸ hx

/-- A mixture of two lotteries on `s` is a lottery on `s`. -/
theorem LotteryOn.mix {p q : Lottery ℝ} (hp : LotteryOn s p) (hq : LotteryOn s q)
    (t : unitInterval) : LotteryOn s (mix t p q) := by
  intro x hx
  by_contra hn
  have h₁ := Finsupp.notMem_support_iff.mp fun h => hn (hp x h)
  have h₂ := Finsupp.notMem_support_iff.mp fun h => hn (hq x h)
  exact Finsupp.mem_support_iff.mp hx (by simp [h₁, h₂])

/-- The mean of a mixture is the mixture of the means. -/
theorem mean_mix (t : unitInterval) (p q : Lottery ℝ) :
    mean (mix t p q) = t * mean p + (1 - t) * mean q := expect_mix _ _ _ _

/-- The mean of a certain amount is the amount. -/
@[simp] theorem mean_single (x : ℝ) : mean (single x) = x := expect_single _ _

/-- The mean of a lottery on a convex set is in the set. -/
theorem LotteryOn.mean_mem (hs : Convex ℝ s) {p : Lottery ℝ} (hp : LotteryOn s p) :
    mean p ∈ s :=
  hs.sum_mem (fun x _ => p.weights_nonneg x) p.total hp

/-! ### Risk aversion and concavity -/

/-- **Risk aversion**: the mean for certain is at least as good as the lottery. -/
def RiskAverse (s : Set ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ p, LotteryOn s p → expect u p ≤ u (mean p)

/-- **Strict risk aversion**: the mean for certain is better than every lottery that is not
degenerate. -/
def StrictlyRiskAverse (s : Set ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ p, LotteryOn s p → (∀ x, p ≠ single x) → expect u p < u (mean p)

/-- **Risk aversion is concavity of the utility function.** One direction is Jensen's inequality,
the other uses lotteries with two outcomes. -/
theorem riskAverse_iff_concaveOn (hs : Convex ℝ s) : RiskAverse s u ↔ ConcaveOn ℝ s u := by
  constructor
  · refine fun h => ⟨hs, fun x hx y hy a b ha hb hab => ?_⟩
    have hb' : 1 - a = b := by linarith
    have := h (mix ⟨a, ha, by linarith⟩ (single x) (single y))
      ((lotteryOn_single hx).mix (lotteryOn_single hy) _)
    rw [expect_mix, mean_mix, expect_single, expect_single, mean_single, mean_single] at this
    simpa only [hb', smul_eq_mul] using this
  · intro h p hp
    exact h.le_map_sum (fun x _ => p.weights_nonneg x) p.total hp

/-- **Strict risk aversion is strict concavity of the utility function.** -/
theorem strictlyRiskAverse_iff_strictConcaveOn (hs : Convex ℝ s) :
    StrictlyRiskAverse s u ↔ StrictConcaveOn ℝ s u := by
  constructor
  · refine fun h => ⟨hs, fun x hx y hy hxy a b ha hb hab => ?_⟩
    have hb' : 1 - a = b := by linarith
    have := h (mix ⟨a, ha.le, by linarith⟩ (single x) (single y))
      ((lotteryOn_single hx).mix (lotteryOn_single hy) _) fun z hz => ?_
    · rw [expect_mix, mean_mix, expect_single, expect_single, mean_single, mean_single] at this
      simpa only [hb', smul_eq_mul] using this
    · -- Both outcomes have positive probability, so the lottery is not degenerate.
      have hw (c : ℝ) := DFunLike.congr_fun (congrArg (·.weights) hz) c
      have h₁ := hw x
      have h₂ := hw y
      simp only [weights_mix, Convexity.StdSimplex.weights_single, add_apply, smul_apply,
        smul_eq_mul, Finsupp.single_apply, hxy, hxy.symm, hb', ite_true, ite_false, mul_one,
        mul_zero, add_zero, zero_add] at h₁ h₂
      split_ifs at h₁ h₂ with h₃ h₄
      · exact hxy (h₃.trans h₄.symm)
      · exact hb.ne' h₂
      · exact ha.ne' h₁
      · exact ha.ne' h₁
  · intro h p hp hdeg
    refine h.lt_map_sum (fun x hx => (p.weights_nonneg x).lt_of_ne'
      (Finsupp.mem_support_iff.mp hx)) p.total hp ?_
    by_contra! hall
    obtain ⟨x, hx⟩ := p.support_weights_nonempty
    refine hdeg x (Convexity.StdSimplex.support_weights_eq_singleton.mp ?_)
    exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy => hall y hy x hx⟩

/-! ### Certainty equivalents -/

/-- The amount `c` is a certainty equivalent of the lottery `p`: having `c` for certain is as good
as the lottery. -/
def IsCertaintyEquivalent (u : ℝ → ℝ) (p : Lottery ℝ) (c : ℝ) : Prop := u c = expect u p

/-- A continuous utility function takes the expected utility of a lottery as a value. -/
theorem exists_certaintyEquivalent (hs : Convex ℝ s) (hu : ContinuousOn u s) {p : Lottery ℝ}
    (hp : LotteryOn s p) : ∃ c ∈ s, IsCertaintyEquivalent u p c := by
  have himage : Convex ℝ (u '' s) :=
    (hs.ordConnected.isPreconnected.image u hu).ordConnected.convex
  exact himage.sum_mem (fun x _ => p.weights_nonneg x) p.total fun x hx => ⟨x, hp x hx, rfl⟩

/-- **The certainty equivalent exists and is unique** for continuous and strictly increasing utility
functions. -/
theorem existsUnique_certaintyEquivalent (hs : Convex ℝ s) (hu : ContinuousOn u s)
    (hmono : StrictMonoOn u s) {p : Lottery ℝ} (hp : LotteryOn s p) :
    ∃! c, c ∈ s ∧ IsCertaintyEquivalent u p c := by
  obtain ⟨c, hc, h⟩ := exists_certaintyEquivalent hs hu hp
  exact ⟨c, ⟨hc, h⟩, fun d hd => hmono.injOn hd.1 hc (hd.2.trans h.symm)⟩

/-- **Risk aversion in terms of certainty equivalents**: an agent is averse to risk if and only if
the certainty equivalent of a lottery is never larger than the mean. The difference of the two is
known as the risk premium. -/
theorem riskAverse_iff_certaintyEquivalent_le_mean (hs : Convex ℝ s) (hu : ContinuousOn u s)
    (hmono : StrictMonoOn u s) :
    RiskAverse s u ↔
      ∀ p, LotteryOn s p → ∀ c ∈ s, IsCertaintyEquivalent u p c → c ≤ mean p := by
  constructor
  · intro h p hp c hc hcp
    exact (hmono.le_iff_le hc (hp.mean_mem hs)).mp (hcp.trans_le (h p hp))
  · intro h p hp
    obtain ⟨c, hc, hcp⟩ := exists_certaintyEquivalent hs hu hp
    exact hcp.symm.trans_le ((hmono.le_iff_le hc (hp.mean_mem hs)).mpr (h p hp c hc hcp))

/-! ### Comparison of two agents -/

/-- The agent `v` is **more averse to risk** than `u`: whenever a sure amount is as good as a
lottery for `u`, it is at least as good for `v`. -/
def MoreRiskAverse (s : Set ℝ) (v u : ℝ → ℝ) : Prop :=
  ∀ p, LotteryOn s p → ∀ c ∈ s, IsCertaintyEquivalent u p c → expect v p ≤ v c

/-- In terms of certainty equivalents: those of the more risk averse agent are smaller. -/
theorem moreRiskAverse_iff_le (hs : Convex ℝ s) (hv : ContinuousOn v s)
    (hmono : StrictMonoOn v s) :
    MoreRiskAverse s v u ↔ ∀ p, LotteryOn s p → ∀ c ∈ s, ∀ d ∈ s,
      IsCertaintyEquivalent u p c → IsCertaintyEquivalent v p d → d ≤ c := by
  constructor
  · intro h p hp c hc d hd hcp hdp
    exact (hmono.le_iff_le hd hc).mp (hdp.trans_le (h p hp c hc hcp))
  · intro h p hp c hc hcp
    obtain ⟨d, hd, hdp⟩ := exists_certaintyEquivalent hs hv hp
    exact hdp.symm.trans_le ((hmono.le_iff_le hd hc).mpr (h p hp c hc d hd hcp hdp))

/-- **Pratt's theorem.** For a continuous and strictly increasing `u` the agent `v` is more averse
to risk than `u` if and only if `v` is a concave function of `u`. -/
theorem moreRiskAverse_iff_exists_concaveOn (hs : Convex ℝ s) (hu : ContinuousOn u s)
    (hmono : StrictMonoOn u s) :
    MoreRiskAverse s v u ↔ ∃ g : ℝ → ℝ, ConcaveOn ℝ (u '' s) g ∧ ∀ x ∈ s, v x = g (u x) := by
  have himage : Convex ℝ (u '' s) :=
    (hs.ordConnected.isPreconnected.image u hu).ordConnected.convex
  constructor
  · intro h
    have hinv {x : ℝ} (hx : x ∈ s) : Function.invFunOn u s (u x) = x :=
      hmono.injOn.leftInvOn_invFunOn hx
    refine ⟨v ∘ Function.invFunOn u s, ⟨himage, ?_⟩, fun x hx => by
      rw [Function.comp, hinv hx]⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    have hb' : 1 - a = b := by linarith
    let p : Lottery ℝ := mix ⟨a, ha, by linarith⟩ (single x) (single y)
    have hp : LotteryOn s p := (lotteryOn_single hx).mix (lotteryOn_single hy) _
    obtain ⟨c, hc, hcp⟩ := exists_certaintyEquivalent hs hu hp
    have := h p hp c hc hcp
    have hc' : u c = a * u x + b * u y := by
      refine (show u c = expect u p from hcp).trans ?_
      rw [expect_mix, expect_single, expect_single]
      change a * u x + (1 - a) * u y = _
      rw [hb']
    simp only [p, expect_mix, expect_single, hb'] at this
    simp only [Function.comp, hinv hx, hinv hy, smul_eq_mul]
    rwa [← hc', hinv hc]
  · rintro ⟨g, hg, hgv⟩ p hp c hc hcp
    have h₁ : expect v p = ∑ x ∈ p.weights.support, p.weights x • g (u x) :=
      Finset.sum_congr rfl fun x hx => congrArg (p.weights x * ·) (hgv x (hp x hx))
    rw [h₁, hgv c hc, show u c = _ from hcp]
    exact hg.le_map_sum (fun x _ => p.weights_nonneg x) p.total fun x hx => ⟨x, hp x hx, rfl⟩

end DecisionTheory
