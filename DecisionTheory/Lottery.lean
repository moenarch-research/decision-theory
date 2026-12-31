/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Topology.UnitInterval
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

/-!
# Lotteries and expected utility

A lottery on a type of outcomes is a probability distribution with finite support. Mathlib has these
as `Convexity.StdSimplex`. The type of outcomes may be infinite. This file adds the notation of
decision theory: the mixture of two lotteries and the expected value of a function.

## Main definitions

* `DecisionTheory.Lottery`: lotteries with finite support.
* `DecisionTheory.mix`: `mix t p q` is the lottery that gives `p` with probability `t` and `q`
  otherwise.
* `DecisionTheory.expect`: the expected value of a function.

## Main statements

* `DecisionTheory.expect_mix`: the expected value is linear in the lottery.
* `DecisionTheory.exists_eq_smul_sub`: every vector with sum `0` is a multiple of a difference of
  two lotteries.
-/

@[expose] public section

namespace DecisionTheory

universe u v

variable {X : Type u} {Y : Type v}

/-- A lottery: a probability distribution on the outcomes `X` with finite support. -/
abbrev Lottery (X : Type u) := Convexity.StdSimplex ℝ X

/-- The lottery `t p + (1 - t) q`. -/
noncomputable def mix (t : unitInterval) (p q : Lottery X) : Lottery X where
  weights := (t : ℝ) • p.weights + (1 - (t : ℝ)) • q.weights
  nonneg := add_nonneg (smul_nonneg t.2.1 p.nonneg)
    (smul_nonneg (sub_nonneg.mpr t.2.2) q.nonneg)
  total := by
    classical
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_smul_index (fun _ => rfl), Finsupp.sum_smul_index (fun _ => rfl),
      ← Finsupp.mul_sum, ← Finsupp.mul_sum, p.total, q.total]
    ring

@[simp] theorem weights_mix (t : unitInterval) (p q : Lottery X) :
    (mix t p q).weights = (t : ℝ) • p.weights + (1 - (t : ℝ)) • q.weights := rfl

/-- A mixture can be written with the two lotteries exchanged. -/
theorem mix_symm (t : unitInterval) (p q : Lottery X) :
    mix t p q = mix (unitInterval.symm t) q p := by
  ext x
  simp [add_comm]

/-- A mixture of a lottery with itself is the lottery. -/
@[simp] theorem mix_self (t : unitInterval) (p : Lottery X) : mix t p p = p := by
  ext x
  simp only [weights_mix, add_apply, smul_apply, smul_eq_mul]
  ring

/-- The mixture that gives the first lottery with probability one is the first lottery. -/
@[simp] theorem mix_one (p q : Lottery X) : mix 1 p q = p := by
  ext x
  simp

/-- The mixture that gives the first lottery with probability zero is the second lottery. -/
@[simp] theorem mix_zero (p q : Lottery X) : mix 0 p q = q := by
  ext x
  simp

/-- The expected value of `u` under the lottery `p`. -/
noncomputable def expect (u : X → ℝ) (p : Lottery X) : ℝ := p.weights.sum fun x a => a * u x

/-- The expected value as a linear function of the weights. -/
theorem expect_eq_linearCombination (u : X → ℝ) (p : Lottery X) :
    expect u p = Finsupp.linearCombination ℝ u p.weights := rfl

/-- **The expected value is linear in the lottery.** -/
@[simp] theorem expect_mix (u : X → ℝ) (t : unitInterval) (p q : Lottery X) :
    expect u (mix t p q) = t * expect u p + (1 - t) * expect u q := by
  simp [expect_eq_linearCombination]

/-- The expected value for a certain outcome is the value of the outcome. -/
@[simp] theorem expect_single (u : X → ℝ) (x : X) :
    expect u (Convexity.StdSimplex.single x) = u x := by
  simp [expect]

/-- The expected value of a constant is the constant. -/
@[simp] theorem expect_const (c : ℝ) (p : Lottery X) : expect (fun _ => c) p = c := by
  rw [expect, ← Finsupp.sum_mul, p.total, one_mul]

/-- The expected value of a sum is the sum of the expected values. -/
theorem expect_add (u v : X → ℝ) (p : Lottery X) :
    expect (fun x => u x + v x) p = expect u p + expect v p := by
  simp only [expect, mul_add, Finsupp.sum_add]

/-- A constant factor can be taken out of an expected value. -/
theorem expect_const_mul (c : ℝ) (u : X → ℝ) (p : Lottery X) :
    expect (fun x => c * u x) p = c * expect u p := by
  simp only [expect, Finsupp.mul_sum, mul_left_comm]

/-- The expected value of `u` under the image of a lottery is that of `u ∘ f` under the lottery. -/
theorem expect_map (f : X → Y) (u : Y → ℝ) (p : Lottery X) :
    expect u (p.map f) = expect (u ∘ f) p := by
  rw [expect, Convexity.StdSimplex.weights_map,
    Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  rfl

/-- The expected value as a sum over all outcomes, if there are finitely many. -/
theorem expect_eq_sum [Fintype X] (u : X → ℝ) (p : Lottery X) :
    expect u p = ∑ x, p.weights x * u x :=
  Finsupp.sum_fintype _ _ fun _ => zero_mul _

/-- The expected value is monotone. The inequality is needed only for outcomes that can occur. -/
theorem expect_mono {u v : X → ℝ} {p : Lottery X} (h : ∀ x ∈ p.weights.support, u x ≤ v x) :
    expect u p ≤ expect v p :=
  Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x hx) (p.weights_nonneg x)

/-- Every vector with sum `0` is a positive multiple of a difference of two lotteries. -/
theorem exists_eq_smul_sub [Nonempty X] {v : X →₀ ℝ} (hv : v.sum (fun _ a => a) = 0) :
    ∃ (p q : Lottery X) (t : ℝ), 0 < t ∧ v = t • (p.weights - q.weights) := by
  classical
  -- The positive and the negative part of `v` have the same sum `m`.
  have hsum (a b : X →₀ ℝ) : (a + b).sum (fun _ a => a) =
      a.sum (fun _ a => a) + b.sum (fun _ a => a) :=
    Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
  have hv' : v⁺ = v + v⁻ := by rw [← sub_eq_iff_eq_add, posPart_sub_negPart]
  have hm : v⁺.sum (fun _ a => a) = v⁻.sum (fun _ a => a) := by rw [hv', hsum, hv, zero_add]
  have hnonneg : 0 ≤ v⁻.sum (fun _ a => a) := Finsupp.sum_nonneg fun x _ => negPart_nonneg v x
  rcases hnonneg.eq_or_lt with h0 | hpos
  · have hzero {w : X →₀ ℝ} (hw : 0 ≤ w) (h : w.sum (fun _ a => a) = 0) : w = 0 := by
      ext x
      by_contra hx
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hw i).mp h x
        (Finsupp.mem_support_iff.mpr hx)
      exact hx this
    have h₁ := hzero (negPart_nonneg v) h0.symm
    have h₂ := hzero (posPart_nonneg v) (hm.trans h0.symm)
    obtain ⟨p⟩ := (inferInstance : Nonempty (Lottery X))
    refine ⟨p, p, 1, one_pos, ?_⟩
    rw [← posPart_sub_negPart v, h₁, h₂]
    simp
  · set m := v⁻.sum fun _ a => a with hm_def
    have hinv : 0 ≤ m⁻¹ := inv_nonneg.mpr hpos.le
    have htotal {w : X →₀ ℝ} (hw : w.sum (fun _ a => a) = m) :
        (m⁻¹ • w).sum (fun _ a => a) = 1 := by
      rw [Finsupp.sum_smul_index (fun _ => rfl), ← Finsupp.mul_sum, hw, inv_mul_cancel₀ hpos.ne']
    refine ⟨⟨m⁻¹ • v⁺, smul_nonneg hinv (posPart_nonneg v), htotal hm⟩,
      ⟨m⁻¹ • v⁻, smul_nonneg hinv (negPart_nonneg v), htotal rfl⟩, m, hpos, ?_⟩
    rw [← smul_sub, posPart_sub_negPart, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

end DecisionTheory
