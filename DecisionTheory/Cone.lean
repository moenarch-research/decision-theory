/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Module

/-!
# Total cones

A convex cone in a real vector space that contains `v` or `-v` for every `v`, and that is closed
along lines, is a half space. More precisely, it is the set of all `v` with `0 ≤ L v` for a linear
functional `L`. The space may have infinite dimension, and no topology is used.

This is the linear algebra in the theorem of von Neumann and Morgenstern.

## Main statements

* `DecisionTheory.exists_linearMap_of_total_cone`
-/

@[expose] public section

namespace DecisionTheory

universe u

/-- **A total cone that is closed along lines is a half space.** -/
theorem exists_linearMap_of_total_cone {V : Type u} [AddCommGroup V] [Module ℝ V] {K : Set V}
    (add : ∀ {v w}, v ∈ K → w ∈ K → v + w ∈ K) (smul : ∀ {t : ℝ} {v}, 0 < t → v ∈ K → t • v ∈ K)
    (total : ∀ v, v ∈ K ∨ -v ∈ K)
    (closed : ∀ v ∉ K, ∀ w, ∃ ε : ℝ, 0 < ε ∧ v + ε • w ∉ K) :
    ∃ L : V →ₗ[ℝ] ℝ, ∀ v, v ∈ K ↔ 0 ≤ L v := by
  by_cases hall : ∀ v, v ∈ K
  · exact ⟨0, fun v => iff_of_true (hall v) le_rfl⟩
  obtain ⟨e', he'⟩ := not_forall.mp hall
  obtain ⟨e, rfl⟩ : ∃ e, -e = e' := ⟨-e', neg_neg e'⟩
  have hzero : (0 : V) ∈ K := (total 0).elim id fun h => neg_zero (G := V) ▸ h
  have he : e ∈ K := (total e).resolve_right he'
  have hsmul {c : ℝ} : c • e ∈ K ↔ 0 ≤ c := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra! hc
      refine he' ?_
      have := smul (inv_pos.mpr (neg_pos.mpr hc)) h
      rwa [smul_smul, inv_neg, neg_mul, inv_mul_cancel₀ hc.ne, neg_one_smul] at this
    · rcases h.eq_or_lt with rfl | h
      · rwa [zero_smul]
      · exact smul h he
  -- For every `v` there is exactly one multiple of `e` that differs from `v` by an element of
  -- `K ∩ -K`.
  have exist (v : V) : ∃ c : ℝ, v - c • e ∈ K ∧ -(v - c • e) ∈ K := by
    let S : Set ℝ := {c | v - c • e ∈ K}
    have hne : S.Nonempty := by
      obtain ⟨ε, hε, h⟩ := closed (-e) he' (-v)
      have h' := smul (inv_pos.mpr hε) ((total _).resolve_left h)
      refine ⟨-ε⁻¹, ?_⟩
      have heq : ε⁻¹ • -(-e + ε • -v) = v - (-ε⁻¹) • e := by
        match_scalars <;> field_simp
      exact (heq ▸ h' : v - (-ε⁻¹) • e ∈ K)
    have hbdd : BddAbove S := by
      obtain ⟨ε, hε, h⟩ := closed (-e) he' v
      have h' := smul (inv_pos.mpr hε) ((total _).resolve_left h)
      refine ⟨ε⁻¹, fun c hc => sub_nonneg.mp (hsmul.mp ?_)⟩
      have heq : ε⁻¹ • -(-e + ε • v) + (v - c • e) = (ε⁻¹ - c) • e := by
        match_scalars
        · ring
        · field_simp
          ring
      exact heq ▸ add h' hc
    refine ⟨sSup S, ?_, ?_⟩
    · by_contra hn
      obtain ⟨ε, hε, h⟩ := closed _ hn e
      obtain ⟨c, hc, hlt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup S) hε)
      refine h ?_
      have heq : v - sSup S • e + ε • e = (v - c • e) + (c - (sSup S - ε)) • e := by module
      exact heq ▸ add hc (hsmul.mpr (sub_nonneg.mpr hlt.le))
    · by_contra hn
      obtain ⟨ε, hε, h⟩ := closed _ hn e
      have h' := (total _).resolve_left h
      have heq : -(-(v - sSup S • e) + ε • e) = v - (sSup S + ε) • e := by module
      exact (lt_add_of_pos_right (sSup S) hε).not_ge
        (le_csSup hbdd (heq ▸ h' : v - (sSup S + ε) • e ∈ K))
  have unique {v : V} {c d : ℝ} (hc : v - c • e ∈ K ∧ -(v - c • e) ∈ K)
      (hd : v - d • e ∈ K ∧ -(v - d • e) ∈ K) : c = d := by
    have h₁ : -(v - c • e) + (v - d • e) = (c - d) • e := by module
    have h₂ : -(v - d • e) + (v - c • e) = (d - c) • e := by module
    exact le_antisymm (sub_nonneg.mp (hsmul.mp (h₂ ▸ add hd.2 hc.1)))
      (sub_nonneg.mp (hsmul.mp (h₁ ▸ add hc.2 hd.1)))
  choose L hL using exist
  refine ⟨{ toFun := L, map_add' := fun v w => ?_, map_smul' := fun t v => ?_ }, fun v => ?_⟩
  · refine unique (hL (v + w)) ⟨?_, ?_⟩
    · have heq : v + w - (L v + L w) • e = (v - L v • e) + (w - L w • e) := by module
      exact heq ▸ add (hL v).1 (hL w).1
    · have heq : -(v + w - (L v + L w) • e) = -(v - L v • e) + -(w - L w • e) := by module
      exact heq ▸ add (hL v).2 (hL w).2
  · have key {t : ℝ} (ht : 0 < t) {w : V} (hw : w ∈ K) : t • w ∈ K := smul ht hw
    refine unique (hL (t • v)) ?_
    simp only [RingHom.id_apply, smul_eq_mul]
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have h₁ : t • v - (t * L v) • e = (-t) • -(v - L v • e) := by module
      have h₂ : -(t • v - (t * L v) • e) = (-t) • (v - L v • e) := by module
      exact ⟨h₁ ▸ key (neg_pos.mpr ht) (hL v).2, h₂ ▸ key (neg_pos.mpr ht) (hL v).1⟩
    · simpa using hzero
    · have h₁ : t • v - (t * L v) • e = t • (v - L v • e) := by module
      have h₂ : -(t • v - (t * L v) • e) = t • -(v - L v • e) := by module
      exact ⟨h₁ ▸ key ht (hL v).1, h₂ ▸ key ht (hL v).2⟩
  · change v ∈ K ↔ 0 ≤ L v
    rw [← hsmul]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have heq : L v • e = v + -(v - L v • e) := by module
      exact heq ▸ add h (hL v).2
    · have heq : v = L v • e + (v - L v • e) := by module
      exact heq ▸ add h (hL v).1

end DecisionTheory
