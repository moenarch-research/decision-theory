/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import DecisionTheory.Cone
public import DecisionTheory.Preference
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The theorem of von Neumann and Morgenstern

A preference on lotteries satisfies the axioms if and only if it has a representation by expected
utility, and the utility function is unique up to a positive affine transformation. The outcomes may
form an infinite set, and no best or worst outcome is assumed.

The proof looks at the multiples of the differences `p - q` for `R p q`. By Independence these form
a cone, and by the Archimedean axiom the cone is closed along lines. So it is a half space, and the
functional that defines it gives the utility.

## Main statements

* `DecisionTheory.exists_represents_iff`: existence, in both directions.
* `DecisionTheory.exists_represents_iff_isContinuous`: the same with continuity in place of the
  Archimedean axiom.
* `DecisionTheory.Represents.unique`, `DecisionTheory.represents_affine`: uniqueness up to a
  positive affine transformation.

## References

* J. von Neumann and O. Morgenstern, *Theory of Games and Economic Behavior*, second edition, 1947
* P. C. Fishburn, *Utility Theory for Decision Making*, 1970
-/

@[expose] public section

namespace DecisionTheory

universe u

variable {X : Type u} {R : Lottery X → Lottery X → Prop}

/-- A point of the unit interval from a quotient. -/
private theorem div_mem {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : a / (a + b) ∈ unitInterval :=
  ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

private theorem one_sub_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 - a / (a + b) = b / (a + b) := by
  field_simp
  ring

/-- Under Independence the preference between `p` and `q` depends only on the direction of
`p - q`. -/
theorem Independence.of_smul_eq (hI : Independence R) {p q p' q' : Lottery X} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (h : a • (p.weights - q.weights) = b • (p'.weights - q'.weights)) (hpq : R p q) :
    R p' q' := by
  let t : unitInterval := ⟨a / (a + b), div_mem ha hb⟩
  have h₀ : 0 < (t : ℝ) := div_pos ha (by positivity)
  have h₁ : (t : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have heq : mix t p q' = mix t q p' := by
    ext x
    have hx := DFunLike.congr_fun h x
    simp only [smul_apply, sub_apply, smul_eq_mul] at hx
    simp only [weights_mix, add_apply, smul_apply, smul_eq_mul, t,
      one_sub_div ha hb]
    field_simp
    linarith
  have := (hI p q q' t h₀ h₁).mpr hpq
  rw [heq] at this
  exact (hI.right h₀ h₁).mp this

/-- If `a` and `b` are both better than `m`, then so are their mixtures. -/
private theorem strict_mix (hR : IsWeakOrder R) (hI : Independence R) {a b m : Lottery X}
    (ha : Strict R a m) (hb : Strict R b m) {t : unitInterval} (h₀ : 0 < (t : ℝ))
    (h₁ : (t : ℝ) < 1) : Strict R (mix t a b) m := by
  have h := (hR.strict_mix_iff hI (r := b) h₀ h₁).mpr ha
  refine hR.strict_of_strict_of_le h ?_
  have := (hI.right (r := m) h₀ h₁).mpr hb.1
  rwa [mix_self] at this

/-- If `q` is better than `m`, then so are all mixtures of `q` with a small amount of `y`. -/
private theorem exists_strict_near (hR : IsWeakOrder R) (hI : Independence R)
    (hA : Archimedean R) {q m : Lottery X} (h : Strict R q m) (y : Lottery X) :
    ∃ s : ℝ, s < 1 ∧ ∀ t : unitInterval, s ≤ t → 0 < (t : ℝ) → (t : ℝ) < 1 →
      Strict R (mix t q y) m := by
  by_cases hy : R y m
  · refine ⟨0, one_pos, fun t _ h₀ h₁ => ?_⟩
    have h' := (hR.strict_mix_iff hI (r := y) h₀ h₁).mpr h
    refine hR.strict_of_strict_of_le h' ?_
    have := (hI.right (r := m) h₀ h₁).mpr hy
    rwa [mix_self] at this
  · obtain ⟨⟨s, hs₀, hs₁, hs⟩, -⟩ := hA q m y h (hR.strict_iff.mpr hy)
    refine ⟨s, hs₁, fun t hst _ ht₁ => ?_⟩
    rcases hst.eq_or_lt with heq | hlt
    · rwa [← Subtype.ext heq]
    · have hs' : 0 < 1 - (s : ℝ) := by linarith
      have hpos : 0 < ((t : ℝ) - s) / (1 - s) := div_pos (by linarith) hs'
      have hlt1 : ((t : ℝ) - s) / (1 - s) < 1 := (div_lt_one hs').mpr (by linarith)
      have hmix : mix t q y = mix ⟨((t : ℝ) - s) / (1 - s), hpos.le, hlt1.le⟩ q (mix s q y) := by
        ext x
        simp only [weights_mix, add_apply, smul_apply, smul_eq_mul]
        field_simp
        ring
      rw [hmix]
      exact strict_mix hR hI h hs hpos hlt1

/-- The strict preference is not changed by small mixtures on both sides. -/
private theorem exists_strict_mix_mix (hR : IsWeakOrder R) (hI : Independence R)
    (hA : Archimedean R) {p q : Lottery X} (h : Strict R q p) (x y : Lottery X) :
    ∃ t : unitInterval, 0 < (t : ℝ) ∧ (t : ℝ) < 1 ∧ Strict R (mix t q y) (mix t p x) := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have h₀ : 0 < (half : ℝ) := by norm_num [half]
  have h₁ : (half : ℝ) < 1 := by norm_num [half]
  let m := mix half q p
  have hqm : Strict R q m := by
    have : Strict R (mix half q q) (mix half q p) := by
      rw [hR.strict_iff, hI.right h₀ h₁]
      exact h.2
    rwa [mix_self] at this
  have hmp : Strict R m p := by
    have := (hR.strict_mix_iff hI (r := p) h₀ h₁).mpr h
    rwa [mix_self] at this
  obtain ⟨s₁, hs₁, h₁'⟩ := exists_strict_near hR hI hA hqm y
  obtain ⟨s₂, hs₂, h₂'⟩ := exists_strict_near hR.flip hI.flip hA.flip (q := p) (m := m) hmp x
  have hmax : max (max s₁ s₂) 0 < 1 := max_lt (max_lt hs₁ hs₂) one_pos
  obtain ⟨t, ht, ht1⟩ := exists_between hmax
  have ht0 : 0 < t := (le_max_right _ _).trans_lt ht
  have ht₁ : s₁ ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans ht.le
  have ht₂ : s₂ ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans ht.le
  refine ⟨⟨t, ht0.le, ht1.le⟩, ht0, ht1, ?_⟩
  have h₃ := h₁' ⟨t, ht0.le, ht1.le⟩ ht₁ ht0 ht1
  have h₄ : Strict R m (mix ⟨t, ht0.le, ht1.le⟩ p x) := h₂' ⟨t, ht0.le, ht1.le⟩ ht₂ ht0 ht1
  exact hR.strict_of_strict_of_le h₃ h₄.1

/-- **Existence of a utility function** (von Neumann and Morgenstern). -/
theorem exists_represents (hR : IsWeakOrder R) (hI : Independence R) (hA : Archimedean R) :
    ∃ u, Represents u R := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨fun _ => 0, fun p => (hX.false p.nonempty.some).elim⟩
  let T : (X →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ fun _ => 1
  have hT (v : X →₀ ℝ) : T v = v.sum fun _ a => a := by
    simp [T, Finsupp.linearCombination_apply]
  have hdiff (p q : Lottery X) : p.weights - q.weights ∈ LinearMap.ker T := by
    rw [LinearMap.mem_ker, map_sub, hT, hT, p.total, q.total, sub_self]
  -- The cone of directions of weak preference, in the space of vectors with sum zero.
  let K : Set (LinearMap.ker T) :=
    {v | ∃ (p q : Lottery X) (t : ℝ), 0 < t ∧ R p q ∧ (v : X →₀ ℝ) = t • (p.weights - q.weights)}
  have decomp (v : LinearMap.ker T) : ∃ (p q : Lottery X) (t : ℝ), 0 < t ∧
      (v : X →₀ ℝ) = t • (p.weights - q.weights) :=
    exists_eq_smul_sub ((hT _).symm.trans v.2)
  have mem {v : LinearMap.ker T} {p q : Lottery X} {t : ℝ} (ht : 0 < t)
      (hv : (v : X →₀ ℝ) = t • (p.weights - q.weights)) : v ∈ K ↔ R p q := by
    refine ⟨?_, fun h => ⟨p, q, t, ht, h, hv⟩⟩
    rintro ⟨p', q', t', ht', h, hv'⟩
    exact hI.of_smul_eq ht' ht (hv'.symm.trans hv) h
  obtain ⟨L, hL⟩ : ∃ L : LinearMap.ker T →ₗ[ℝ] ℝ, ∀ v, v ∈ K ↔ 0 ≤ L v := by
    refine exists_linearMap_of_total_cone (K := K) ?_ ?_ ?_ ?_
    · rintro v w ⟨p, q, a, ha, hpq, hv⟩ ⟨p', q', b, hb, hpq', hw⟩
      let t : unitInterval := ⟨a / (a + b), div_mem ha hb⟩
      have h₀ : 0 < (t : ℝ) := div_pos ha (by positivity)
      have h₁ : (t : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      refine ⟨mix t p p', mix t q q', a + b, by positivity,
        hR.trans ((hI p q p' t h₀ h₁).mpr hpq) ((hI.right h₀ h₁).mpr hpq'), ?_⟩
      rw [Submodule.coe_add, hv, hw]
      ext x
      simp only [weights_mix, add_apply, smul_apply, sub_apply,
        smul_eq_mul, t, one_sub_div ha hb]
      field_simp
      ring
    · rintro t v ht ⟨p, q, a, ha, hpq, hv⟩
      exact ⟨p, q, t * a, mul_pos ht ha, hpq, by rw [Submodule.coe_smul, hv, smul_smul]⟩
    · intro v
      obtain ⟨p, q, t, ht, hv⟩ := decomp v
      refine (hR.total p q).imp (mem ht hv).mpr (mem ht (p := q) (q := p) ?_).mpr
      rw [Submodule.coe_neg, hv, ← smul_neg, neg_sub]
    · intro v hv w
      obtain ⟨p, q, a, ha, hv'⟩ := decomp v
      obtain ⟨x, y, b, hb, hw'⟩ := decomp w
      have hstrict : Strict R q p := hR.strict_iff.mpr fun h => hv ((mem ha hv').mpr h)
      obtain ⟨t, ht₀, ht₁, ht⟩ := exists_strict_mix_mix hR hI hA hstrict x y
      have ht₁' : 0 < 1 - (t : ℝ) := by linarith
      refine ⟨a / t * (1 - t) / b, by positivity, fun hn => ht.2 ((mem (t := a / t)
        (by positivity) ?_).mp hn)⟩
      rw [Submodule.coe_add, Submodule.coe_smul, hv', hw']
      ext z
      simp only [weights_mix, add_apply, smul_apply, sub_apply,
        smul_eq_mul]
      field_simp
      ring
  -- Extend the functional to all vectors. Its values at the outcomes are the utilities.
  obtain ⟨M, hM⟩ : ∃ M : (X →₀ ℝ) →ₗ[ℝ] ℝ, M ∘ₗ (LinearMap.ker T).subtype = L := L.exists_extend
  refine ⟨fun x => M (Finsupp.single x 1), fun p q => ?_⟩
  have hlin : Finsupp.linearCombination ℝ (fun x => M (Finsupp.single x 1)) = M := by
    refine Finsupp.lhom_ext fun x a => ?_
    rw [Finsupp.linearCombination_single, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hexp (p : Lottery X) : expect (fun x => M (Finsupp.single x 1)) p = M p.weights := by
    rw [expect_eq_linearCombination, hlin]
  have hval : M (p.weights - q.weights) = L ⟨_, hdiff p q⟩ :=
    DFunLike.congr_fun hM ⟨_, hdiff p q⟩
  rw [hexp, hexp, ← sub_nonneg, ← map_sub, hval, ← hL]
  exact (mem one_pos (one_smul ℝ _).symm).symm

/-- **The theorem of von Neumann and Morgenstern.** A preference on lotteries is a weak order that
satisfies Independence and the Archimedean axiom if and only if it is represented by the expected
value of some utility function. -/
theorem exists_represents_iff :
    (IsWeakOrder R ∧ Independence R ∧ Archimedean R) ↔ ∃ u, Represents u R :=
  ⟨fun ⟨hR, hI, hA⟩ => exists_represents hR hI hA,
    fun ⟨_, hu⟩ => ⟨hu.isWeakOrder, hu.independence, hu.archimedean⟩⟩

/-- The theorem of von Neumann and Morgenstern with the continuity axiom of Herstein and Milnor. -/
theorem exists_represents_iff_isContinuous :
    (IsWeakOrder R ∧ Independence R ∧ IsContinuous R) ↔ ∃ u, Represents u R :=
  ⟨fun ⟨hR, hI, hC⟩ => exists_represents hR hI (archimedean_of_isContinuous hR hC),
    fun ⟨_, hu⟩ => ⟨hu.isWeakOrder, hu.independence, hu.isContinuous⟩⟩

/-! ### Uniqueness -/

/-- A positive affine transformation of a utility function represents the same preference. -/
theorem represents_affine {u : X → ℝ} (hu : Represents u R) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Represents (fun x => a * u x + b) R := by
  intro p q
  rw [hu, expect_add, expect_add, expect_const, expect_const, expect_const_mul, expect_const_mul,
    add_le_add_iff_right, mul_le_mul_iff_right₀ ha]

/-- **Uniqueness of utility.** Two utility functions that represent the same preference differ by a
positive affine transformation. -/
theorem Represents.unique {u v : X → ℝ} (hu : Represents u R) (hv : Represents v R) :
    ∃ a b : ℝ, 0 < a ∧ ∀ x, v x = a * u x + b := by
  open Convexity.StdSimplex in
  have hR (x y : X) : u y ≤ u x ↔ v y ≤ v x := by
    simpa using (hu (single x) (single y)).symm.trans (hv (single x) (single y))
  by_cases hconst : ∀ x y, u x = u y
  · rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
    · exact ⟨1, 0, one_pos, fun x => (hX.false x).elim⟩
    · refine ⟨1, v x₀ - u x₀, one_pos, fun x => ?_⟩
      have := le_antisymm ((hR x₀ x).mp (hconst x x₀).le) ((hR x x₀).mp (hconst x₀ x).le)
      rw [this, hconst x x₀]
      ring
  obtain ⟨x₁, x₀, hlt⟩ : ∃ x₁ x₀, u x₀ < u x₁ := by
    push Not at hconst
    obtain ⟨x, y, hne⟩ := hconst
    exact hne.lt_or_gt.elim (fun h => ⟨y, x, h⟩) fun h => ⟨x, y, h⟩
  have hlt' : v x₀ < v x₁ := lt_of_not_ge fun h => hlt.not_ge ((hR x₀ x₁).mpr h)
  have hu0 : u x₁ - u x₀ ≠ 0 := (sub_pos.mpr hlt).ne'
  refine ⟨(v x₁ - v x₀) / (u x₁ - u x₀), v x₀ - (v x₁ - v x₀) / (u x₁ - u x₀) * u x₀,
    div_pos (sub_pos.mpr hlt') (sub_pos.mpr hlt), fun x => ?_⟩
  -- The vector `δ x - δ x₀ - c (δ x₁ - δ x₀)` has expected utility zero for `u`, hence for `v`.
  let c := (u x - u x₀) / (u x₁ - u x₀)
  have : Nonempty X := ⟨x₀⟩
  let w : X →₀ ℝ := Finsupp.single x 1 - Finsupp.single x₀ 1 -
    c • (Finsupp.single x₁ 1 - Finsupp.single x₀ 1)
  have hw (f : X → ℝ) : Finsupp.linearCombination ℝ f w = f x - f x₀ - c * (f x₁ - f x₀) := by
    simp [w]
  have hsum : w.sum (fun _ a => a) = 0 := by
    have := hw fun _ => 1
    simpa [Finsupp.linearCombination_apply] using this
  obtain ⟨p, q, t, ht, hpq⟩ := exists_eq_smul_sub hsum
  have hval (f : X → ℝ) : f x - f x₀ - c * (f x₁ - f x₀) = t * (expect f p - expect f q) := by
    rw [← hw, hpq, map_smul, map_sub, smul_eq_mul, expect_eq_linearCombination,
      expect_eq_linearCombination]
  have hc : c * (u x₁ - u x₀) = u x - u x₀ := div_mul_cancel₀ _ hu0
  have h0 : expect u p = expect u q := by
    have := hval u
    rw [hc, sub_self, eq_comm, mul_eq_zero] at this
    exact sub_eq_zero.mp (this.resolve_left ht.ne')
  have h0' := hv.indifferent_iff.mp (hu.indifferent_iff.mpr h0)
  have := hval v
  rw [h0', sub_self, mul_zero, sub_eq_zero] at this
  have h1 : v x = v x₀ + (u x - u x₀) / (u x₁ - u x₀) * (v x₁ - v x₀) := by linarith
  rw [h1]
  ring

/-- Two utility functions represent the same preference if and only if one is a positive affine
transformation of the other. -/
theorem represents_iff_affine {u v : X → ℝ} (hu : Represents u R) :
    Represents v R ↔ ∃ a b : ℝ, 0 < a ∧ ∀ x, v x = a * u x + b := by
  refine ⟨hu.unique, ?_⟩
  rintro ⟨a, b, ha, h⟩
  rw [funext h]
  exact represents_affine hu ha b

end DecisionTheory
