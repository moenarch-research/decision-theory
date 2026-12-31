/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import DecisionTheory.Hull
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Dutch books

An agent has a price for each of some gambles and is ready to buy or sell any amount at this price.
A Dutch book is a combination of finitely many such bets that loses in every state. De Finetti's
theorem says that no Dutch book exists if and only if the prices are the expected values for some
probability.

The theorem has two forms here. In the first there are finitely many gambles, each with real payoffs
of which only finitely many combinations occur. In the second the gambles are the events of a
Boolean algebra of sets, possibly infinite, and the prices avoid Dutch books exactly if they are a
finitely additive probability on the algebra.

The word *loses* means a loss in every state, a sure loss. Coherent prices may still allow a bet
that loses in some states and wins in none. Prices that exclude this too are called strictly
coherent. That stronger condition is not treated here.

A bet on `A` that is called off unless `B` occurs is also a gamble. For such conditional bets the
theorem shows that the fair price `r` satisfies `P (A ∩ B) = r * P B`.

## Main definitions

* `DecisionTheory.IsDutchBook`: a combination of bets that loses in every state.
* `DecisionTheory.Coherent`: prices for the events in an algebra that admit no Dutch book.
* `DecisionTheory.IsProbabilityOn`: finitely additive probabilities on an algebra of events.

## Main statements

* `DecisionTheory.not_exists_isDutchBook_iff`: the theorem for finitely many gambles.
* `DecisionTheory.coherent_iff_isProbabilityOn`: the theorem for events.
* `DecisionTheory.not_exists_isDutchBook_conditional_iff`: conditional bets.

## References

* B. de Finetti, *La prévision: ses lois logiques, ses sources subjectives*, Annales de l'Institut
  Henri Poincaré 7 (1937)
* S. Vineberg, *Dutch Book Arguments*, The Stanford Encyclopedia of Philosophy
-/

@[expose] public section

namespace DecisionTheory

universe u v

variable {Ω : Type u} {ι : Type v}

/-! ### Finitely many gambles -/

/-- **A Dutch book** against the prices `π` for the gambles `X`: a bet with the stake `s i` on each
gamble whose total payoff is negative in every state. The stake may be negative. -/
def IsDutchBook [Fintype ι] (X : ι → Ω → ℝ) (π s : ι → ℝ) : Prop :=
  ∀ ω, ∑ i, s i * (X i ω - π i) < 0

/-- If the prices are expected values, then the expected payoff of all bets is zero. -/
theorem expect_bet [Fintype ι] {X : ι → Ω → ℝ} {π : ι → ℝ} {P : Lottery Ω}
    (h : ∀ i, expect (X i) P = π i) (s : ι → ℝ) :
    expect (fun ω => ∑ i, s i * (X i ω - π i)) P = 0 := by
  have : expect (fun ω => ∑ i, s i * (X i ω - π i)) P =
      ∑ i, expect (fun ω => s i * (X i ω + -π i)) P := by
    simp only [expect, Finsupp.sum, Finset.mul_sum, sub_eq_add_neg]
    exact Finset.sum_comm
  rw [this]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [expect_const_mul, expect_add, expect_const, h, add_neg_cancel, mul_zero]

/-- A function that is negative everywhere has a negative expected value. -/
theorem expect_neg_of_forall_neg {f : Ω → ℝ} (h : ∀ ω, f ω < 0) (P : Lottery Ω) :
    expect f P < 0 :=
  Finset.sum_neg (fun ω hω => mul_neg_of_pos_of_neg
    ((P.weights_nonneg ω).lt_of_ne' (Finsupp.mem_support_iff.mp hω)) (h ω))
    P.support_weights_nonempty

/-- **De Finetti's theorem for finitely many gambles.** Suppose that the gambles have together only
finitely many combinations of payoffs, for example because there are finitely many states. Then
there is no Dutch book against the prices if and only if the prices are the expected values of the
gambles for some probability distribution on the states. -/
theorem not_exists_isDutchBook_iff [Fintype ι] {X : ι → Ω → ℝ}
    (hX : (Set.range fun ω i => X i ω).Finite) {π : ι → ℝ} :
    (¬ ∃ s, IsDutchBook X π s) ↔ ∃ P : Lottery Ω, ∀ i, expect (X i) P = π i := by
  constructor
  · intro h
    by_contra hP
    -- The prices are not in the convex hull of the payoff vectors, and are separated from it.
    let C : Set (ι → ℝ) := convexHull ℝ (Set.range fun ω i => X i ω)
    have hπ : π ∉ C := by
      intro hmem
      exact hP (mem_convexHull_range_iff.mp hmem)
    obtain ⟨f, c, hf, hc⟩ :=
      geometric_hahn_banach_closed_point (convex_convexHull ℝ _) (hX.isClosed_convexHull ℝ) hπ
    classical
    refine h ⟨fun i => f (Pi.single i 1), fun ω => ?_⟩
    have hlin (x : ι → ℝ) : f x = ∑ i, f (Pi.single i 1) * x i := by
      conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← hlin π, ← hlin fun i => X i ω, sub_neg]
    exact (hf _ (subset_convexHull ℝ _ ⟨ω, rfl⟩)).trans hc
  · rintro ⟨P, hP⟩ ⟨s, hs⟩
    exact (expect_neg_of_forall_neg hs P).ne (expect_bet hP s)

/-! ### Conditional bets -/

open Classical in
/-- The payoff of the event `A`: one if it occurs, and zero otherwise. -/
noncomputable def indicator (A : Set Ω) (ω : Ω) : ℝ := if ω ∈ A then 1 else 0

/-- The probability of an event under a distribution with finite support. -/
noncomputable def prob (P : Lottery Ω) (A : Set Ω) : ℝ := expect (indicator A) P

/-- The payoff of a **conditional bet** on `A` given `B` at the price `r`. If `B` occurs, one pays
`r` and gets one if `A` occurs. If `B` does not occur, the bet is called off. -/
noncomputable def conditionalBet (A B : Set Ω) (r : ℝ) (ω : Ω) : ℝ :=
  indicator B ω * (indicator A ω - r)

/-- A bet on `A` given `B` at the price `r` pays as much as a bet on `A ∩ B` together with the sale
of `r` bets on `B`. -/
theorem conditionalBet_eq (A B : Set Ω) (r : ℝ) (ω : Ω) :
    conditionalBet A B r ω = indicator (A ∩ B) ω + -r * indicator B ω := by
  by_cases hA : ω ∈ A <;> by_cases hB : ω ∈ B <;>
    simp [conditionalBet, indicator, hA, hB, sub_eq_add_neg]

/-- **Conditional bets.** Consider bets on `A ∩ B` at the price `a`, on `B` at the price `b`, and
bets on `A` that are called off unless `B` occurs, at the price `r`. There is no Dutch book if and
only if some probability distribution has `P (A ∩ B) = a` and `P B = b`, and `a = r * b`. So `r` is
the conditional probability if `b` is not zero. -/
theorem not_exists_isDutchBook_conditional_iff {A B : Set Ω} {a b r : ℝ} :
    (¬ ∃ s, IsDutchBook ![indicator (A ∩ B), indicator B, conditionalBet A B r] ![a, b, 0] s) ↔
      (∃ P : Lottery Ω, prob P (A ∩ B) = a ∧ prob P B = b) ∧ a = r * b := by
  have hfin : (Set.range fun ω i => ![indicator (A ∩ B), indicator B, conditionalBet A B r] i ω
      ).Finite := by
    -- The payoffs depend only on the two indicators.
    refine (((Set.finite_range fun x : Bool × Bool => fun i : Fin 3 =>
      ![if x.1 ∧ x.2 then (1 : ℝ) else 0, if x.2 then 1 else 0,
        (if x.2 then 1 else 0) * ((if x.1 then 1 else 0) - r)] i))).subset ?_
    classical
    rintro _ ⟨ω, rfl⟩
    refine ⟨(decide (ω ∈ A), decide (ω ∈ B)), funext fun i => ?_⟩
    fin_cases i <;> simp [indicator, conditionalBet]
  rw [not_exists_isDutchBook_iff hfin]
  have hcond (P : Lottery Ω) :
      expect (conditionalBet A B r) P = prob P (A ∩ B) + -r * prob P B := by
    rw [funext (conditionalBet_eq A B r), expect_add, expect_const_mul]
    rfl
  constructor
  · rintro ⟨P, hP⟩
    have h₀ : prob P (A ∩ B) = a := hP 0
    have h₁ : prob P B = b := hP 1
    have h₂ : expect (conditionalBet A B r) P = 0 := hP 2
    rw [hcond, h₀, h₁] at h₂
    exact ⟨⟨P, h₀, h₁⟩, by linarith⟩
  · rintro ⟨⟨P, h₀, h₁⟩, h⟩
    refine ⟨P, fun i => ?_⟩
    fin_cases i
    · exact h₀
    · exact h₁
    · refine (hcond P).trans ?_
      rw [h₀, h₁, h]
      change r * b + -r * b = 0
      ring

/-! ### Events of an algebra -/

/-- Prices `q` for the events of a collection `𝓐` are **coherent** if no finite combination of bets
on events in `𝓐` loses in every state. The stakes are any real numbers, and a negative stake means
that the agent sells the bet. A combination that loses in some states and never wins is allowed. -/
def Coherent (𝓐 : Set (Set Ω)) (q : Set Ω → ℝ) : Prop :=
  ∀ I : Finset (Set Ω), ↑I ⊆ 𝓐 → ∀ s : Set Ω → ℝ,
    ¬ ∀ ω, ∑ A ∈ I, s A * (indicator A ω - q A) < 0

/-- A finitely additive probability on the events in `𝓐`. -/
structure IsProbabilityOn (𝓐 : Set (Set Ω)) (q : Set Ω → ℝ) : Prop where
  /-- Probabilities are not negative. -/
  nonneg {A : Set Ω} : A ∈ 𝓐 → 0 ≤ q A
  /-- The certain event has probability one. -/
  univ : q Set.univ = 1
  /-- The probability of a disjoint union is the sum. -/
  union {A B : Set Ω} : A ∈ 𝓐 → B ∈ 𝓐 → Disjoint A B → q (A ∪ B) = q A + q B

/-- A collection of events that contains the certain event and is closed under complements and
unions. -/
structure IsAlgebra (𝓐 : Set (Set Ω)) : Prop where
  /-- The certain event belongs to the algebra. -/
  univ_mem : Set.univ ∈ 𝓐
  /-- Closure under complements. -/
  compl_mem {A : Set Ω} : A ∈ 𝓐 → Aᶜ ∈ 𝓐
  /-- Closure under unions. -/
  union_mem {A B : Set Ω} : A ∈ 𝓐 → B ∈ 𝓐 → A ∪ B ∈ 𝓐

/-- An algebra of events contains the impossible event. -/
theorem IsAlgebra.empty_mem {𝓐 : Set (Set Ω)} (h : IsAlgebra 𝓐) : ∅ ∈ 𝓐 :=
  Set.compl_univ (α := Ω) ▸ h.compl_mem h.univ_mem

/-- An algebra of events is closed under intersections. -/
theorem IsAlgebra.inter_mem {𝓐 : Set (Set Ω)} (h : IsAlgebra 𝓐) {A B : Set Ω} (hA : A ∈ 𝓐)
    (hB : B ∈ 𝓐) : A ∩ B ∈ 𝓐 := by
  have := h.compl_mem (h.union_mem (h.compl_mem hA) (h.compl_mem hB))
  rwa [Set.compl_union, compl_compl, compl_compl] at this

/-- Coherence for finitely many events in terms of a probability distribution. -/
theorem Coherent.exists_lottery {𝓐 : Set (Set Ω)} {q : Set Ω → ℝ} (h : Coherent 𝓐 q)
    (I : Finset (Set Ω)) (hI : ↑I ⊆ 𝓐) : ∃ P : Lottery Ω, ∀ A ∈ I, prob P A = q A := by
  have hfin : (Set.range fun ω (A : I) => indicator A.1 ω).Finite := by
    classical
    refine (Set.finite_range fun (J : Finset I) (A : I) =>
      if A ∈ J then (1 : ℝ) else 0).subset ?_
    rintro _ ⟨ω, rfl⟩
    exact ⟨Finset.univ.filter fun A => ω ∈ A.1, by simp [indicator]⟩
  obtain ⟨P, hP⟩ := (not_exists_isDutchBook_iff (X := fun (A : I) ω => indicator A.1 ω)
    (π := fun A => q A.1) hfin).mp fun ⟨s, hs⟩ => by
      classical
      refine h I hI (fun A => if hA : A ∈ I then s ⟨A, hA⟩ else 0) fun ω => ?_
      rw [← Finset.sum_coe_sort I]
      simpa using hs ω
  exact ⟨P, fun A hA => hP ⟨A, hA⟩⟩

/-- A finitely additive probability on an algebra agrees on finitely many events with the
probabilities of a distribution with finite support. The proof goes by induction on the events, and
splits the certain event into smaller and smaller cells. -/
theorem IsProbabilityOn.exists_lottery {𝓐 : Set (Set Ω)} (h𝓐 : IsAlgebra 𝓐) {q : Set Ω → ℝ}
    (hq : IsProbabilityOn 𝓐 q) (I : Finset (Set Ω)) (hI : ↑I ⊆ 𝓐) :
    ∃ P : Lottery Ω, ∀ A ∈ I, prob P A = q A := by
  classical
  have hempty : q ∅ = 0 := by
    have := hq.union h𝓐.empty_mem h𝓐.empty_mem (Set.disjoint_empty _)
    rw [Set.union_empty] at this
    linarith
  -- For every event `C` there are weights on `C` with the right sum on all `A ∩ C`.
  have key : ∀ C ∈ 𝓐, ∃ w : Ω →₀ ℝ, 0 ≤ w ∧ (∀ ω ∉ C, w ω = 0) ∧
      w.sum (fun _ a => a) = q C ∧ ∀ A ∈ I, (w.sum fun ω a => a * indicator A ω) = q (A ∩ C) := by
    induction I using Finset.induction_on with
    | empty =>
      intro C hC
      by_cases hne : C.Nonempty
      · obtain ⟨ω, hω⟩ := hne
        refine ⟨Finsupp.single ω (q C), Finsupp.single_nonneg.mpr (hq.nonneg hC), fun ω' h' => ?_,
          by simp, by simp⟩
        exact Finsupp.single_eq_of_ne fun h => h' (h ▸ hω)
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨0, le_rfl, by simp, by simp [hne, hempty], by simp⟩
    | insert B I _ ih =>
      intro C hC
      have hB : B ∈ 𝓐 := hI (Finset.mem_insert_self B I)
      have ih := ih fun A hA => hI (Finset.mem_insert_of_mem hA)
      have h₁ : B ∩ C ∈ 𝓐 := h𝓐.inter_mem hB hC
      have h₂ : Bᶜ ∩ C ∈ 𝓐 := h𝓐.inter_mem (h𝓐.compl_mem hB) hC
      obtain ⟨w₁, hw₁, hs₁, ht₁, hA₁⟩ := ih _ h₁
      obtain ⟨w₂, hw₂, hs₂, ht₂, hA₂⟩ := ih _ h₂
      have hsplit {D : Set Ω} (hD : D ∈ 𝓐) : q (D ∩ C) = q (D ∩ (B ∩ C)) + q (D ∩ (Bᶜ ∩ C)) := by
        rw [← hq.union (h𝓐.inter_mem hD h₁) (h𝓐.inter_mem hD h₂)]
        · congr 1
          ext ω
          by_cases ω ∈ B <;> simp_all
        · exact Set.disjoint_left.mpr fun ω hω hω' => hω'.2.1 hω.2.1
      have hsum (f : Ω → ℝ) : ((w₁ + w₂).sum fun ω a => a * f ω) =
          (w₁.sum fun ω a => a * f ω) + w₂.sum fun ω a => a * f ω :=
        Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _
      refine ⟨w₁ + w₂, add_nonneg hw₁ hw₂, fun ω hω => ?_, ?_, fun A hA => ?_⟩
      · rw [add_apply, hs₁ ω fun h => hω h.2, hs₂ ω fun h => hω h.2, add_zero]
      · have := hsum fun _ => 1
        simp only [mul_one] at this
        rw [this, ht₁, ht₂]
        have := hsplit h𝓐.univ_mem
        rwa [Set.univ_inter, Set.univ_inter, Set.univ_inter, eq_comm] at this
      · rw [hsum]
        rcases Finset.mem_insert.mp hA with rfl | hA
        · -- All the weight of `w₁` is on `A`, and none of the weight of `w₂`.
          have h₃ : (w₁.sum fun ω a => a * indicator A ω) = w₁.sum fun _ a => a := by
            refine Finset.sum_congr rfl fun ω hω => ?_
            have : ω ∈ A := by
              by_contra hn
              exact Finsupp.mem_support_iff.mp hω (hs₁ ω fun h => hn h.1)
            simp [indicator, this]
          have h₄ : (w₂.sum fun ω a => a * indicator A ω) = 0 := by
            refine Finset.sum_eq_zero fun ω hω => ?_
            have : ω ∉ A := by
              intro hn
              exact Finsupp.mem_support_iff.mp hω (hs₂ ω fun h => h.1 hn)
            simp [indicator, this]
          rw [h₃, h₄, ht₁, add_zero]
        · rw [hA₁ A hA, hA₂ A hA, ← hsplit (hI (Finset.mem_insert_of_mem hA))]
  obtain ⟨w, hw, -, ht, hA⟩ := key Set.univ h𝓐.univ_mem
  refine ⟨⟨w, hw, ht.trans hq.univ⟩, fun A hA' => ?_⟩
  have := hA A hA'
  rwa [Set.inter_univ] at this

/-- **De Finetti's theorem for the events of an algebra.** Prices for the events are coherent if and
only if they are a finitely additive probability. -/
theorem coherent_iff_isProbabilityOn {𝓐 : Set (Set Ω)} (h𝓐 : IsAlgebra 𝓐) {q : Set Ω → ℝ} :
    Coherent 𝓐 q ↔ IsProbabilityOn 𝓐 q := by
  classical
  constructor
  · intro h
    have hsub {A B C : Set Ω} (hA : A ∈ 𝓐) (hB : B ∈ 𝓐) (hC : C ∈ 𝓐) :
        ∃ P : Lottery Ω, prob P A = q A ∧ prob P B = q B ∧ prob P C = q C := by
      obtain ⟨P, hP⟩ := h.exists_lottery {A, B, C} (by
        intro D hD
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hD
        rcases hD with rfl | rfl | rfl
        exacts [hA, hB, hC])
      exact ⟨P, hP A (by simp), hP B (by simp), hP C (by simp)⟩
    refine ⟨fun {A} hA => ?_, ?_, fun {A B} hA hB hAB => ?_⟩
    · obtain ⟨P, hP, -⟩ := hsub hA hA hA
      rw [← hP]
      refine Finset.sum_nonneg fun ω _ => mul_nonneg (P.weights_nonneg ω) ?_
      unfold indicator
      split_ifs <;> norm_num
    · obtain ⟨P, hP, -⟩ := hsub h𝓐.univ_mem h𝓐.univ_mem h𝓐.univ_mem
      have h₁ : indicator (Set.univ : Set Ω) = fun _ => 1 := by
        ext ω
        simp [indicator]
      rw [← hP, prob, h₁, expect_const]
    · obtain ⟨P, h₁, h₂, h₃⟩ := hsub hA hB (h𝓐.union_mem hA hB)
      rw [← h₁, ← h₂, ← h₃, prob, prob, prob, ← expect_add]
      congr 1
      ext ω
      by_cases hωA : ω ∈ A
      · simp [indicator, hωA, Set.disjoint_left.mp hAB hωA]
      · simp [indicator, hωA]
  · intro h I hI s hs
    obtain ⟨P, hP⟩ := h.exists_lottery h𝓐 I hI
    have h₁ := expect_neg_of_forall_neg hs P
    have h₂ := expect_bet (X := fun (A : I) ω => indicator A.1 ω) (π := fun A => q A.1) (P := P)
      (fun A => hP A.1 A.2) fun A => s A.1
    refine h₁.ne (Eq.trans ?_ h₂)
    congr 1
    ext ω
    exact (Finset.sum_coe_sort I fun A => s A * (indicator A ω - q A)).symm

end DecisionTheory
