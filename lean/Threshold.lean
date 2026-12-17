import Std

/-!
# Exact loss from thresholding an ordered score

The input list contains one mass-weighted replan-minus-keep utility difference
per distinct score, sorted from low to high. Combine ties before constructing
the list. Units are integers, allowing finite rational data after rescaling.

At the level of the ordered bins, a nondecreasing deterministic binary gate
keeps a prefix and replans on its complementary suffix. Either part can be
empty. All gains below are relative to always keeping the original plan.
-/

namespace TactileLimits.Threshold

/-- Gain obtained by choosing independently in each distinct score bin. -/
def pos : List Int → Int
  | [] => 0
  | x :: xs => max 0 x + pos xs

/-- Loss from replanning in all the negative bins of this list. -/
def neg : List Int → Int
  | [] => 0
  | x :: xs => max 0 (-x) + neg xs

/-- Either replan on every bin, or keep the first and optimize over the tail. -/
def best : List Int → Int
  | [] => 0
  | x :: xs => max (x :: xs).sum (best xs)

/-- Every cut has gain at most the value computed by the recurrence. -/
theorem suffix_upper (left right : List Int) :
    right.sum ≤ best (left ++ right) := by
  induction left with
  | nil =>
    cases right with
    | nil => simp [best]
    | cons x xs => exact Int.le_max_left _ _
  | cons x xs ih =>
    simp only [List.cons_append, best]
    omega

/-- Some cut attains the recurrence, including when the list is empty. -/
theorem suffix_attains (xs : List Int) :
    ∃ left right : List Int, xs = left ++ right ∧ right.sum = best xs := by
  induction xs with
  | nil => exact ⟨[], [], rfl, rfl⟩
  | cons x xs ih =>
    by_cases h : best xs ≤ (x :: xs).sum
    · refine ⟨[], x :: xs, rfl, ?_⟩
      rw [best]
      omega
    · obtain ⟨l, r, hs, hv⟩ := ih
      refine ⟨x :: l, r, by rw [List.cons_append, ← hs], ?_⟩
      rw [best]
      omega

/-- The unrestricted score rule weakly improves on both the threshold and
the fixed rule. -/
theorem sandwich (xs : List Int) :
    max 0 xs.sum ≤ best xs ∧ best xs ≤ pos xs := by
  induction xs with
  | nil => simp [best, pos]
  | cons x xs ih =>
    rw [best, pos, List.sum_cons]
    omega

/-- The signed sum is the difference of the positive and negative masses. -/
theorem balance (xs : List Int) : pos xs - xs.sum = neg xs := by
  induction xs with
  | nil => simp [pos, neg]
  | cons x xs ih =>
    rw [pos, neg, List.sum_cons]
    omega

/-- Regret for a given cut equals the mass of all mistakes on its two sides. -/
theorem cut_regret (left right : List Int) :
    pos (left ++ right) - right.sum = pos left + neg right := by
  induction left with
  | nil => simpa [pos] using balance right
  | cons x xs ih =>
    simp only [List.cons_append, pos]
    omega

/-- Exact minimum of the cut losses, expressed by a lower bound and a witness. -/
theorem minimum_regret (xs : List Int) :
    (∀ left right : List Int, xs = left ++ right →
      pos xs - best xs ≤ pos left + neg right) ∧
    (∃ left right : List Int, xs = left ++ right ∧
      pos xs - best xs = pos left + neg right) := by
  constructor
  · intro l r h
    rw [h, ← cut_regret]
    have hu := suffix_upper l r
    omega
  · obtain ⟨l, r, hs, hv⟩ := suffix_attains xs
    exact ⟨l, r, hs, by rw [← hv, hs, cut_regret]⟩

/-- Any negative entry contributes its full magnitude to negative mass. -/
theorem neg_dominates (xs : List Int) (y : Int) (hy : y ∈ xs) :
    -y ≤ neg xs := by
  induction xs with
  | nil => simp at hy
  | cons x xs ih =>
    rw [neg]
    rcases List.mem_cons.mp hy with h | h
    · subst y
      have h₁ := balance xs
      have h₂ := sandwich xs
      omega
    · have h₁ := ih h
      omega

/-- Prepended bins cannot reduce the optimal threshold regret. -/
theorem regret_cons (x : Int) (xs : List Int) :
    pos xs - best xs ≤ pos (x :: xs) - best (x :: xs) := by
  have h := sandwich xs
  rw [pos, best, List.sum_cons]
  omega

/-- Every inverted pair certifies a quantitative loss, regardless of the
number, sizes, and signs of intervening or exterior bins. -/
theorem inversion_bound (xs : List Int) (i j : Nat) (hi : i < xs.length)
    (hj : j < xs.length) (hij : i < j) :
    min xs[i] (-xs[j]) ≤ pos xs - best xs := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    cases j with
    | zero => omega
    | succ j =>
      have hj' : j < xs.length := by simpa using hj
      rw [List.getElem_cons_succ]
      cases i with
      | zero =>
        have h₁ := balance xs
        have h₂ := neg_dominates xs xs[j] (List.getElem_mem hj')
        have h₃ := sandwich xs
        rw [List.getElem_cons_zero, pos, best, List.sum_cons]
        omega
      | succ i =>
        have hi' : i < xs.length := by simpa using hi
        rw [List.getElem_cons_succ]
        exact Int.le_trans (ih i j hi' hj' (by omega)) (regret_cons x xs)

/-- No strictly positive bin occurs before a strictly negative bin. -/
def NoInversion (xs : List Int) : Prop :=
  xs.Pairwise (fun a b => 0 < a → 0 ≤ b)

/-- With no inversion, every positive bin can be included in a suffix
containing no negative bins. -/
theorem perfect_if_ordered (xs : List Int) (h : NoInversion xs) :
    pos xs = best xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hall, htail⟩ := List.pairwise_cons.mp h
    have hold := ih htail
    have bounds := sandwich (x :: xs)
    rw [best, pos, List.sum_cons] at bounds ⊢
    by_cases hx : 0 < x
    · have hz : neg xs = 0 := by
        have hs : ∀ y ∈ xs, 0 ≤ y := fun y hy => hall y hy hx
        clear h hall htail ih hold bounds
        induction xs with
        | nil => rfl
        | cons y ys ihy =>
          have hy := hs y (by simp)
          have hr := ihy (fun z hz => hs z (List.mem_cons_of_mem _ hz))
          rw [neg]
          omega
      have hb := balance xs
      omega
    · omega

/-- A score threshold realizes the unrestricted score value exactly when
there is no strictly positive bin before a strictly negative one. -/
theorem zero_regret_iff (xs : List Int) :
    pos xs - best xs = 0 ↔ NoInversion xs := by
  constructor
  · intro h
    rw [NoInversion, List.pairwise_iff_getElem]
    intro i j hi hj hij hx
    have hb := inversion_bound xs i j hi hj hij
    omega
  · intro h
    rw [perfect_if_ordered xs h]
    omega

end TactileLimits.Threshold

/- Dependency audit. -/
#print axioms TactileLimits.Threshold.suffix_upper
#print axioms TactileLimits.Threshold.suffix_attains
#print axioms TactileLimits.Threshold.sandwich
#print axioms TactileLimits.Threshold.balance
#print axioms TactileLimits.Threshold.cut_regret
#print axioms TactileLimits.Threshold.minimum_regret
#print axioms TactileLimits.Threshold.neg_dominates
#print axioms TactileLimits.Threshold.regret_cons
#print axioms TactileLimits.Threshold.inversion_bound
#print axioms TactileLimits.Threshold.perfect_if_ordered
#print axioms TactileLimits.Threshold.zero_regret_iff

/-!
# Compressing tactile groups to a score before thresholding

An outer list orders distinct scores from low to high. Each inner list contains
the weighted utility differences of all tactile groups sharing that score.
The groupwise oracle sees the individual entries. A score rule may distinguish
different outer bins but must treat entries within each bin alike.
-/

namespace TactileLimits.Grouped

open TactileLimits.Threshold

/-- The score-level utility differences. -/
def totals (bins : List (List Int)) : List Int := bins.map List.sum

/-- Optimal gain using the individual tactile groups. -/
def full (bins : List (List Int)) : Int := (bins.map pos).sum

/-- Total gain lost by requiring a common decision within each score bin. -/
def tieLoss (bins : List (List Int)) : Int :=
  (bins.map (fun g => min (pos g) (neg g))).sum

/-- No single score bin contains both signs strictly. Zeros are unrestricted. -/
def consistent (g : List Int) : Prop :=
  (∀ x ∈ g, x ≤ 0) ∨ (∀ x ∈ g, 0 ≤ x)

/-- Nonnegativity and the two ways in which one side can vanish. -/
theorem mass_signs (g : List Int) :
    0 ≤ pos g ∧ 0 ≤ neg g ∧
      (pos g = 0 ↔ ∀ x ∈ g, x ≤ 0) ∧ (neg g = 0 ↔ ∀ x ∈ g, 0 ≤ x) := by
  induction g with
  | nil => simp [pos, neg]
  | cons x xs ih =>
    rcases ih with ⟨hp, hn, hp0, hn0⟩
    simp only [pos, neg, List.forall_mem_cons, ← hp0, ← hn0]
    clear hp0 hn0
    omega

/-- The minority mass vanishes exactly when one decision is optimal throughout
a bin, including the degenerate cases of an empty or all-zero bin. -/
theorem consistent_iff (g : List Int) :
    min (pos g) (neg g) = 0 ↔ consistent g := by
  obtain ⟨hp, hn, hp0, hn0⟩ := mass_signs g
  rw [consistent, ← hp0, ← hn0]
  clear hp0 hn0
  omega

/-- Loss from merging ties is nonnegative and vanishes precisely when each
bin separately admits a common optimal action. -/
theorem tie_loss_criterion (bins : List (List Int)) :
    0 ≤ tieLoss bins ∧ (tieLoss bins = 0 ↔ ∀ g ∈ bins, consistent g) := by
  induction bins with
  | nil => simp [tieLoss]
  | cons g gs ih =>
    obtain ⟨h, he⟩ := ih
    have hp := (mass_signs g).1
    have hn := (mass_signs g).2.1
    rw [List.forall_mem_cons, ← he, ← consistent_iff]
    clear he
    simp only [tieLoss, List.map_cons, List.sum_cons] at h ⊢
    omega

/-- Gain available from full group identity beyond the best unconstrained
score rule is precisely the within-bin cancellation. -/
theorem compression_identity (bins : List (List Int)) :
    full bins - pos (totals bins) = tieLoss bins := by
  induction bins with
  | nil => simp [full, pos, totals, tieLoss]
  | cons g gs ih =>
    have h := balance g
    simp only [full, totals, tieLoss, List.map_cons, List.sum_cons, pos] at ih ⊢
    omega

/-- Total regret of the best threshold is exactly the sum of compression
loss and the additional loss of enforcing monotonicity on the scores. -/
theorem decomposition (bins : List (List Int)) :
    full bins - best (totals bins) =
      tieLoss bins + (pos (totals bins) - best (totals bins)) := by
  have h := compression_identity bins
  omega

/-- A threshold attains the full tactile value exactly when each bin admits
a common optimal action and the totals have no positive-before-negative pair. -/
theorem zero_total_regret_iff (bins : List (List Int)) :
    full bins - best (totals bins) = 0 ↔
      (∀ g ∈ bins, consistent g) ∧ NoInversion (totals bins) := by
  obtain ⟨h, he⟩ := tie_loss_criterion bins
  have ho := (sandwich (totals bins)).2
  rw [decomposition, ← he, ← zero_regret_iff]
  clear he
  omega

end TactileLimits.Grouped

/- Grouped-score dependency audit. -/
#print axioms TactileLimits.Grouped.mass_signs
#print axioms TactileLimits.Grouped.consistent_iff
#print axioms TactileLimits.Grouped.tie_loss_criterion
#print axioms TactileLimits.Grouped.compression_identity
#print axioms TactileLimits.Grouped.decomposition
#print axioms TactileLimits.Grouped.zero_total_regret_iff
