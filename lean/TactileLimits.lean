import Std

/-!
Finite decision and observability limits for tactile manipulation.
Lean 4.19.0, standard library only.  All examples are mathematical constructions.
-/
namespace TactileLimits

/-! ## 1. Indistinguishability and a quantitative randomized bound

An observation can contain a complete history, plan, clock, or cached state.
Only the inputs actually available before the decision deadline belong in obs.
-/

section Alias
variable {S O A Z : Type}

/-- Incompatible requirements at the same input cannot both be met. -/
theorem no_common_action (obs : S → O) (ok : S → A → Prop)
    (s t : S) (same : obs s = obs t)
    (sep : ∀ a, ¬ (ok s a ∧ ok t a)) (π : O → A) :
    ¬ (ok s (π (obs s)) ∧ ok t (π (obs t))) := by
  rw [same]
  exact sep _

/-- Error on a list of random seeds. Multiplicities encode rational probabilities. -/
def errors (seeds : List Z) (π : O → Z → A) (obs : S → O)
    (ok : S → A → Bool) (s : S) : Nat :=
  (seeds.map (fun z => if ok s (π (obs s) z) then 0 else 1)).sum

/-- Each common seed fails in at least one world. The coupling does not
change either marginal error count. -/
theorem randomized_error (seeds : List Z) (π : O → Z → A) (obs : S → O)
    (ok : S → A → Bool) (s t : S) (same : obs s = obs t)
    (sep : ∀ a, ¬ (ok s a = true ∧ ok t a = true)) :
    seeds.length ≤ errors seeds π obs ok s + errors seeds π obs ok t := by
  induction seeds with
  | nil => simp [errors]
  | cons z zs ih =>
    have h := sep (π (obs t) z)
    simp only [errors, List.length_cons, List.map_cons, List.sum_cons, same] at ih ⊢
    cases hs : ok s (π (obs t) z) <;> cases ht : ok t (π (obs t) z) <;>
      simp_all <;> omega

/-- Two aliased worlds of weights m and n. Divide by (m+n) times the
number of seeds, when positive, to obtain the failure probability bound. -/
theorem weighted_randomized_error (seeds : List Z) (π : O → Z → A) (obs : S → O)
    (ok : S → A → Bool) (s t : S) (same : obs s = obs t)
    (sep : ∀ a, ¬ (ok s a = true ∧ ok t a = true)) (m n : Nat) :
    min m n * seeds.length ≤
      m * errors seeds π obs ok s + n * errors seeds π obs ok t := by
  have h := Nat.mul_le_mul_left (min m n) (randomized_error seeds π obs ok s t same sep)
  rw [Nat.mul_add] at h
  exact Nat.le_trans h (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.min_le_left m n))
    (Nat.mul_le_mul_right _ (Nat.min_le_right m n)))

end Alias

/-! ## 2. A concrete scalar contact model

Current load is p. Previous load was p - v, so v is a signed trend.
Next load under correction u is p + v + u. Success is staying within r
of target p. Negative values refer to signed errors around the target.
-/
namespace Contact

def safe (p r v u : Int) : Prop := p - r ≤ p + v + u ∧ p + v + u ≤ p + r

def test (p r v u : Int) : Bool :=
  decide (p - r ≤ p + v + u ∧ p + v + u ≤ p + r)

theorem opposite_trends (p r d : Int) (hd : r < d) (u : Int) :
    ¬ (safe p r d u ∧ safe p r (-d) u) := by
  unfold safe
  omega

/-- Any action computed from the current reading alone fails on one trend. -/
theorem current_only (p r d : Int) (hd : r < d) (π : Int → Int) :
    ¬ (safe p r d (π p) ∧ safe p r (-d) (π p)) :=
  opposite_trends p r d hd (π p)

/-- Stale context c may include a sampled action chunk. When the same command
must be issued for both post-query disturbances, it cannot cover both. -/
theorem stale_chunk {C : Type} (p r d : Int) (hd : r < d)
    (c : C) (chunk : C → Nat → Int) (deadline : Nat) :
    ¬ (safe p r d (chunk c deadline) ∧ safe p r (-d) (chunk c deadline)) :=
  opposite_trends p r d hd (chunk c deadline)

/-- A randomized policy on the same current reading also has an error bound. -/
theorem current_randomized {Z : Type} (p r d : Int) (hd : r < d)
    (π : Int → Z → Int) (seeds : List Z) :
    seeds.length ≤ errors seeds π (fun _ : Int => p) (test p r) d +
      errors seeds π (fun _ : Int => p) (test p r) (-d) := by
  apply randomized_error seeds π (fun _ : Int => p) (test p r) d (-d) rfl
  intro u h
  apply opposite_trends p r d hd u
  simpa [test, safe] using h

/-- Previous and current samples suffice here, assuming persistence of
the measured trend for one step and no bound on the new command. -/
def feedback (previous current : Int) : Int := previous - current

theorem two_samples (p r v : Int) (hr : 0 ≤ r) :
    safe p r v (feedback (p - v) p) := by
  unfold safe feedback
  omega

/-- Exact feasibility boundary for a bounded correction in this example. -/
theorem bounded_correction_iff (p r v b : Int) (hr : 0 ≤ r) (hb : 0 ≤ b) :
    (∃ u : Int, -b ≤ u ∧ u ≤ b ∧ safe p r v u) ↔
      -(r + b) ≤ v ∧ v ≤ r + b := by
  constructor
  · rintro ⟨u, h₁, h₂, h₃⟩
    unfold safe at h₃
    omega
  · intro hv
    refine ⟨max (-b) (min b (-v)), ?_⟩
    unfold safe
    omega

end Contact

/-! ## 3. Exact value of revealing a tactile group before a binary decision

Hold all gate inputs except extra touch fixed. One row per distinguishable
tactile group. Integers are utility totals in a common unit, already weighted
by group mass. Rational inputs can be cleared of a common denominator.
K = keep, R = replan. Costs may already be deducted from each payoff.
-/

namespace Value

structure Row where
  k : Int
  r : Int
  deriving Repr

def total (f : Row → Int) (xs : List Row) : Int := (xs.map f).sum

def K (xs : List Row) : Int := total Row.k xs
def R (xs : List Row) : Int := total Row.r xs
def blind (xs : List Row) : Int := max (K xs) (R xs)
def informed (xs : List Row) : Int := total (fun x => max x.k x.r) xs
def pos (xs : List Row) : Int := total (fun x => max 0 (x.r - x.k)) xs
def neg (xs : List Row) : Int := total (fun x => max 0 (x.k - x.r)) xs

/-- true chooses R. One bit per group; missing choices default to K. -/
def score : List Row → List Bool → Int
  | [], _ => 0
  | x :: xs, [] => x.k + score xs []
  | x :: xs, a :: actions => (if a then x.r else x.k) + score xs actions

def oracle (xs : List Row) : List Bool := xs.map (fun x => decide (x.k < x.r))

theorem score_upper (xs : List Row) (actions : List Bool) :
    score xs actions ≤ informed xs := by
  induction xs generalizing actions with
  | nil => simp [score, informed, total]
  | cons x xs ih =>
    cases actions with
    | nil =>
      have h := ih []
      simp only [score, informed, total, List.map_cons, List.sum_cons] at h ⊢
      omega
    | cons a rest =>
      have h := ih rest
      cases a <;> simp [score, informed, total] at h ⊢ <;> omega

theorem oracle_attains (xs : List Row) : score xs (oracle xs) = informed xs := by
  induction xs with
  | nil => simp [score, informed, total]
  | cons x xs ih =>
    simp [oracle, score, informed, total] at ih ⊢
    split <;> omega

theorem split_value (xs : List Row) :
    informed xs = K xs + pos xs ∧ informed xs = R xs + neg xs := by
  induction xs with
  | nil => simp [informed, K, R, pos, neg, total]
  | cons x xs ih =>
    simp only [informed, K, R, pos, neg, total, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- The benefit of revealing touch equals the smaller of the two
opposing accumulated advantages. -/
theorem exact_value (xs : List Row) :
    informed xs - blind xs = min (pos xs) (neg xs) := by
  have h := split_value xs
  unfold blind
  omega

theorem sign_witnesses (xs : List Row) :
    0 ≤ pos xs ∧ 0 ≤ neg xs ∧
    (0 < pos xs ↔ ∃ x ∈ xs, x.k < x.r) ∧
    (0 < neg xs ↔ ∃ x ∈ xs, x.r < x.k) := by
  induction xs with
  | nil => simp [pos, neg, total]
  | cons x xs ih =>
    simp only [pos, neg, total, List.map_cons, List.sum_cons] at ih ⊢
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
    rcases ih with ⟨hp, hn, h₁, h₂⟩
    rw [← h₁, ← h₂]
    clear h₁ h₂
    omega

theorem strict_value_iff (xs : List Row) :
    blind xs < informed xs ↔
      (∃ x ∈ xs, x.k < x.r) ∧ (∃ y ∈ xs, y.r < y.k) := by
  have h := exact_value xs
  rcases sign_witnesses xs with ⟨_, _, hp, hn⟩
  rw [← hp, ← hn]
  clear hp hn
  omega

/-- One global choice for the entire group. -/
def fixed (xs : List Row) (replan : Bool) : Int := if replan then R xs else K xs

theorem blind_is_best (xs : List Row) :
    (∀ a, fixed xs a ≤ blind xs) ∧ (∃ a, fixed xs a = blind xs) := by
  constructor
  · intro a
    cases a <;> simp [fixed, blind] <;> omega
  · refine ⟨decide (K xs < R xs), ?_⟩
    simp [fixed, blind]
    split <;> omega

end Value

/-! ## 4. A limitation of monotone alarms

The low-error group favors replanning, the high-error group favors keeping.
The alarm cannot choose replan only in the lower-error group.
-/
namespace Alarm
open Value

def payoff (x : Row) (switch : Bool) : Int := if switch then x.r else x.k

theorem monotone_regret (lo hi : Row) (a b : Bool)
    (mono : a = true → b = true)
    (hl : lo.k < lo.r) (hh : hi.r < hi.k) :
    payoff lo a + payoff hi b + min (lo.r - lo.k) (hi.k - hi.r) ≤
      lo.r + hi.k := by
  cases a <;> cases b <;> simp [payoff] at mono ⊢ <;> omega

/-- No nondecreasing binary gate on this scalar score beats the best
fixed choice on this pair of groups. Either fixed choice is allowed. -/
theorem monotone_ceiling (lo hi : Row) (a b : Bool)
    (mono : a = true → b = true)
    (hl : lo.k < lo.r) (hh : hi.r < hi.k) :
    payoff lo a + payoff hi b ≤ blind [lo, hi] := by
  have h := monotone_regret lo hi a b mono hl hh
  simp [blind, K, R, total]
  omega

def trigger (e threshold : Int) : Bool := decide (threshold ≤ e)

theorem threshold_ceiling (lo hi : Row) (eLo eHi t : Int)
    (he : eLo ≤ eHi) (hl : lo.k < lo.r) (hh : hi.r < hi.k) :
    payoff lo (trigger eLo t) + payoff hi (trigger eHi t) ≤ blind [lo, hi] := by
  apply monotone_ceiling _ _ _ _ _ hl hh
  simp only [trigger, decide_eq_true_eq]
  omega

/-- Synthetic 20-trial example: scores 1 and 2, ten trials per group.
Every threshold wins at most 10, group-aware selection wins 18. -/
theorem two_group_example (t : Int) :
    payoff ⟨1,9⟩ (trigger 1 t) + payoff ⟨9,1⟩ (trigger 2 t) ≤ 10 ∧
    informed [⟨1,9⟩, ⟨9,1⟩] = 18 := by
  constructor
  · have h := threshold_ceiling ⟨1,9⟩ ⟨9,1⟩ 1 2 t (by decide) (by decide) (by decide)
    exact h
  · decide

end Alarm

/-! ## 5. Identical demonstrations, opposite off-demonstration effects

At scalar state x the demonstrator chooses a = x. The two models agree
on the whole demonstrator graph, even with an unlimited choice of x.
The desired response at deployment is x + 1.
-/
namespace Identification

def response (direct : Bool) (x a : Int) : Int :=
  if direct then x + (a - x) else x - (a - x)

def logData (direct : Bool) (xs : List Int) : List (Int × Int × Int) :=
  xs.map (fun x => (x, x, response direct x x))

theorem same_demo (x : Int) :
    response true x x = x ∧ response false x x = x := by
  simp [response]

theorem same_log (xs : List Int) : logData true xs = logData false xs := by
  simp [logData, response]

theorem opposite_for_offset (x d : Int) (hd : 0 < d) :
    response false x (x+d) < x ∧ x < response true x (x+d) := by
  simp [response]
  omega

/-- Even in a single known model, one common point forecast y cannot
track both queries a=x+d and a=x-d. The total absolute error is at least
2 times the absolute offset. The forecast f can be arbitrary but cannot see the candidate action. -/
theorem action_blind_L1 (direct : Bool) (x d : Int)
    (f : Int → Int) :
    2 * max d (-d) ≤
      max (f x - response direct x (x+d)) (response direct x (x+d) - f x) +
      max (f x - response direct x (x-d)) (response direct x (x-d) - f x) := by
  cases direct <;> simp only [response, if_true, Bool.false_eq_true, if_false] <;> omega

/-- A learner sees all logged (state, action, next reading) triples and
the test state. No deterministic learner is correct in both worlds. -/
theorem no_passive_learner
    (learner : List (Int × Int × Int) → Int → Int) (xs : List Int) (x : Int) :
    ¬ (response true x (learner (logData true xs) x) = x+1 ∧
       response false x (learner (logData false xs) x) = x+1) := by
  rw [same_log xs]
  simp only [response, if_true, Bool.false_eq_true, if_false]
  omega

/-- A single off-graph query at a=x+1 separates these two models.
The response is used as the next choice of action at the same test state. -/
theorem one_probe_suffices (direct : Bool) (x : Int) :
    response direct x (response direct x (x+1)) = x+1 := by
  cases direct <;> simp [response] <;> omega

end Identification
end TactileLimits

/- Dependency audit for every theorem above. -/
#print axioms TactileLimits.no_common_action
#print axioms TactileLimits.randomized_error
#print axioms TactileLimits.weighted_randomized_error
#print axioms TactileLimits.Contact.opposite_trends
#print axioms TactileLimits.Contact.current_only
#print axioms TactileLimits.Contact.stale_chunk
#print axioms TactileLimits.Contact.current_randomized
#print axioms TactileLimits.Contact.two_samples
#print axioms TactileLimits.Contact.bounded_correction_iff
#print axioms TactileLimits.Value.score_upper
#print axioms TactileLimits.Value.oracle_attains
#print axioms TactileLimits.Value.split_value
#print axioms TactileLimits.Value.exact_value
#print axioms TactileLimits.Value.sign_witnesses
#print axioms TactileLimits.Value.strict_value_iff
#print axioms TactileLimits.Value.blind_is_best
#print axioms TactileLimits.Alarm.monotone_regret
#print axioms TactileLimits.Alarm.monotone_ceiling
#print axioms TactileLimits.Alarm.threshold_ceiling
#print axioms TactileLimits.Alarm.two_group_example
#print axioms TactileLimits.Identification.same_demo
#print axioms TactileLimits.Identification.same_log
#print axioms TactileLimits.Identification.opposite_for_offset
#print axioms TactileLimits.Identification.action_blind_L1
#print axioms TactileLimits.Identification.no_passive_learner
#print axioms TactileLimits.Identification.one_probe_suffices
