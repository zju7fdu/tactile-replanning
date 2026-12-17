import Std

/-!
# Sharp threshold regret bounds under interval uncertainty

Each row represents a fine tactile cell, with uncertainty in its mass-weighted
net replan advantage. Feasible lists use the full Cartesian product of the
intervals. A specified score cut puts the keep cells on the left and the
replan cells on the right. Cells of tied score must stay on the same side.
-/

namespace TactileLimits.Intervals

structure Cell where
  lo : Int
  hi : Int
  ordered : lo ≤ hi

/-- A coordinatewise choice, including a separate value for repeated cells. -/
def feasible : List Cell → List Int → Prop
  | [], [] => True
  | c :: cs, d :: ds => (c.lo ≤ d ∧ d ≤ c.hi) ∧ feasible cs ds
  | _, _ => False

/-- Projection of zero onto the interval. -/
def near (c : Cell) : Int := max c.lo (min c.hi 0)

/-- One projection simultaneously minimizes the two possible action losses. -/
theorem near_cell (c : Cell) :
    (c.lo ≤ near c ∧ near c ≤ c.hi) ∧
    max 0 (near c) = max 0 c.lo ∧ max 0 (-near c) = max 0 (-c.hi) := by
  have h := c.ordered
  unfold near
  omega

def pos (ds : List Int) : Int := (ds.map (fun d => max 0 d)).sum
def neg (ds : List Int) : Int := (ds.map (fun d => max 0 (-d))).sum

/-- Loss relative to a separate optimal choice for every fine cell. -/
def regret (l r : List Int) : Int := pos l + neg r

def lower (l r : List Cell) : Int := regret (l.map Cell.lo) (r.map Cell.hi)
def upper (l r : List Cell) : Int := regret (l.map Cell.hi) (r.map Cell.lo)

/-- The positive mass increases and negative mass decreases in each coordinate. -/
theorem mass_bounds (cs : List Cell) (ds : List Int) (h : feasible cs ds) :
    (pos (cs.map Cell.lo) ≤ pos ds ∧ pos ds ≤ pos (cs.map Cell.hi)) ∧
    (neg (cs.map Cell.hi) ≤ neg ds ∧ neg ds ≤ neg (cs.map Cell.lo)) := by
  induction cs generalizing ds with
  | nil =>
    cases ds with
    | nil => simp [pos, neg]
    | cons d ds => contradiction
  | cons c cs ih =>
    cases ds with
    | nil => contradiction
    | cons d ds =>
      obtain ⟨hd, tail⟩ := h
      have ht := ih ds tail
      simp only [pos, neg, List.map_cons, List.sum_cons] at ht ⊢
      omega

/-- Both endpoint vectors are allowed by the product uncertainty set. -/
theorem endpoints (cs : List Cell) :
    feasible cs (cs.map Cell.lo) ∧ feasible cs (cs.map Cell.hi) := by
  induction cs with
  | nil => simp [feasible]
  | cons c cs ih => simp [feasible, c.ordered, ih.1, ih.2]

/-- The same vector minimizes positive and negative mass simultaneously. -/
theorem near_vector (cs : List Cell) :
    feasible cs (cs.map near) ∧
    pos (cs.map near) = pos (cs.map Cell.lo) ∧
    neg (cs.map near) = neg (cs.map Cell.hi) := by
  induction cs with
  | nil => simp [feasible, pos, neg]
  | cons c cs ih =>
    obtain ⟨hc, hp, hn⟩ := near_cell c
    obtain ⟨hf, hl, hr⟩ := ih
    refine ⟨⟨hc, hf⟩, ?_⟩
    simp only [pos, neg, List.map_cons, List.sum_cons, hp, hn] at hl hr ⊢
    rw [hl, hr]
    exact ⟨rfl, rfl⟩

/-- Every feasible realization lies between the two explicit loss bounds. -/
theorem fixed_cut_bounds (l r : List Cell) (x y : List Int)
    (hx : feasible l x) (hy : feasible r y) :
    lower l r ≤ regret x y ∧ regret x y ≤ upper l r := by
  have hp := (mass_bounds l x hx).1
  have hn := (mass_bounds r y hy).2
  unfold lower upper regret
  omega

/-- For this cut the upper bound is attained by taking the high endpoints
on the keep side and the low endpoints on the replan side. -/
theorem maximum_attained (l r : List Cell) :
    ∃ x y, feasible l x ∧ feasible r y ∧ regret x y = upper l r :=
  ⟨l.map Cell.hi, r.map Cell.lo, (endpoints l).2, (endpoints r).1, rfl⟩

/-- For this cut the lower bound is attained by projecting each cell. -/
theorem minimum_attained (l r : List Cell) :
    feasible l (l.map near) ∧ feasible r (r.map near) ∧
    regret (l.map near) (r.map near) = lower l r := by
  refine ⟨(near_vector l).1, (near_vector r).1, ?_⟩
  unfold lower regret
  rw [(near_vector l).2.1, (near_vector r).2.2]

/-- One feasible assignment, selected before the cut, attains the lower
bound for every split of the same ordered list. -/
theorem common_minimizer (cs : List Cell) :
    ∃ ds, feasible cs ds ∧ ∀ l r, cs = l ++ r →
      ∃ x y, ds = x ++ y ∧ feasible l x ∧ feasible r y ∧ regret x y = lower l r := by
  refine ⟨cs.map near, (near_vector cs).1, ?_⟩
  intro l r h
  exact ⟨l.map near, r.map near, by rw [h, List.map_append], minimum_attained l r⟩

end TactileLimits.Intervals

/- Dependency audit. -/
#print axioms TactileLimits.Intervals.near_cell
#print axioms TactileLimits.Intervals.mass_bounds
#print axioms TactileLimits.Intervals.endpoints
#print axioms TactileLimits.Intervals.near_vector
#print axioms TactileLimits.Intervals.fixed_cut_bounds
#print axioms TactileLimits.Intervals.maximum_attained
#print axioms TactileLimits.Intervals.minimum_attained
#print axioms TactileLimits.Intervals.common_minimizer
