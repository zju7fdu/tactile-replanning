import Threshold

/-!
Run the five-cell example from Section 4.1.

Each cell has probability 1/5. The two fields in a row give success
probabilities in tenths, so every weighted difference has denominator 50.
The query price is zero. The outer list is ordered by score. Its first
bin contains two cells that a score-only rule cannot tell apart.
-/

open TactileLimits.Threshold TactileLimits.Grouped

namespace FiveCells

def rows : List (List (Int × Int)) :=
  [[(2, 8), (7, 3)],  -- score 1, cells A and B
   [(8, 2)],          -- score 2, cell C
   [(4, 6)],          -- score 3, cell D
   [(1, 9)]]          -- score 4, cell E

def baseline := (rows.flatten.map Prod.fst).sum

def bins : List (List Int) :=
  rows.map (fun group => group.map (fun row => row.2 - row.1))

def margins := totals bins
def lookupGain := pos margins
def thresholdGain := best margins
def fullGain := full bins
def compression := tieLoss bins
def ordering := lookupGain - thresholdGain

-- Evaluate the actual definitions used in Theorem 2.
#guard bins == [[6, -4], [-6], [2], [8]]
#guard margins == [2, -6, 2, 8]
#guard (margins.drop 2).sum == thresholdGain
#guard [baseline, baseline + margins.sum, baseline + thresholdGain,
        baseline + lookupGain, baseline + fullGain] == [22, 28, 32, 34, 38]
#guard [compression, ordering] == [4, 2]

-- Specialize the general theorem to this table. The numerical checks above
-- are separate from the proof that holds for every ordered list of bins.
example : fullGain - thresholdGain = compression + ordering :=
  TactileLimits.Grouped.decomposition bins

end FiveCells

open FiveCells

def main : IO Unit := do
  IO.println s!"Weighted margins in units of 1/50: {bins}"
  IO.println s!"Score totals: {margins}"
  IO.println s!"Always keep:    {2 * baseline}%"
  IO.println s!"Always replan:  {2 * (baseline + margins.sum)}%"
  IO.println s!"Best threshold: {2 * (baseline + thresholdGain)}%"
  IO.println s!"Score lookup:   {2 * (baseline + lookupGain)}%"
  IO.println s!"Full touch:     {2 * (baseline + fullGain)}%"
  IO.println s!"Compression loss: {2 * compression} percentage points"
  IO.println s!"Ordering loss:    {2 * ordering} percentage points"
