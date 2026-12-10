import Mathlib

/-- Extend the highest existing row with room for this brick. Widths are stored top first. -/
def GreedyBrickA395531.extendRow (n : ℕ) : List ℕ → List ℕ
  | [] => [n]
  | [w] => [w + n]
  | w :: v :: ws =>
    if w + n ≤ v then (w + n) :: v :: ws
    else w :: GreedyBrickA395531.extendRow n (v :: ws)

/-- Start a new top row when it fits. Otherwise append to an existing row. -/
def GreedyBrickA395531.placeBrick (n : ℕ) : List ℕ → List ℕ
  | [] => [n]
  | w :: ws =>
    if n ≤ w then n :: w :: ws
    else GreedyBrickA395531.extendRow n (w :: ws)

/-- Occupied row widths after placing the first k bricks. -/
def GreedyBrickA395531.rowsAfter : ℕ → List ℕ
  | 0 => []
  | k + 1 => GreedyBrickA395531.placeBrick (k + 1) (GreedyBrickA395531.rowsAfter k)

/-- Brick k starts row m, where rows are counted from the floor starting at one. -/
def GreedyBrickA395531.IsFirstRowBrick (m k : ℕ) : Prop :=
  0 < k ∧ (GreedyBrickA395531.rowsAfter k).length = m ∧
    ∀ j < k, (GreedyBrickA395531.rowsAfter j).length < m

def wishpool_target_prop : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    ∃ b c : ℕ, GreedyBrickA395531.IsFirstRowBrick m b ∧
      GreedyBrickA395531.IsFirstRowBrick b c ∧
      c = b * (b + 3) / 2 - m
