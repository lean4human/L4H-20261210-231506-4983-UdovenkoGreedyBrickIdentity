-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Combinatorics.GreedyBrick.OriginalIdentity

open D5.S3.ArithSums.GreedyBrickCapacityTotality
open D5.S3.Combinatorics.GreedyBrick.OriginalIdentity (a)

private theorem greedyBrickExtendRow_eq (n : ℕ) :
    ∀ ws : List ℕ, GreedyBrickA395531.extendRow n ws = extendRow n ws
  | [] => rfl
  | [w] => rfl
  | w :: v :: ws => by
    simp only [GreedyBrickA395531.extendRow, extendRow,
      greedyBrickExtendRow_eq n (v :: ws)]

private theorem greedyBrickPlaceBrick_eq (n : ℕ) (ws : List ℕ) :
    GreedyBrickA395531.placeBrick n ws = sourceRowStep n ws := by
  cases ws <;> simp only [GreedyBrickA395531.placeBrick, sourceRowStep, greedyBrickExtendRow_eq]

private theorem greedyBrickRows_eq (k : ℕ) :
    GreedyBrickA395531.rowsAfter k = widths (trajectory k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [GreedyBrickA395531.rowsAfter, trajectory, ih, greedyBrickPlaceBrick_eq]
    exact (row_transition_correspondence (k + 1) (trajectory k) (Nat.succ_pos k)).symm

private theorem greedyBrickWidths_length (cs : List ℕ) : (widths cs).length = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [widths, ih]

private theorem greedyBrickFirstRowBrick (m : ℕ) (hm : 1 ≤ m) :
    GreedyBrickA395531.IsFirstRowBrick m (a m) := by
  classical
  have spec : 0 < a m ∧ (trajectory (a m)).length = m ∧
      (∀ k < a m, (trajectory k).length < m) ∧
      a m ≤ if m = 1 then 1 else 2 * m * (m - 1) - 1 := by
    simpa only [a, dif_pos hm, birth] using Nat.find_spec (birth_totality m hm)
  refine ⟨spec.1, ?_, ?_⟩
  · simpa only [greedyBrickRows_eq, greedyBrickWidths_length] using spec.2.1
  · intro k hk
    simpa only [greedyBrickRows_eq, greedyBrickWidths_length] using spec.2.2.1 k hk

theorem wishpool_solution : wishpool_target_prop := by
  intro m hm
  have first := greedyBrickFirstRowBrick m hm
  have next := greedyBrickFirstRowBrick (a m) first.1
  exact ⟨a m, a (a m), first, next,
    D5.S3.Combinatorics.GreedyBrick.OriginalIdentity.result m hm⟩
