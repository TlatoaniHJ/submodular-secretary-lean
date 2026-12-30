import Secretary.DetailOutput

/-! Correctness of the vector implementation of the refined calculation. -/
open MeasureTheory Set
open scoped NNReal
namespace Secretary.RankStop
noncomputable section
variable {k : ℕ}
open Residual (unitBirth)

theorem readValues_storeValues {α : Type} (f : Entry k → α) : readValues (storeValues f) = f := by
  funext z
  cases z <;> simp [readValues,storeValues]

theorem readBlocks_blocks (x : Address k → ℕ) : readBlocks (blocks x) = x := by
  funext i
  simp [readBlocks,blocks,readValues_storeValues]

theorem detailSeriesV_eq (F : (Address k → ℕ) → Address k → ℕ) (x : Blocks k)
    (Q τ r : ℕ) :
    let p := detailSeriesV F x Q τ r
    (readBlocks p.1,readBlocks p.2) = detailSeries F (readBlocks x) Q τ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    dsimp only at ih ⊢
    rw [detailSeries, ← ih,detailSeriesV]
    simp only [readBlocks_blocks,packDetails_eq]

theorem detailCellV_eq (d : Detail k) (l : Row k → ℕ) (Q B D r : ℕ) (x : Blocks k) :
    readBlocks (detailCellV d l Q B D r x) = detailCell d l Q B D r (readBlocks x) := by
  have hh := congrArg Prod.snd (detailSeriesV_eq (detailStep d l B D) x Q (duration Q B (B+1)) r)
  simp only [detailCellV, detailCell, show (Vector.ofFn l).get = l from funext (Vector.get_ofFn l),
    readBlocks_blocks,packDetails_eq,readValues_storeValues]
  simp only [detailStep,rememberEntry_eq] at hh ⊢
  simp only [hh]

theorem detailRunV_eq (d : Detail k) (Q D a : ℕ) (l : ℕ → Row k → ℕ) (r : ℕ → ℕ) (m : ℕ) :
    readBlocks (detailRunV d Q D a l r m) = detailRun d Q D a l r m := by
  induction m with
  | zero => rw [detailRunV,detailRun,readBlocks_blocks]
  | succ m ih => rw [detailRunV,detailRun,detailCellV_eq,ih]

theorem detailTotal_eq (d : Detail k) (Q D a : ℕ) (l : ℕ → Row k → ℕ) (r : ℕ → ℕ) :
    detailTotal d Q D a l r = detailOutput d Q D a l r := by
  simp only [detailTotal,detailOutput,detailRunV_eq]

theorem detailTotal_lower (d : Detail k) (p : Plan k) {Q : ℕ}
    (hk : 0 < k) (hQ : 0 < Q) (r : ℕ → ℕ) :
    units Q (detailTotal d Q p.den p.first p.row r) ≤ planRate p d.u d.a d.v := by
  rw [detailTotal_eq]
  exact detailOutput_lower d p hk hQ r


end
end Secretary.RankStop
