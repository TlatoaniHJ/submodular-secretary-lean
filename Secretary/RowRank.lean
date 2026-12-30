import Secretary.RowPlan

/-! A fractional version of the insertion-rank argument from SubmodularSecretary.Single. Fractional plans form a compact convex set, which lets the hard distribution be chosen before the stopping rule. -/
open Finset SubmodularSecretary SubmodularSecretary.MonotoneSettled
namespace Secretary.Partition.Row
noncomputable section
variable {n : ℕ}

def partialEntry {t : ℕ} (X : Plan n) (B : ℝ) (T : Finset ℕ)
    (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin t)) : ℝ :=
  if ht : 0 < t ∧ t ≤ n then
    entry X (partialWeights B T π σ) (π ⟨t-1, by omega⟩) π
  else 0

def recordStop (X : Plan n) (B ε : ℝ) (U : ℕ → Finset ℕ)
    (π : Equiv.Perm (Fin n)) : (t : ℕ) → RankCode t → ℝ
  | 0, _ => 0
  | t+1, c => if c.2 = Fin.last t then
      max (partialEntry X B (U (t+1)) π (codePermutation (t+1) c) - ε) 0 else 0

theorem recordStop_nonneg (X : Plan n) (B ε : ℝ) (U : ℕ → Finset ℕ)
    (π : Equiv.Perm (Fin n)) (t : ℕ) (c : RankCode t) :
    0 ≤ recordStop X B ε U π t c := by
  cases t with
  | zero => rfl
  | succ t => unfold recordStop; split <;> positivity

def Homogeneous (X : Plan n) (B ε : ℝ) (H : Set ℕ)
    (U : ℕ → Finset ℕ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ t, t ≤ n → ∀ T : Finset ℕ, (↑T : Set ℕ) ⊆ H → T.card = t →
    ∀ σ : Equiv.Perm (Fin t),
      |partialEntry X B (U t) π σ - partialEntry X B T π σ| < ε

theorem recordStop_le_actual {X : Plan n} (hx : X ∈ plans n) (B ε : ℝ)
    (H : Set ℕ) (U : ℕ → Finset ℕ) (π : Equiv.Perm (Fin n))
    (hh : Homogeneous X B ε H U π) (t : ℕ) (ht : t+1 ≤ n)
    (T : Finset ℕ) (hTH : (↑T : Set ℕ) ⊆ H) (hT : T.card = t+1) (c : RankCode (t+1)) :
    recordStop X B ε U π (t+1) c ≤
      entry X (partialWeights B T π (codePermutation (t+1) c)) (π ⟨t,by omega⟩) π := by
  have h := (abs_lt.mp (hh (t+1) ht T hTH hT (codePermutation (t+1) c))).2
  have he : partialEntry X B T π (codePermutation (t+1) c) =
      entry X (partialWeights B T π (codePermutation (t+1) c)) (π ⟨t,by omega⟩) π := by
    simp [partialEntry, ht]
  rw [he] at h
  have hb : 0 ≤ entry X (partialWeights B T π (codePermutation (t+1) c))
      (π ⟨t,by omega⟩) π := hx.1.1 _ _
  change (if c.2 = Fin.last t then max (partialEntry X B (U (t+1)) π
    (codePermutation (t+1) c) - ε) 0 else 0) ≤ _
  split
  · exact max_le (by linarith) hb
  · exact hb

theorem cumulative_le {X : Plan n} (hx : X ∈ plans n) (B ε : ℝ)
    (H : Set ℕ) (U : ℕ → Finset ℕ) (π : Equiv.Perm (Fin n))
    (hh : Homogeneous X B ε H U π) :
    ∀ t, t ≤ n → ∀ T : Finset ℕ, (↑T : Set ℕ) ⊆ H → T.card = t → ∀ c : RankCode t,
      cumulativeStop (recordStop X B ε U π) t c ≤
        ∑ j ∈ prefixLabels π t, entry X (partialWeights B T π (codePermutation t c)) j π := by
  intro t
  induction t with
  | zero => intro ht T hTH hT c; simp [cumulativeStop, prefixLabels]
  | succ t ih =>
    intro ht T hTH hT c
    rcases c with ⟨c,r⟩
    let T' := T.erase (T.orderEmbOfFin hT r)
    have hT' : T'.card = t := erase_orderEmb_card T hT r
    have hT'H : (↑T' : Set ℕ) ⊆ H := fun i hi => hTH (mem_erase.mp hi).2
    have hprev := ih (by omega) T' hT'H hT' c
    have he : (∑ j ∈ prefixLabels π t, entry X (partialWeights B T' π (codePermutation t c)) j π) =
        ∑ j ∈ prefixLabels π t, entry X (partialWeights B T π (codePermutation (t+1) (c,r))) j π := by
      apply sum_congr rfl
      intro j hj
      apply locality hx
      intro i hi
      exact (partialWeights_delete B T hT π (codePermutation t c) r i
        (by have := (mem_prefixLabels π t j).mp hj; omega)).symm
    rw [he] at hprev
    have hnew := recordStop_le_actual hx B ε H U π hh t ht T hTH hT (c,r)
    rw [prefixLabels_succ π t (by omega), sum_insert (by simp)]
    change cumulativeStop (recordStop X B ε U π) t c +
      recordStop X B ε U π (t+1) (c,r) ≤ _
    linarith

theorem maximum_bound {X : Plan n} (hx : X ∈ plans n) (B ε : ℝ)
    (H : Set ℕ) (U : ℕ → Finset ℕ) (π : Equiv.Perm (Fin n))
    (hh : Homogeneous X B ε H U π) :
    ∀ t, ∀ ht : t ≤ n, ∀ T : Finset ℕ, (↑T : Set ℕ) ⊆ H → ∀ _hT : T.card = t,
      ∀ c : RankCode t, ∀ j : Fin t, (∀ i, codePermutation t c i ≤ codePermutation t c j) →
        entry X (partialWeights B T π (codePermutation t c))
          (π ⟨j.val,j.isLt.trans_le ht⟩) π ≤
            lastRecordPayoff (recordStop X B ε U π) t c + 2*ε := by
  intro t
  induction t with
  | zero => intro ht T hTH hT c j; exact Fin.elim0 j
  | succ t ih =>
    intro ht T hTH hT c j hmax
    rcases c with ⟨c,r⟩
    cases j using Fin.lastCases with
    | last =>
      have hr : r = Fin.last t := by
        apply le_antisymm (Fin.le_last r)
        have h := hmax ((insertLastRank (codePermutation t c) r).symm (Fin.last t))
        simpa only [codePermutation, Equiv.apply_symm_apply, insertLastRank_last] using h
      have habs := (abs_lt.mp (hh (t+1) ht T hTH hT (codePermutation (t+1) (c,r)))).1
      have hp : partialEntry X B T π (codePermutation (t+1) (c,r)) =
          entry X (partialWeights B T π (codePermutation (t+1) (c,r)))
            (π ⟨t,by omega⟩) π := by simp [partialEntry, ht]
      rw [hp] at habs
      change _ ≤ (if r = Fin.last t then recordStop X B ε U π (t+1) (c,r)
        else lastRecordPayoff (recordStop X B ε U π) t c) + 2*ε
      rw [ite_eq_left hr]
      simp only [recordStop, hr, ↓reduceIte]
      have hm := le_max_left (partialEntry X B (U (t+1)) π
        (codePermutation (t+1) (c,r)) - ε) 0
      simp only [hr] at habs hm
      simp only [Fin.val_last]
      linarith
    | cast j =>
      have hr : r ≠ Fin.last t := by
        intro he
        have h := hmax (Fin.last t)
        simp only [codePermutation, insertLastRank_last, insertLastRank_castSucc, he,
          Fin.succAbove_last_apply] at h
        have hj := (codePermutation t c j).isLt
        change t ≤ (codePermutation t c j).val at h
        omega
      have hmax' : ∀ i, codePermutation t c i ≤ codePermutation t c j := by
        intro i
        have h := hmax i.castSucc
        simp only [codePermutation, insertLastRank_castSucc] at h
        exact (Fin.succAboveOrderEmb r).le_iff_le.mp h
      let T' := T.erase (T.orderEmbOfFin hT r)
      have hT' : T'.card = t := erase_orderEmb_card T hT r
      have hT'H : (↑T' : Set ℕ) ⊆ H := fun i hi => hTH (mem_erase.mp hi).2
      have hprev := ih (by omega) T' hT'H hT' c j hmax'
      have he : entry X (partialWeights B T π (codePermutation (t+1) (c,r)))
          (π ⟨j.val, j.isLt.trans_le (by omega : t ≤ n)⟩) π =
          entry X (partialWeights B T' π (codePermutation t c))
          (π ⟨j.val, j.isLt.trans_le (by omega : t ≤ n)⟩) π := by
        apply locality hx
        intro i hi
        simp only [Equiv.symm_apply_apply] at hi
        exact partialWeights_delete B T hT π (codePermutation t c) r i (by omega)
      change entry X (partialWeights B T π (codePermutation (t+1) (c,r)))
          (π ⟨j.val, j.isLt.trans_le (by omega : t ≤ n)⟩) π ≤ _
      rw [he]
      simpa only [lastRecordPayoff, hr, ↓reduceIte] using hprev

end
end Secretary.Partition.Row
