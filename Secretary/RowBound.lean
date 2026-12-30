import Secretary.TimedRow
import Secretary.HardRow

/-! Single-part hardness under the timed oracle interpreter. External data, including the seed, all clock times and all other rows, can be fixed arbitrarily. -/
open Finset SubmodularSecretary SubmodularSecretary.MonotoneSettled
namespace Secretary.Partition.Row
noncomputable section
variable {n : ℕ}

variable {k : ℕ} {r B : ℝ} {Ω : Type}

theorem Hard.timed_bound (D : Hard k r B) (c : Parts n) (item : Fin k ↪ Fin n)
    (hc : ∀ i j, c (item i) = c (item j))
    (F : (Fin k → ℝ) → Objective n) (hf : Local item F)
    (P : TimedPolicy Ω n) (hp : Legal c P) (seed : Ω)
    (t : Fin n → ℝ) (ht : Function.Injective t) :
    (∑ i, D.mass i * D.pay i (D.best i) *
      (if item (D.best i) ∈ timedOutput P n (F (D.pay i)) seed t then 1 else 0)) < r := by
  obtain ⟨π,X,hx,he⟩ := timed_plan c item F hc hf P hp seed t ht
  simpa only [he] using D.hard π X hx

/-- The contribution of a row with no incoming edges has exactly this form.
The other rows' value and each outgoing edge table are fixed in advance. -/
def unexposed (item : Fin k ↪ Fin n) (g : Objective n) (a : Fin k → ℝ)
    (b : Fin k → Fin n → ℝ) (w : Fin k → ℝ) (S : Items n) :=
  g S + ∑ j, if item j ∈ S then w j * (a j + ∑ y ∈ univ \ S, b j y) else 0

theorem unexposed_local (item : Fin k ↪ Fin n) (g : Objective n) (a : Fin k → ℝ)
    (b : Fin k → Fin n → ℝ) : Local item (unexposed item g a b) := by
  intro u v S h
  unfold unexposed
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases hi : item i ∈ S
  · rw [h i hi]
  · simp [hi]

theorem timed_row (δ : ℝ) (hd : 0 < δ) :
    ∃ k : ℕ, 0 < k ∧ ∀ B : ℝ, 1 < B → ∃ D : Hard k (1 / Real.exp 1 + δ) B,
      ∀ (m : ℕ) (c : Parts m) (item : Fin k ↪ Fin m), (∀ i j, c (item i) = c (item j)) →
      ∀ (g : Objective m) (a : Fin k → ℝ) (b : Fin k → Fin m → ℝ)
        (Ω : Type) (P : TimedPolicy Ω m), Legal c P →
      ∀ (seed : Ω) (t : Fin m → ℝ), Function.Injective t →
        (∑ i, D.mass i * D.pay i (D.best i) *
          (if item (D.best i) ∈ timedOutput P m (unexposed item g a b (D.pay i)) seed t
            then 1 else 0)) < 1 / Real.exp 1 + δ := by
  obtain ⟨k,hk,h⟩ := hard_row δ hd
  refine ⟨k,hk,?_⟩
  intro B hB
  obtain ⟨D⟩ := h B hB
  exact ⟨D,fun _ c item hc g a b _ P hp seed t ht =>
    D.timed_bound c item hc _ (unexposed_local item g a b) P hp seed t ht⟩

end
end Secretary.Partition.Row
