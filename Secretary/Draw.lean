import Secretary.StopMean
import SubmodularSecretary.Coverage

/-! A stop has one slot per nominee and pools the remaining slots
into the empty outcome. The state remembers every proposal, including
those rejected by the positive marginal test. -/
open Finset SubmodularSecretary
namespace Secretary.RankStop
noncomputable section
variable {n : ℕ} (f : Objective n)

structure State (n : ℕ) where
  bought : Items n
  seen : Items n

variable (s : State n) (P G : Items n) (ℓ : ℕ)

def Clean (P : Items n) := s.bought ⊆ s.seen ∧ s.seen ⊆ P ∧
  ∀ i ∈ s.seen, profit f s.bought i = 0

def advance (G : Items n) : Option (Fin n) → State n
  | none => s
  | some i => if i ∈ G then ⟨buy f s.bought i, insert i s.seen⟩ else s

theorem clean_advance (hf : Submodular f) (hs : Clean f s P)
    (hg : G ⊆ P) (u : Option (Fin n)) : Clean f (advance f s G u) P := by
  cases u with
  | none => exact hs
  | some i =>
    by_cases hi : i ∈ G
    · simp only [advance,hi,ite_true]
      obtain ⟨ha,hd,hz⟩ := hs
      have hm : s.bought ⊆ buy f s.bought i := by
        unfold buy
        split
        · exact subset_insert _ _
        · exact Subset.rfl
      refine ⟨?_,insert_subset (hg hi) hd,?_⟩
      · change buy f s.bought i ⊆ insert i s.seen
        unfold buy
        split
        · exact insert_subset_insert i ha
        · exact ha.trans (subset_insert _ _)
      · intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · change profit f (buy f s.bought j) j = 0
          unfold buy
          split
          · simp [profit]
          next h => exact max_eq_right (sub_nonpos.mpr (not_lt.mp h))
        · exact le_antisymm ((positive_marginal_antitone hf hm j).trans (hz j hj).le)
            (le_max_right _ _)
    · simpa [advance,hi] using hs

def draw (ℓ : ℕ) (G : Items n) : Option (Fin n) → ℝ
  | none => ((ℓ - G.card : ℕ) : ℝ) / ℓ
  | some i => if i ∈ G then 1 / (ℓ:ℝ) else 0

theorem draw_nonneg (u : Option (Fin n)) : 0 ≤ draw ℓ G u := by
  cases u with
  | none => unfold draw; positivity
  | some i => rw [draw]; split <;> positivity

theorem average (g : Option (Fin n) → ℝ) :
    ∑ u, draw ℓ G u * g u =
      ((∑ i ∈ G, g (some i)) + ((ℓ - G.card : ℕ) : ℝ) * g none) / ℓ := by
  rw [Fintype.sum_option]
  have h : ∑ i : Fin n, draw ℓ G (some i) * g (some i) =
      (∑ i ∈ G, g (some i)) / ℓ := by
    simp only [draw,ite_mul,zero_mul,← sum_filter,show univ.filter (fun i => i ∈ G) = G by ext; simp]
    rw [← mul_sum]
    ring
  rw [h,draw]
  ring

theorem draw_total (hl : 0 < ℓ) (hc : G.card ≤ ℓ) :
    ∑ u, draw ℓ G u = 1 := by
  have h := average G ℓ (fun _ => 1)
  simp [Nat.cast_sub hc] at h
  rw [Fintype.sum_option,h]
  have hp : 0 < (ℓ:ℝ) := by positivity
  exact div_self hp.ne'

theorem draw_value :
    ∑ u, draw ℓ G u * f (advance f s G u).bought = mean f s.bought ℓ G := by
  rw [average,mean,advance]
  congr 2
  exact sum_congr rfl fun i hi => by simp [advance,hi]

theorem draw_seen (hl : 0 < ℓ) (hc : G.card ≤ ℓ) (x : Fin n) :
    ∑ u, (if x ∈ (advance f s G u).seen then draw ℓ G u else 0) =
      proposed ℓ s.seen G x := by
  by_cases hx : x ∈ s.seen
  · have h (u) : x ∈ (advance f s G u).seen := by
      cases u with
      | none => exact hx
      | some i => rw [advance]; split <;> simp [hx]
    simp only [h,ite_true,draw_total G ℓ hl hc,proposed,hx]
  · have h (i : Fin n) : x ∈ (advance f s G (some i)).seen ↔ x = i ∧ x ∈ G := by
      rw [advance]
      split <;> simp [hx] <;> grind
    rw [Fintype.sum_option]
    have he : x ∉ (advance f s G none).seen := hx
    simp only [he,ite_false,h,ite_and,sum_ite_eq,mem_univ,ite_true,zero_add]
    by_cases hG : x ∈ G <;> simp [proposed,hx,draw,hG]

end
end Secretary.RankStop
