import Secretary.LayerEnvelope
import Secretary.LayerValue

/-! Mass in an earlier cell has certainly arrived by a given source time.
Thus the cell damage is bounded by actual losses to previously caught targets. -/
open Finset SubmodularSecretary
namespace Secretary.Partition.Grid
open _root_.Secretary.Partition.Dyadic
noncomputable section
variable {m k n T : ℕ} {ρ B : ℝ} (G : Grid m k n) (D : Row.Hard k ρ B)

open scoped Classical

variable {l : ℕ} (t : Fin n → ℝ) (x : G.Samples D) (S : Items n)

def before (i : Fin m) (s : ℝ) := average fun u =>
  if t (G.top D x i u) < s then G.score D x S i u else 0

def leftOver (i : Fin m) (s : ℝ) := average fun u =>
  if t (G.top D x i u) < s ∧ G.top D x i u ∈ S then 0 else D.peak (x i u)

theorem before_le (hl : 0 < l) (ht : ∀ a, 0 ≤ t a ∧ t a < 1)
    (i : Fin m) (c : Fin l) {s : ℝ} (hc : s ∈ cell c) :
    (∑ d, if d < c then G.profile D l t x S i d else 0) ≤ G.before D t x S i s := by
  rw [← sum_filter]
  unfold profile before average
  rw [← mul_sum,sum_comm]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  apply sum_le_sum
  intro u _
  obtain ⟨b,hb,hu⟩ := unique_cell hl (ht (G.top D x i u))
  have hn : 0 ≤ G.score D x S i u := (D.caught_bounds _ _ _).1
  by_cases h : b < c
  · rw [sum_eq_single_of_mem b (mem_filter.mpr ⟨mem_univ _,h⟩)]
    · rw [ite_eq_left hb,ite_eq_left (ordered_cells h hb hc)]
    · exact fun d _ hd => ite_eq_right (fun h => hd (hu d h))
  · have he (d : Fin l) (hd : d ∈ univ.filter (fun d => d < c)) :
        (if t (G.top D x i u) ∈ cell d then G.score D x S i u else 0) = 0 := by
      apply ite_eq_right
      intro hmem
      exact h ((hu d hmem) ▸ (mem_filter.mp hd).2)
    rw [sum_eq_zero he]
    split
    · exact hn
    · exact le_rfl

theorem damage_le (hl : 0 < l) (ht : ∀ a, 0 ≤ t a ∧ t a < 1) (i j : Fin m) :
    damage (G.profile D l t x S i) (G.profile D l t x S j) ≤
      average fun u => G.score D x S i u * G.before D t x S j (t (G.top D x i u)) := by
  unfold damage
  simp only [← mul_ite_zero,← mul_sum]
  let g := fun c : Fin l => ∑ d, if d < c then G.profile D l t x S j d else 0
  change (∑ c, G.profile D l t x S i c * g c) ≤ _
  unfold profile average
  simp only [mul_assoc,sum_mul,← mul_sum]
  rw [sum_comm]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  apply sum_le_sum
  intro u _
  obtain ⟨b,hb,hu⟩ := unique_cell hl (ht (G.top D x i u))
  rw [sum_eq_single b]
  · rw [ite_eq_left hb]
    exact mul_le_mul_of_nonneg_left (G.before_le D t x S hl ht j b hb) (D.caught_bounds _ _ _).1
  · intro d _ hd
    rw [ite_eq_right (show t (G.top D x i u) ∉ cell d from fun h => hd (hu d h)),zero_mul]
  · simp

theorem leftOver_eq (i : Fin m) (s : ℝ) :
    G.leftOver D t x S i s = average (fun u => D.peak (x i u)) - G.before D t x S i s := by
  unfold leftOver before
  rw [← average_sub]
  congr 1
  funext u
  by_cases h : t (G.top D x i u) < s
  · simp only [h,true_and,ite_true]
    simp only [score,Row.Hard.caught,top,winner]
    by_cases hu : G.item i u (D.best (x i u)) ∈ S <;> simp [hu]
  · simp [h]

theorem leftOver_bounds (i : Fin m) (s : ℝ) : 0 ≤ G.leftOver D t x S i s ∧
    G.leftOver D t x S i s ≤ average (fun u => D.peak (x i u)) := by
  constructor
  · apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    apply sum_nonneg
    intro u _
    split
    · exact le_rfl
    · exact (D.positive _).le
  · apply average_le
    intro u
    split
    · exact (D.positive _).le
    · exact le_rfl

end
end Secretary.Partition.Grid
/-! A source part can contribute at most one label. The gap in the row law
bounds the contribution of any selection other than its maximum. -/
open Finset SubmodularSecretary
namespace Secretary.Partition.Grid
open _root_.Secretary.Partition.Dyadic
noncomputable section
variable {m k n T : ℕ} {ρ B : ℝ} (G : Grid m k n) (D : Row.Hard k ρ B)

variable (t : Fin n → ℝ) (x : G.Samples D) (S : Items n)

def sales (i j : Fin m) (u : Fin (G.r i)) :=
  ∑ a, if G.item i u a ∈ S then D.pay (x i u) a *
    G.leftOver D t x S j (t (G.item i u a)) else 0

theorem sales_le (hs : Feasible G.part S) (hB : 0 ≤ 1/B)
    (i j : Fin m) (u : Fin (G.r i)) :
    G.sales D t x S i j u ≤ G.score D x S i u * G.leftOver D t x S j (t (G.top D x i u)) +
      (1/B * D.peak (x i u)) * G.peaks D x j := by
  have hp : 0 ≤ G.peaks D x j := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (sum_nonneg fun _ _ => (D.positive _).le)
  have he := mul_nonneg (mul_nonneg hB (show 0 ≤ D.peak (x i u) from (D.positive _).le)) hp
  have hm := mul_nonneg (show 0 ≤ G.score D x S i u from (D.caught_bounds _ _ _).1)
    (G.leftOver_bounds D t x S j (t (G.top D x i u))).1
  unfold sales
  by_cases h : ∃ a, G.item i u a ∈ S
  · obtain ⟨a,ha⟩ := h
    rw [sum_eq_single a]
    · rw [ite_eq_left ha]
      by_cases hb : a = D.best (x i u)
      · subst a
        rw [score,Row.Hard.caught,ite_eq_left ha]
        exact le_add_of_nonneg_right he
      apply le_add_of_nonneg_of_le hm
      exact mul_le_mul (D.gap _ _ hb) (G.leftOver_bounds D t x S j _).2
        (G.leftOver_bounds D t x S j _).1 (mul_nonneg hB (D.positive _).le)
    · intro b _ hb
      apply ite_eq_right
      intro hc
      exact hb ((G.item i u).injective (hs hc ha (by simp)))
    · simp
  · push Not at h
    simp only [h,ite_false,sum_const_zero]
    exact add_nonneg hm he

theorem peak_bounds {M : ℝ} (hM : ∀ a, D.peak a ≤ M) (i : Fin m) :
    0 ≤ G.peaks D x i ∧ G.peaks D x i ≤ M := by
  refine ⟨mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (sum_nonneg fun _ _ => (D.positive _).le),?_⟩
  exact (average_le (g := fun _ => M) (fun u => hM (x i u))).trans_eq (average_const (G.pos i) M)

theorem avg_add {r : ℕ} (f g : Fin r → ℝ) :
    average (fun i => f i + g i) = average f + average g := by
  simp [average,sum_add_distrib,mul_add]

theorem avg_right {r : ℕ} (f : Fin r → ℝ) (c : ℝ) :
    average (fun i => f i * c) = average f * c := by
  simp only [average,← sum_mul,mul_assoc]

theorem avg_left {r : ℕ} (c : ℝ) (f : Fin r → ℝ) :
    average (fun i => c * f i) = c * average f := by
  simp only [mul_comm c,avg_right]

theorem sales_average {l : ℕ} (hl : 0 < l) (ht : ∀ a, 0 ≤ t a ∧ t a < 1)
    (hs : Feasible G.part S) (hB : 0 ≤ 1/B) {M : ℝ} (hM : ∀ a, D.peak a ≤ M)
    (i j : Fin m) :
    average (G.sales D t x S i j) ≤
      gain (G.profile D l t x S i) (G.profile D l t x S j) +
      M * |G.peaks D x j - 1| + (1/B) * (G.peaks D x i * G.peaks D x j) := by
  apply le_trans (average_le (G.sales_le D t x S hs hB i j))
  have he (r : ℝ) : G.leftOver D t x S j r =
      G.peaks D x j - G.before D t x S j r := G.leftOver_eq D t x S j r
  simp only [avg_add,he,mul_sub,average_sub,avg_right,avg_left]
  have hn : 0 ≤ average (G.score D x S i) :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (sum_nonneg fun _ _ => (D.caught_bounds _ _ _).1)
  have hu : average (G.score D x S i) ≤ M :=
    (average_le (g := fun u => D.peak (x i u)) (fun u =>
      (D.caught_bounds (G.item i u) (x i u) S).2)).trans (G.peak_bounds D x hM i).2
  have hh := mul_le_mul_of_nonneg_left (le_abs_self (G.peaks D x j - 1)) hn
  have hm := mul_le_mul_of_nonneg_right hu (abs_nonneg (G.peaks D x j - 1))
  have hd := G.damage_le D t x S hl ht i j
  rw [gain,G.profile_total D t x S hl ht i]
  apply add_le_add
  · linarith only [hh,hm,hd]
  · rw [mul_assoc]
    exact le_rfl

end
end Secretary.Partition.Grid
