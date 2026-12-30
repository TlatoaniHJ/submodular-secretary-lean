import Secretary.LayerCatch

/-! Cell masses of selected maxima and an envelope independent of all tickets. -/
open Finset SubmodularSecretary
namespace Secretary.Partition.Grid
open _root_.Secretary.Partition.Dyadic
noncomputable section
variable {m k n T : ℕ} {ρ B : ℝ} (G : Grid m k n) (D : Row.Hard k ρ B)

open scoped Classical

def cap (M : ℝ) (i : Fin m) (a : Fin n) :=
  if (G.label.symm a).1 = i then (G.r i : ℝ)⁻¹ * M else 0

theorem label_sum (f : Fin n → ℝ) :
    ∑ a, f a = ∑ i, ∑ u, ∑ a, f (G.item i u a) := by
  rw [← Equiv.sum_comp G.label f,Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type,item_eq]

theorem cap_total (M : ℝ) (i : Fin m) : total (G.cap M i) = k * M := by
  unfold total
  rw [G.label_sum]
  have h : (G.r i : ℝ) ≠ 0 := by exact_mod_cast (G.pos i).ne'
  simp [item_eq,cap,sum_ite_eq']
  field_simp

theorem cap_energy (M : ℝ) (i : Fin m) : energy (G.cap M i) = k * M^2 / G.r i := by
  unfold energy
  rw [G.label_sum]
  have h : (G.r i : ℝ) ≠ 0 := by exact_mod_cast (G.pos i).ne'
  simp [item_eq,cap,sum_ite_eq',ite_pow]
  field_simp

def profile (l : ℕ) (t : Fin n → ℝ) (x : G.Samples D) (S : Items n) (i : Fin m) (c : Fin l) :=
  average fun u => if t (G.top D x i u) ∈ cell c then G.score D x S i u else 0

variable {l : ℕ} (t : Fin n → ℝ) (x : G.Samples D) (S : Items n)

theorem profile_total (hl : 0 < l) (ht : ∀ a, 0 ≤ t a ∧ t a < 1) (i : Fin m) :
    total (G.profile D l t x S i) = average (G.score D x S i) := by
  unfold total profile
  rw [← average_sum]
  congr 1
  funext u
  obtain ⟨c,hc,hu⟩ := unique_cell hl (ht (G.top D x i u))
  rw [sum_eq_single c]
  · exact ite_eq_left hc
  · exact fun d _ hd => ite_eq_right fun h => hd (hu d h)
  · simp

theorem profile_bounds (i : Fin m) (c : Fin l)
    {M : ℝ} (hM : 0 ≤ M) (hm : ∀ a, D.peak a ≤ M) :
    0 ≤ G.profile D l t x S i c ∧ G.profile D l t x S i c ≤ histogram l (G.cap M i) t c := by
  have hn := inv_nonneg.mpr (Nat.cast_nonneg (G.r i) (α := ℝ))
  have hscore (u : Fin (G.r i)) : 0 ≤ G.score D x S i u ∧ G.score D x S i u ≤ M :=
    ⟨(D.caught_bounds _ _ _).1,(D.caught_bounds _ _ _).2.trans (hm _)⟩
  let f := fun a => if t a ∈ cell c then G.cap M i a else 0
  have hf (a : Fin n) : 0 ≤ f a := by
    unfold f cap
    split_ifs <;> first | exact le_rfl | exact mul_nonneg hn hM
  constructor
  · apply mul_nonneg hn
    apply sum_nonneg
    intro u _
    split
    · exact (hscore u).1
    · exact le_rfl
  change _ ≤ ∑ a, f a
  rw [G.label_sum]
  apply le_trans _ (single_le_sum (f := fun j => ∑ u, ∑ a, f (G.item j u a))
    (fun j _ => sum_nonneg fun u _ => sum_nonneg fun a _ => hf _) (mem_univ i))
  unfold profile average
  rw [mul_sum]
  apply sum_le_sum
  intro u _
  apply le_trans _ (single_le_sum (f := fun a => f (G.item i u a)) (fun a _ => hf _)
    (mem_univ (G.winner D x i u)))
  have he : G.cap M i (G.top D x i u) = (G.r i : ℝ)⁻¹ * M := by
    simp [cap,top,item_eq]
  change _ ≤ f (G.top D x i u)
  unfold f
  rw [he]
  split
  · exact mul_le_mul_of_nonneg_left (hscore u).2 hn
  · simp

end
end Secretary.Partition.Grid
