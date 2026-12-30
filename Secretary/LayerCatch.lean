import Secretary.LayerSample

/-! Expected weight of selected maxima in a layer. A row outside the target
tables can be resampled with all other tickets and clock times fixed. -/
open Finset SubmodularSecretary
namespace Secretary.Partition.Grid
open _root_.Secretary.Partition.Dyadic
noncomputable section
variable {m k n T : ℕ} {ρ B : ℝ} (G : Grid m k n) (D : Row.Hard k ρ B)

variable (A : Kernel m) {Ω : Type} (P : TimedPolicy Ω n) (s : Ω) (t : Fin n → ℝ)

def out (x : G.Samples D) (y : G.Tables T) := timedOutput P n (G.objective D A x y) s t

def score (x : G.Samples D) (S : Items n) (i : Fin m) (u : Fin (G.r i)) :=
  D.caught (G.item i u) (x i u) S

theorem resample (i : Fin m) (u : Fin (G.r i)) (f : G.Samples D → ℝ) :
    (G.rows D).mean f = (G.rows D).mean (fun x =>
      D.law.mean fun a => f (G.replaceRow D x i u a)) := by
  unfold rows
  conv_lhs => rw [Prior.resample _ i]
  conv_rhs => rw [Prior.resample _ i]
  congr 1
  funext x
  unfold Prior.iid
  conv_lhs => rw [Prior.resample _ u]
  simp only [replaceRow,Function.update_self,Function.update_idem]

theorem score_bound (ha : forward A) (hp : Legal G.part P) (ht : Function.Injective t)
    (y : G.Tables T) (i : Fin m) (u : Fin (G.r i)) (hu : u ∉ G.exposed y i) :
    (G.rows D).mean (fun x => G.score D x (G.out D A P s t x y) i u) ≤ ρ := by
  rw [G.resample D i u]
  apply Prior.upper
  intro x
  simp only [score,replace_self]
  exact (D.local_bound G.part (G.item i u) (by intros; simp)
    (fun a => G.objective D A (G.replaceRow D x i u a) y)
    (G.objective_local D ha x y i u hu) P hp s t ht).le

theorem row_mean (i : Fin m) (f : (Fin (G.r i) → D.Ticket) → ℝ) :
    (G.rows D).mean (fun x => f (x i)) = (D.law.iid (G.r i)).mean f := by
  unfold rows
  rw [Prior.resample _ i]
  simp only [Function.update_self,Prior.const]

theorem layer_score (ha : forward A) (hp : Legal G.part P) (ht : Function.Injective t)
    (y : G.Tables T) (i : Fin m) (hr : 0 ≤ ρ) {τ : ℝ}
    (hτ : ((G.exposed y i).card : ℝ) ≤ G.r i * τ) :
    (G.rows D).mean (fun x => average (G.score D x (G.out D A P s t x y) i)) ≤ ρ + τ := by
  have hi (u : Fin (G.r i)) :
      (G.rows D).mean (fun x => G.score D x (G.out D A P s t x y) i u) ≤
        ρ + if u ∈ G.exposed y i then 1 else 0 := by
    split
    · apply le_trans ((G.rows D).mono (fun x => (D.caught_bounds (G.item i u) (x i u)
        (G.out D A P s t x y)).2))
      rw [G.row_mean D i (fun z => D.peak (z u)),Prior.coordinate D.law u D.peak,D.expectation]
      exact le_add_of_nonneg_left hr
    · rw [add_zero]
      exact G.score_bound D A P s t ha hp ht y i u ‹_›
  unfold average
  rw [Prior.scale,Prior.exchange]
  have hpos : (0:ℝ) < G.r i := by exact_mod_cast G.pos i
  rw [inv_mul_le_iff₀ hpos]
  apply le_trans (sum_le_sum (s := univ) fun u _ => hi u)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← sum_filter,filter_mem_eq_inter,univ_inter,mul_one,mul_add]
  exact add_le_add_right hτ _

end
end Secretary.Partition.Grid
