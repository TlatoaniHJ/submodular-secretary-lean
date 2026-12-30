import Secretary.RankStop
import SubmodularSecretary.Pricing

/-! The one-stop bound under a finite conditional law. The possible
histories need not be independent, and positions may be empty. -/
open Finset SubmodularSecretary
namespace Secretary.RankStop
noncomputable section
variable {n : ℕ} {Ω : Type} [Fintype Ω]
variable (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hs : ∑ ω, w ω = 1)
variable (ℓ : ℕ) (hl : 0 < ℓ)

def surv (d t : ℝ) := (1 - 1/(ℓ:ℝ))*d + (1-t)/ℓ

/-- The chance of already having been proposed or being proposed now.
Conditionally on a history the occupied positions are distinct. -/
def proposed (D G : Items n) (x : Fin n) :=
  if x ∈ D then (1:ℝ) else if x ∈ G then (1:ℝ)/ℓ else 0

include hw hl in
theorem survival (x : Fin n) (P D : Ω → Items n) (v : Ω → Fin n → ℝ)
    (hD : ∀ ω, D ω ⊆ P ω) {d t : ℝ}
    (ht : (∑ ω, if x ∈ P ω then w ω else 0) = t)
    (hd : (∑ ω, if x ∈ D ω then w ω else 0) ≤ 1 - d) :
    (∑ ω, w ω * proposed ℓ (D ω) (winners ℓ (P ω \ D ω) (v ω)) x) ≤ 1 - surv ℓ d t := by
  have hp : 0 < (ℓ : ℝ) := by positivity
  have h1 : 0 ≤ 1 - 1/(ℓ:ℝ) := sub_nonneg.mpr ((div_le_one hp).mpr (by exact_mod_cast hl))
  have hstep (ω : Ω) :
      w ω * proposed ℓ (D ω) (winners ℓ (P ω \ D ω) (v ω)) x ≤
      (1-1/(ℓ:ℝ)) * (if x ∈ D ω then w ω else 0) +
        (1/(ℓ:ℝ)) * (if x ∈ P ω then w ω else 0) := by
    by_cases h : x ∈ D ω
    · simp only [proposed,h,hD ω h,ite_true]
      exact le_of_eq (by ring)
    by_cases hg : x ∈ winners ℓ (P ω \ D ω) (v ω)
    · have hP := (mem_sdiff.mp (winners_subset _ _ _ hg)).1
      simp [proposed,h,hg,hP,mul_comm]
    · simp only [proposed,h,hg,ite_false,mul_zero,zero_add]
      exact mul_nonneg (by positivity) (by split; exact hw ω; rfl)
  refine (sum_le_sum (s := univ) (fun ω _ => hstep ω)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,ht]
  unfold surv
  exact (add_le_add (mul_le_mul_of_nonneg_left hd h1) (le_refl _)).trans (le_of_eq (by ring))

variable (f : Objective n) (C : Items n)
variable (A S : Ω → Items n) (first : Bool)

include hw hs hl in
/-- Expected value after one uniform choice from the first ℓ positions.
C is the born portion of the core. We condition on these labels and
on the current rank. No conditioning on outsider births is needed. -/
theorem one_stop (hn : Nonnegative f) (hf : Submodular f)
    (hfirst : first = true → ∀ ω, A ω = ∅)
    (hpool : ∀ ω, ∀ i ∈ C, 0 < profit f (A ω) i → i ∈ S ω)
    {d : ℝ} (hd : d ≤ 1)
    (hout : ∀ i, (∑ ω, if i ∈ A ω \ C then w ω else 0) ≤ 1 - d) :
    (1-1/(↑(max C.card ℓ) : ℝ)) * (∑ ω, w ω * f (A ω)) +
        d * f C / (max C.card ℓ : ℕ) ≤
      ∑ ω, w ω * mean f (A ω) ℓ (winners ℓ (S ω) (score f (A ω) first)) := by
  let m : ℝ := ↑(max C.card ℓ)
  have h0 := random_union_monotonicity_bound f hf C 0 (by
    intro B _
    simpa using hn B) w hw hs (fun ω => A ω \ C) (1-d) (sub_nonneg.mpr hd) hout
  have hU (ω : Ω) : C ∪ (A ω \ C) = C ∪ A ω := by ext; simp
  simp only [hU,sub_zero,one_mul,zero_add,sub_sub_cancel] at h0
  have ht := sum_le_sum (s := univ) (fun ω _ =>
    mul_le_mul_of_nonneg_left (mean_bound f (A ω) C ℓ hf hl (S ω) first
      (fun h => hfirst h ω) (hpool ω)) (hw ω))
  apply le_trans _ ht
  calc
    _ ≤ (1 - 1/m) * (∑ ω, w ω * f (A ω)) + (∑ ω, w ω * f (C ∪ A ω)) / m :=
      add_le_add le_rfl (div_le_div_of_nonneg_right h0 (Nat.cast_nonneg _))
    _ = _ := by
      rw [mul_sum,sum_div,← sum_add_distrib]
      refine sum_congr rfl ?_
      intro ω _
      unfold m
      ring

end
end Secretary.RankStop
