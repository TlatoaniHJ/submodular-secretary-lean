import Secretary.BudgetMiddle
import Secretary.Mixing

/-! Control both components of the opening-refined calendar, including
birth counts of zero. No normalization by the birth count is used. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)


open Set (Icc)

theorem hyp_mass {a c : ℕ} (ha : a ≤ k) :
    ∑ h ∈ range (c+1), a.choose h * (k-a).choose (c-h) = k.choose c := by
  have h := Nat.add_choose_eq a (k-a) c
  rw [Nat.add_sub_of_le ha,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  exact h.symm

theorem hyp_bounds {a c : ℕ} (ha : a ≤ k) (g : ℕ → ℝ)
    (hg : ∀ i, g i ∈ Icc (0:ℝ) 1) : hyp k a c g ∈ Icc (0:ℝ) 1 := by
  unfold hyp
  refine ⟨div_nonneg (sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hg i).1)
    (Nat.cast_nonneg _),?_⟩
  by_cases hc : c ≤ k
  · rw [div_le_one (by exact_mod_cast Nat.choose_pos hc : (0:ℝ) < k.choose c)]
    apply (sum_le_sum (s := range (c+1)) (fun i _ => mul_le_of_le_one_right
      (Nat.cast_nonneg (α := ℝ) (a.choose i * (k-a).choose (c-i))) (hg i).2)).trans
    rw [← Nat.cast_sum,hyp_mass ha]
  · simp [Nat.choose_eq_zero_of_lt (not_le.mp hc)]

theorem binomial_bounds {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (v : ℕ) (g : ℕ → ℝ)
    (hg : ∀ i, g i ∈ Icc (0:ℝ) 1) : binomial t v g ∈ Icc (0:ℝ) 1 := by
  induction v generalizing g with
  | zero => simpa [binomial] using hg 0
  | succ v ih =>
    rw [binomial_succ]
    have h := ih g hg
    have h' := ih (fun i => g (i+1)) (fun i => hg (i+1))
    have hp := sub_nonneg.mpr ht.2
    exact ⟨add_nonneg (mul_nonneg hp h.1) (mul_nonneg ht.1 h'.1),
      (add_le_add (mul_le_of_le_one_right hp h.2)
        (mul_le_of_le_one_right ht.1 h'.2)).trans (by linarith)⟩

def controlled (k : ℕ) (A : Opening) : Prop :=
  ∀ e m, m ≤ k → (A e m).1 ∈ Icc (0:ℝ) 1 ∧ (A e m).2 ∈ Icc (0:ℝ) 1

theorem special_controlled {u a : ℕ} (ha : a ≤ k) (hu : 1 ≤ u) (v : ℕ) :
    controlled k (special k u a v) := by
  intro e m _
  constructor
  · apply hyp_bounds ha
    intro h
    unfold guardAt
    split
    · exact ⟨zero_le_one,le_rfl⟩
    exact remain_bounds _ ⟨zero_le_one,le_rfl⟩
  · have hh : hyp k a m (fun h => binomial e.time v (taken e h)) ∈ Icc (0:ℝ) 1 := by
      apply hyp_bounds ha
      intro h
      apply binomial_bounds ⟨e.lo,e.hi⟩
      intro b
      unfold taken
      refine ⟨by positivity,(div_le_one (by exact_mod_cast e.pos)).mpr ?_⟩
      exact_mod_cast min_le_left _ _
    exact ⟨div_nonneg hh.1 (Nat.cast_nonneg _),
      (div_le_one (by exact_mod_cast hu : (0:ℝ) < u)).mpr
        (hh.2.trans (by exact_mod_cast hu))⟩

variable {A : Opening}

theorem positions_bounds (h : controlled k A) (g : ℝ → ℕ) (hg : ∀ t, g t ≤ k)
    (l : List Stop) :
    (positions k A g l).1 ∈ Icc (0:ℝ) 1 ∧ (positions k A g l).2 ∈ Icc (0:ℝ) 1 := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨⟨zero_le_one,le_rfl⟩,le_rfl,zero_le_one⟩
  | append_singleton l e ih =>
    by_cases he : l = []
    · subst l
      exact h e _ (hg e.time)
    rw [positions_snoc _ _ _ _ _ he]
    refine ⟨remain_bounds _ ih.1,update_bounds _ _ ih.1 ih.2 ⟨by positivity,?_⟩⟩
    by_cases hk : k = 0
    · simp [hk]
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast hg e.time)

theorem moments_bounds (h : controlled k A) (l : List Stop) (t : ℝ)
    {c : ℕ} (hc : c ≤ k) :
    (moments k A l t c).1 ∈ Icc (0:ℝ) 1 ∧ (moments k A l t c).2 ∈ Icc (0:ℝ) 1 := by
  have hp (b : Fin c → ℝ) := positions_bounds h (counts t b) (fun _ =>
    ((card_le_univ _).trans_eq (Fintype.card_fin _)).trans hc) l
  have hb (F : ℝ × ℝ → ℝ)
      (hF : ∀ b : Fin c → ℝ, F (positions k A (counts t b) l) ∈ Icc (0:ℝ) 1) :
      curve (fun g => F (positions k A g l)) t c ∈ Icc (0:ℝ) 1 := by
    have hi := curve_integrable l _ (position_depends k A l F) t c
    exact ⟨integral_nonneg (fun b => (hF b).1), by
      simpa [curve] using integral_mono hi (integrable_const (1:ℝ)) (fun b => (hF b).2)⟩
  exact ⟨hb Prod.fst (fun b => (hp b).1),hb Prod.snd (fun b => (hp b).2)⟩

theorem refined_terminal (l : List Stop) (k u a v : ℕ) :
    (moments k (special k u a v) l 1 k).2 = scheduleRate l k u a v := by
  simp only [moments,positions_special,scheduleRate]
  exact curve_one l _ (fun c d he => congrFun (congrFun (congrFun
    (refined_depends l k c d he) u) a) v) k


end
end Secretary.RankStop
