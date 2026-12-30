import Secretary.Retained
import Secretary.VirtualMean

/-! For each exterior label, test membership in the fixed scan in its
deleted run, forcing the label to be in the horizon sample. The result
is independent of that label's birth. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Master.Late
open Payments Payments.Track Calendar Arrival Residual Coupling Probe Virtual
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (O : List (Fin n)) (z : ℝ)
variable (t s : ℝ) (l : List ℝ)

def flag (x : Fin n) (D : Items n) : ℝ := if x ∈ D then 1 else 0

theorem flag_nonneg (x : Fin n) (D : Items n) : 0 ≤ flag x D := by
  unfold flag
  split <;> norm_num

theorem flag_sum (D : Items n) : (∑ i, flag i D) = (D.card : ℝ) := by
  unfold flag
  rw [sum_boole]
  simp

def logState (b : Fin n → ℝ) (w : Marks n l) :=
  Track.record M f (f O.toFinset) z O (run M f (visible b) l ∅ w)

def scan (b : Fin n → ℝ) (w : Marks n l) :=
  picked M (logState M f O z l b w) (visible b t)

def test (x : Fin n) (b : Fin n → ℝ) :=
  ∑ w : Marks n l, flag x (picked M (Track.record M f (f O.toFinset) z O
    (run M f (eraseAt x (visible b)) l ∅ w)) (insert x (visible b t)))

theorem test_update (x : Fin n) (b : Fin n → ℝ) (r : ℝ) :
    test M f O z t l x (Function.update b x r) = test M f O z t l x b := by
  have he : insert x (visible (Function.update b x r) t) = insert x (visible b t) := by
    ext i
    by_cases hi : i = x <;> simp [hi]
  simp only [test,deleted_birth,he]

theorem test_integrable (x : Fin n) : Integrable (test M f O z t l x) (birthLaw n) := by
  apply observable t l
  intro b c ht hl
  have he : ∀ v ∈ l, eraseAt x (visible b) v = eraseAt x (visible c) v := by
    intro v hv
    simp [eraseAt,hl v hv]
  simp only [test,ht,run_eq M f l he]

theorem early (hm : MonotoneObjective f) (hf : Submodular f)
    (ho : l.Pairwise (· ≤ ·)) (x : Fin n) (b : Fin n → ℝ) (hx : b x ≤ t) :
    test M f O z t l x b ≤ (∑ w, flag x (scan M f O z t l b w)) +
      ∑ w, flag x (logState M f O z l b w).B := by
  obtain ⟨π,hπ⟩ := couple M f x (visible b) l ∅ ho (visible_mono _)
    (fun _ _ => empty_subset _) M.empty
  let F := fun w => flag x (scan M f O z t l b w) + flag x (logState M f O z l b w).B
  rw [← sum_add_distrib,← Equiv.sum_comp π F]
  unfold test
  rw [insert_eq_of_mem ((mem_visible b t x).mpr hx)]
  apply sum_le_sum
  intro w _
  let D := run M f (eraseAt x (visible b)) l ∅ w
  let L := run M f (visible b) l ∅ (π w)
  let d := Track.record M f (f O.toFinset) z O D
  change flag x (picked M d (visible b t)) ≤ F (π w)
  unfold F
  by_cases h : x ∈ picked M d (visible b t)
  · have hi : M.indep (bought L) = true := by
      simpa only [L,empty_union] using feasible M f (visible b) l ∅ ho (visible_mono _)
        (fun _ _ => empty_subset _) M.empty (π w)
    have hz : x ∈ d.Z := (mem_inter.mp (mem_filter.mp h).1).1
    rcases divergence M f (f O.toFinset) z O L D x hm hf hi (hπ w) hz with he|he
    · have he' : scan M f O z t l b (π w) = picked M d (visible b t) :=
        congrArg (fun A => picked M (Track.record M f (f O.toFinset) z O A) (visible b t)) he
      rw [he']
      exact le_add_of_nonneg_right (flag_nonneg ..)
    · have he' : x ∈ (logState M f O z l b (π w)).B := he
      exact le_trans (by simp [flag,h,he'] :
        flag x (picked M d (visible b t)) ≤ flag x (logState M f O z l b (π w)).B)
        (le_add_of_nonneg_left (flag_nonneg ..))
  · rw [show flag x (picked M d (visible b t)) = 0 by simp [flag,h]]
    exact add_nonneg (flag_nonneg ..) (flag_nonneg ..)

end
end Secretary.Master.Late
