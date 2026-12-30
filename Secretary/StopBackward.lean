import Secretary.StopChange

/-! A finite recursion for both expected guarantees. Process the
schedule in reverse, retaining a binomial number of the later slots
at each earlier stop. The budget k stays fixed. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n : ℕ} (f : Objective n)
open Residual (birthLaw unitBirth)
open Calendar (visible visible_mono)

variable (k : ℕ) (A : Opening)

def thinPair (p : ℝ) (m : ℕ) (g : ℕ → ℝ × ℝ) :=
  (binomial p m (fun j => (g j).1), binomial p m (fun j => (g j).2))

def backward : List Stop → ℝ → ℕ → ℝ × ℝ
  | [], _, _ => (1,0)
  | e :: l, t, m => thinPair (e.time/t) m (fun j =>
      if l.isEmpty then A e j else stepPair k e j (backward l e.time j))

theorem moments_split (l : List Stop) {v t : ℝ} (m : ℕ)
    (hv : 0 < v) (ht : v ≤ t) (hl : ∀ e ∈ l, e.time ≤ v) :
    moments k A l t m = thinPair (v/t) m (moments k A l v) :=
  Prod.ext (curve_split l _ (position_depends k A l Prod.fst) m hv ht hl)
    (curve_split l _ (position_depends k A l Prod.snd) m hv ht hl)

theorem backward_eq (l : List Stop) (t : ℝ) (m : ℕ)
    (hl : Chronological l.reverse) (ht : ∀ e ∈ l, 0 < e.time ∧ e.time ≤ t) :
    backward k A l t m = moments k A l.reverse t m := by
  induction l generalizing t m with
  | nil => exact (moments_nil k A t m).symm
  | cons e l ih =>
    obtain ⟨hv,he⟩ := ht e (List.mem_cons_self ..)
    rw [List.reverse_cons] at hl ⊢
    obtain ⟨hl',_,hh⟩ := List.pairwise_append.mp hl
    have hs (b) (hb : b ∈ l.reverse) := hh b hb e (List.mem_singleton_self _)
    have ht' (b) (hb : b ∈ l.reverse ++ [e]) : b.time ≤ e.time := by
      rcases List.mem_append.mp hb with h|h
      · exact hs b h
      · rw [List.mem_singleton.mp h]
    rw [backward,moments_split k A _ m hv he ht']
    apply congrArg (thinPair (e.time/t) m)
    funext j
    cases l with
    | nil => exact (moments_first k A e hv j).symm
    | cons a l =>
      simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false]
      rw [ih _ _ hl' (fun b hb => ⟨(ht b (List.mem_cons_of_mem _ hb)).1,
        hs b (List.mem_reverse.mpr hb)⟩)]
      exact (moments_next k A _ _ (by simp) hv j).symm

theorem terminal (l : List Stop) (hl : Chronological l) (ht : ∀ e ∈ l, 0 < e.time) :
    (backward k A l.reverse 1 k).2 = countMean l k (fun c => (positions k A c l).2) := by
  have h := backward_eq k A l.reverse 1 k (by simpa using hl)
    (fun e he => ⟨ht e (List.mem_reverse.mp he),e.hi⟩)
  rw [List.reverse_reverse] at h
  rw [h]
  exact curve_one l _ (position_depends k A l Prod.snd) k

theorem terminal_plain (l : List Stop) (hl : Chronological l) (ht : ∀ e ∈ l, 0 < e.time) :
    (backward k (plain k) l.reverse 1 k).2 = scheduleScalar l k := by
  simp only [terminal k (plain k) l hl ht,positions_plain,scheduleScalar]

theorem terminal_special (l : List Stop) (hl : Chronological l) (ht : ∀ e ∈ l, 0 < e.time)
    (u a v : ℕ) :
    (backward k (special k u a v) l.reverse 1 k).2 = scheduleRate l k u a v := by
  simp only [terminal k (special k u a v) l hl ht,positions_special,scheduleRate]

end
end Secretary.RankStop
