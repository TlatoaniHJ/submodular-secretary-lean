import Secretary.RingRaceTime

/-! After the freeze the visible set can only shrink. A successful
late refresh deletes its winner. The clocks of all remaining visible
items agree with their clocks at the beginning of the race. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open SubmodularSecretary
open scoped Classical ENNReal
variable {n : ℕ}
open Finset
variable (M : Constraint n) (f : Objective n)

variable (q : State n) (e : Fin n) (u v : Fin n → ℝ) (t : ℝ)

def raceLoop : List (Fin n) → ℝ → Items n → Items n
  | [], _, V => V
  | j::l, w, V =>
    let G := choices M f V q
    let r := raceTime G w (u j)
    if G.Nonempty ∧ w < r ∧ r < t then
      raceLoop l r (V.erase (racePick G e (v j)))
    else V

theorem raceLoop_subset (l : List (Fin n)) (w : ℝ) (V : Items n) :
    raceLoop M f q e u v t l w V ⊆ V := by
  induction l generalizing w V with
  | nil => exact Finset.Subset.rfl
  | cons j l ih =>
    rw [raceLoop]
    split
    · exact (ih _ _).trans (Finset.erase_subset _ _)
    · exact Finset.Subset.rfl

theorem choices_sub (V : Items n) (hq : q.1 ⊆ V) :
    choices M f V q ⊆ V \ q.1 := nominees_unbought M hq Finset.Subset.rfl _

theorem hide_winner (S : Items n) (b : Fin n → ℝ) (i : Fin n)
    {r : ℝ} (hr : freeze < r) :
    General.visible S (Function.update b i r) freeze =
      (General.visible S b freeze).erase i := by
  ext j
  by_cases h : j = i
  · simp [General.visible,h,horizon,hr.not_ge]
  · simp [General.visible,h]

def waitRow (m : Data n) := fun j => m.coins.2.1 (e,.inl j)
def winnerRow (m : Data n) := fun j => m.coins.2.2 (e,.inl j)

variable {M f} {m : Data n} {S out : Items n}

theorem late_raceLoop (h : Sound M f m S out) (l : List (Fin n)) (b : Fin n → ℝ)
    {w : ℝ} (hw : freeze ≤ w) (hv : m.purchases ⊆ General.visible S b freeze) :
    let a := reply f m S out e
    let r := ((General.late m S e t a l w b).run M (insert e S)).1
    let V := raceLoop M (zeroed f) (m.purchases,m.positive) e (waitRow e m)
      (winnerRow e m) t l w (General.visible S b freeze)
    General.visible S r freeze = V ∧ ∀ i ∈ V, r i = b i := by
  induction l generalizing w b with
  | nil => exact ⟨rfl,fun _ _ => rfl⟩
  | cons j l ih =>
    let V := General.visible S b freeze
    let G := choices M (zeroed f) V (m.purchases,m.positive)
    let x := racePick G e (winnerRow e m j)
    let r := raceTime G w (waitRow e m j)
    dsimp only
    rw [General.late,Test.run_bind,raceLoop]
    dsimp only
    rw [scan_choices h e hv (Finset.filter_subset _ _)]
    by_cases hg : G.Nonempty ∧ w < r ∧ r < t
    · erw [ite_eq_left hg,ite_eq_left hg]
      have hd := hide_winner S b x (hw.trans_lt hg.2.1)
      have hx : x ∉ m.purchases := (Finset.mem_sdiff.mp
        (choices_sub M (zeroed f) (m.purchases,m.positive) V hv (racePick_mem hg.1 e _))).2
      have hb : m.purchases ⊆ General.visible S (Function.update b x r) freeze := by
        rw [hd]
        exact Finset.subset_erase.mpr ⟨hv,hx⟩
      have hr := ih (Function.update b x r) (hw.trans hg.2.1.le) hb
      dsimp only at hr
      rw [hd] at hr
      refine ⟨hr.1,fun i hi => (hr.2 i hi).trans ?_⟩
      have hi' := raceLoop_subset M (zeroed f) (m.purchases,m.positive) e (waitRow e m)
        (winnerRow e m) t l r (V.erase x) hi
      exact Function.update_of_ne (Finset.mem_erase.mp hi').1 _ _
    · erw [ite_eq_right hg,ite_eq_right hg]
      exact ⟨rfl,fun _ _ => rfl⟩

def toFreeze (M : Constraint n) (f : Objective n) (m : Data n) (S : Items n) (e : Fin n) :=
  if m.previous < freeze then
    Master.History.batch m.birth (choices M (zeroed f) S (m.purchases,m.positive))
      m.previous freeze (earlyRow m e)
  else m.birth

theorem beforeTests_late (h : Sound M f m S out) (ht : freeze < t)
    (hv : m.purchases ⊆ General.visible S m.birth freeze) :
    let b := toFreeze M f m S e
    let a := beforeTests M m S e t (reply f m S out e)
    let V := raceLoop M (zeroed f) (m.purchases,m.positive) e (waitRow e m)
      (winnerRow e m) t (List.finRange n) (max m.previous freeze) (General.visible S b freeze)
    General.visible S a freeze = V ∧ ∀ i ∈ V, a i = b i := by
  let G := ((Arrival.nominees m.purchases S (reply f m S out e)).run M (insert e S)).1
  have he : early m e t G = toFreeze M f m S e := by
    unfold toFreeze
    split
    next hs =>
      unfold G
      rw [counted_batch t h e hs,horizon,min_eq_right ht.le]
    next hs => ext i; simp [early,hs]
  have hb : m.purchases ⊆ General.visible S (early m e t G) freeze := by
    intro i hi
    obtain ⟨hs,hb⟩ := Finset.mem_filter.mp (hv hi)
    have hg : i ∉ G := fun hg => (Finset.mem_sdiff.mp
      (nominees_unbought M (h.subset.trans (Finset.subset_insert e _))
        (Finset.subset_insert e S) (reply f m S out e) hg)).2 hi
    exact Finset.mem_filter.mpr ⟨hs,by simpa only [early,hg,and_false,false_and,ite_false] using hb⟩
  simp only [beforeTests,refreshed,Test.run_bind,ite_eq_left ht,← he]
  exact late_raceLoop e t h _ _ (le_max_right _ _) hb

end
end Secretary.General.Forecast.Rings
