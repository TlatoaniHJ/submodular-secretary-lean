import Secretary.RankDrift

/-! Bound the rate of all high purchases at the sampling horizon.
The two choices of D will be integrated on either side of the breakpoint. -/
open Finset MeasureTheory ProbabilityTheory SubmodularSecretary
namespace Secretary.Master.Probe
open Calendar Payments Residual Coupling Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)
variable (O : List (Fin n)) (z : ℝ)

def owners := ownerSet f (f O.toFinset) z O ∅

def surplus (t : ℝ) := ∫ b, (extra M f O z (visible b t) : ℝ) ∂birthLaw n

def loss (D : Items n) (t : ℝ) :=
  ∫ s in cutoff..t, mean M f (damage M f (f O.toFinset) z D) t s

theorem terminal (D : Items n) (ho : Optimal M f O) (t : ℝ) :
    mean M f (lift (sample M f (f O.toFinset) z D)) t t ≤
      K M f univ (f O.toFinset) z t := by
  let H := lift (sample M f (f O.toFinset) z D)
  let G : Probe n := fun A U _ =>
    ((roster M f A U ∩ high A U univ f (f O.toFinset) z).card : ℝ)
  change mean M f H t t ≤ mean M f G t t
  apply mean_read_le
  intro l ho' hl
  apply integral_mono (integrable_avg M f H t t l) (integrable_avg M f G t t l)
  intro b
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro w _
  obtain ⟨ha,hi⟩ := state M f l t b w ho' hl
  let A := bought (run M f (visible b) l ∅ w)
  let U := visible b t
  apply Nat.cast_le.mpr
  apply (sampled_le M f O A U D z ho ha hi).trans
  apply card_le_card
  intro i h
  obtain ⟨hr,hg⟩ := mem_filter.mp h
  have hs := (chosen M f A U ha hi
    (show ring (roster M f A U) i = some i by simp [ring,hr])).1
  exact mem_inter.mpr ⟨hr,mem_filter.mpr ⟨hs,mem_univ _,hg⟩⟩

theorem horizon (hn : 0 < n) (hm : MonotoneObjective f) (hf : Submodular f)
    (hi : M.indep O.toFinset = true) (ho : Optimal M f O)
    (t : ℝ) (ht : t ∈ Set.Icc cutoff 1) :
    cutoff * (t * (owners f O z).card + surplus M f O z t) ≤
        t * K M f univ (f O.toFinset) z t + loss M f O z (population M f O z) t ∧
    cutoff * (t * (owners f O z).card) ≤
        t * K M f univ (f O.toFinset) z t + loss M f O z (owners f O z) t := by
  have ht' : t ∈ Set.Icc (0:ℝ) 1 := ⟨cutoff_bounds.1.le.trans ht.1,ht.2⟩
  have h (D : Items n) := (integrated M f (f O.toFinset) z D hn hm hf t ht).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (terminal M f O z D ho t) ht'.1) _)
  obtain ⟨hP,hX⟩ := initial_mean M f O z t hm hf hi ht'
  constructor
  · have he := h (population M f O z)
    rw [hX] at he
    exact he
  · have he := h (ownerSet f (f O.toFinset) z O ∅)
    rw [hP] at he
    exact he

end
end Secretary.Master.Probe
