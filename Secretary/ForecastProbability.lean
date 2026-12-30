import Secretary.General

/-! Closed form for the visible ring probability in the two phases. -/
namespace Secretary.General.Forecast
noncomputable section

def switchTime : ℝ := 17/20

def earlyProb (s : ℝ) := (s - start^2 / s) / 2
def lateProb (s : ℝ) := freeze - (freeze + start^2 / freeze) / 2 *
  Real.exp (-(s-freeze) / freeze)

def prob (s : ℝ) := if s ≤ freeze then earlyProb s else lateProb s

theorem start_lt : 0 < start ∧ start < freeze ∧ freeze < switchTime ∧ switchTime < 1 := by
  norm_num [start,freeze,switchTime]

theorem switch_join : earlyProb freeze = lateProb freeze := by
  norm_num [earlyProb,lateProb,start,freeze]

theorem early_increasing : StrictMonoOn earlyProb (Set.Ici start) := by
  intro a ha b _ hab
  have h := div_le_div_of_nonneg_left (sq_nonneg start)
    (start_lt.1.trans_le (show start ≤ a from ha)) hab.le
  unfold earlyProb
  linarith

theorem late_increasing : StrictMono lateProb := by
  intro a b hab
  have hfr := start_lt.1.trans start_lt.2.1
  have h := Real.exp_strictMono (div_lt_div_of_pos_right
    (show -(b-freeze) < -(a-freeze) by linarith) hfr)
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left h
    (show 0 < (freeze + start^2 / freeze) / 2 by positivity)) _

theorem prob_increasing : StrictMonoOn prob (Set.Ici start) := by
  intro a ha b hb hab
  unfold prob
  split_ifs with h h'
  · exact early_increasing ha hb hab
  · rw [not_le] at h'
    have he := early_increasing.monotoneOn ha (show freeze ∈ Set.Ici start from start_lt.2.1.le) h
    exact (he.trans_eq switch_join).trans_lt (late_increasing h')
  · linarith
  · exact late_increasing hab

theorem prob_start : prob start = 0 := by
  norm_num [prob,earlyProb,start,freeze]

theorem prob_range {s : ℝ} (hs : start < s) : 0 < prob s ∧ prob s < 1 := by
  have hfr := start_lt.1.trans start_lt.2.1
  refine ⟨prob_start ▸ prob_increasing (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs.le) hs,?_⟩
  have hu : lateProb s < 1 := by
    apply lt_trans _ (start_lt.2.2.1.trans start_lt.2.2.2)
    unfold lateProb
    exact sub_lt_self _ (by positivity)
  by_cases h : s ≤ freeze
  · have h₁ := prob_increasing.monotoneOn (Set.mem_Ici.mpr hs.le)
      (Set.mem_Ici.mpr start_lt.2.1.le) h
    have hh : prob freeze < 1 := by norm_num [prob,earlyProb,start,freeze]
    exact h₁.trans_lt hh
  · simpa [prob,h] using hu

theorem switch_small : prob switchTime < start := by
  have h := Real.add_one_le_exp (-(switchTime-freeze)/freeze)
  norm_num [prob,lateProb,start,freeze,switchTime] at h ⊢
  linarith

end
end Secretary.General.Forecast
