import Secretary.ForecastMean
import Secretary.ForecastProbability

/-! The sample slack in the original units of the objective. The infimum
is taken over exactly the open interval in mg:lem:late-sample. -/
open Finset SubmodularSecretary
namespace Secretary.General.Forecast
noncomputable section
variable {n : ℕ} {f : Objective n} {d : Fin n → ℝ} {A B C D J K U : Items n} {i : Fin n}

variable {O : Items n}

abbrev Early := ↥(Set.Ioo start switchTime)

def ratio (f : Objective n) (d : Fin n → ℝ) (O : Items n) (a : Early) :=
  slack f d O (horizon a) (prob a) / ((1-horizon a) * prob a)

def star (f : Objective n) (d : Fin n → ℝ) (O : Items n) :=
  sInf (Set.range (ratio f d O))

def point : Early := ⟨9/20, by norm_num [start,switchTime]⟩

theorem hor_range {s : ℝ} (h : start ≤ s) :
    start ≤ horizon s ∧ horizon s < 1 :=
  ⟨le_min h start_lt.2.1.le,(min_le_right _ _).trans_lt (start_lt.2.2.1.trans start_lt.2.2.2)⟩

theorem hor_mem {s : ℝ} (h : start ≤ s) : horizon s ∈ Set.Icc (0:ℝ) 1 :=
  ⟨start_lt.1.le.trans (hor_range h).1,(hor_range h).2.le⟩

theorem prob_mem {s : ℝ} (hs : start ≤ s) : prob s ∈ Set.Icc (0:ℝ) 1 := by
  rcases hs.eq_or_lt with rfl|h
  · simp [prob_start]
  exact ⟨(prob_range h).1.le,(prob_range h).2.le⟩

theorem denominator (a : Early) : 0 < (1-horizon a) * prob a :=
  mul_pos (sub_pos.mpr (hor_range a.2.1.le).2) (prob_range a.2.1).1

variable (hf : Normalized f) (hn : Nonnegative f) (hs : Submodular f) (hd : Caps f O d)
include hf hn hs hd

theorem ratio_nonneg (a : Early) : 0 ≤ ratio f d O a :=
  div_nonneg (slack_range hf hn hs hd (hor_mem a.2.1.le)
    (prob_mem a.2.1.le)).1 (denominator a).le

theorem star_le (a : Early) : star f d O ≤ ratio f d O a :=
  csInf_le ⟨0,by rintro _ ⟨x,rfl⟩; exact ratio_nonneg hf hn hs hd x⟩ (Set.mem_range_self a)

theorem star_range : 0 ≤ star f d O ∧ star f d O ≤ f O := by
  constructor
  · exact le_csInf ⟨_,Set.mem_range_self point⟩
      (by rintro _ ⟨x,rfl⟩; exact ratio_nonneg hf hn hs hd x)
  apply (star_le hf hn hs hd point).trans
  rw [ratio,div_le_iff₀ (denominator point)]
  apply (slack_range hf hn hs hd (hor_mem point.2.1.le) (prob_mem point.2.1.le)).2.trans
  rw [mul_comm _ (f O)]
  have hp : horizon point ≤ 1-horizon point := by norm_num [horizon,point,freeze]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp
    (prob_range point.2.1).1.le) (hn O)

theorem late_sample {t : ℝ} (ht : switchTime ≤ t) :
    slack f d O (prob switchTime) (prob t) ≤ (1-prob switchTime)*prob t * star f d O := by
  have hu := start_lt.2.1.trans start_lt.2.2.1
  have h₁ := prob_mem hu.le
  have h₂ := prob_mem (hu.le.trans ht)
  have h₃ := sub_pos.mpr (prob_range hu).2
  have h₄ := (prob_range (hu.trans_le ht)).1
  rw [mul_comm _ (star _ _ _),← div_le_iff₀ (mul_pos h₃ h₄)]
  apply le_csInf ⟨_,Set.mem_range_self point⟩
  rintro _ ⟨a,rfl⟩
  have h₅ := hor_range a.2.1.le
  have h₆ := prob_increasing (Set.mem_Ici.mpr a.2.1.le)
    (Set.mem_Ici.mpr (hu.le.trans ht)) (a.2.2.trans_le ht)
  have hi := Chords.right (g := fun y => slack f d O y (prob t)) (slack_in hs hd h₂)
    (slack_range hf hn hs hd ⟨zero_le_one,le_rfl⟩ h₂).1 h₁.1
    (switch_small.le.trans h₅.1) h₅.2
  have ho := Chords.left (g := slack f d O (horizon a)) (slack_out hs hd (hor_mem a.2.1.le))
    (slack_range hf hn hs hd (hor_mem a.2.1.le) ⟨le_rfl,zero_le_one⟩).1
    (prob_range a.2.1).1 h₆.le h₂.2
  rw [ratio,div_le_div_iff₀ (mul_pos h₃ h₄) (denominator a)]
  linarith only [mul_le_mul_of_nonneg_left hi (prob_range a.2.1).1.le,
    mul_le_mul_of_nonneg_left ho h₃.le]

theorem scalar_lower {s V : ℝ} (ht : start ≤ s) (h : H f d O 1 (prob s) ≤ V) :
    (1-prob s)*f O ≤ V := by
  have hl := (slack_range hf hn hs hd ⟨zero_le_one,le_rfl⟩ (prob_mem ht)).1
  rw [slack,one_mul,sub_nonneg] at hl
  exact hl.trans h

theorem scalar (a : Early) {V N J : ℝ}
    (h : H f d O (horizon a) (prob a) ≤ horizon a * V + (1-horizon a) * (N+J)) :
    0 ≤ V - (1-prob a)*f O +
      ((horizon a)⁻¹ - 1) * (N+J-star f d O * prob a) := by
  have he := star_le hf hn hs hd a
  rw [ratio,le_div_iff₀ (denominator a),slack] at he
  have hm := start_lt.1.trans_le (hor_range a.2.1.le).1
  apply nonneg_of_mul_nonneg_right _ hm
  rw [mul_add,← mul_assoc _ (_ - 1),mul_sub (horizon a) (_⁻¹),mul_inv_cancel₀ hm.ne']
  linarith only [h,he]

end
end Secretary.General.Forecast
