import Secretary.MarkedClock

/-! A sampled clock point almost surely has a unique time among all labels. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open scoped ENNReal
variable {n : ℕ} {z : Seeds n} {a b : Slot n}

def validSlot (z : Seeds n) (a : Slot n) := a.2 < (z a.1).2.1

def Fresh (z : Seeds n) :=
  ∀ a, validSlot z a → ∀ b, time (remove a.1 a.2 z) b ≠ time z a

theorem fresh : ∀ᵐ z ∂joint n, Fresh z := by
  unfold Fresh
  rw [ae_all_iff]
  intro a
  suffices h : ∀ᵐ z ∂joint n, ∀ b, validSlot z a →
      time (remove a.1 a.2 z) b ≠ time z a from
    h.mono fun _ h' ha b => h' b ha
  rw [ae_all_iff]
  intro b
  let F := fun (z : Seeds n) (y : ℝ) => if time z b = y then (1:ℝ≥0∞) else 0
  have hf : Measurable (Function.uncurry F) :=
    Measurable.ite (measurableSet_eq_fun ((time_meas b).comp measurable_fst) measurable_snd)
      measurable_const measurable_const
  have he (z : Seeds n) : (∫⁻ y, F z y ∂pointLaw) = 0 := by
    apply (lintegral_eq_zero_iff (hf.comp measurable_prodMk_left)).mpr
    have hh : ∀ᵐ y ∂pointLaw, y ≠ time z b :=
      (show pointLaw ≪ volume from
        (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous).ae_le
        (volume.ae_ne _)
    exact hh.mono fun y hy => ite_eq_right (Ne.symm hy)
  have h := marked_average a.1 hf
  simp only [he,lintegral_zero,mul_zero] at h
  filter_upwards [(lintegral_eq_zero_iff (marked_meas a.1 hf)).mp h] with z hz
  intro ha hbad
  have hl : F (remove a.1 a.2 z) (time z a) ≤ markedSum a.1 F z :=
    Finset.single_le_sum (f:=fun j => F (remove a.1 j z) (time z (a.1,j)))
      (fun _ _ => bot_le) (Finset.mem_range.mpr ha)
  rw [hz] at hl
  simp [F,hbad] at hl

theorem Fresh.distinct (hf : Fresh z) (ha : validSlot z a) (hb : validSlot z b) (h : b ≠ a) :
    time z b ≠ time z a := by
  obtain ⟨i,j⟩ := a
  obtain ⟨k,l⟩ := b
  by_cases hk : k = i
  · subst k
    change j < (z i).2.1 at ha
    change l < (z i).2.1 at hb
    have hlj : l ≠ j := by rintro rfl; contradiction
    rcases lt_or_gt_of_ne hlj with he|he
    · have hu : l < (z i).2.1 - 1 := by omega
      simpa [time,remove,removePoint,pack,hu,he] using hf (i,j) ha (i,l)
    · have hu : l-1 < (z i).2.1 - 1 := by omega
      have hx : ¬ l-1 < j := by omega
      simpa [time,remove,removePoint,pack,hu,hx,Nat.sub_add_cancel (show 1 ≤ l by omega)]
        using hf (i,j) ha (i,l-1)
  simpa [time,remove,hk] using hf (i,j) ha (k,l)

end
end Secretary.General.Forecast.Rings
