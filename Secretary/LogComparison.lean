import Secretary.LogLoss
import Secretary.Discount
import Secretary.Forward

/-! Comparing two fixed birth calendars through a single change of birth time. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (b : Fin n → ℝ)

variable (d : Fin n → ℝ) (e : Fin n)

def Adjacent (b d : Fin n → ℝ) (e : Fin n) (s : ℝ) :=
  ∀ v ≤ s, visible b v ⊆ visible d v ∧ visible d v ⊆ insert e (visible b v)

theorem Adjacent.before {b d : Fin n → ℝ} {e : Fin n} {s t : ℝ} (h : Adjacent b d e t)
    (hs : s ≤ t) : Adjacent b d e s := fun v hv => h v (hv.trans hs)

def difference (φ : Log n → ℝ) (s : ℝ) :=
  mean M f d φ s - discount cutoff (rate M b d) s * mean M f b φ s

variable {B : ℝ} {φ : Log n → ℝ} {s : ℝ}

theorem gap_int (hs : s ∈ Set.Icc cutoff 1) :
    IntervalIntegrable (rate M b d) volume cutoff s := by
  apply (rate_integrable M b d).mono_set
  rw [Set.uIcc_of_le hs.1,Set.uIcc_of_le cutoff_bounds.2]
  exact Set.Icc_subset_Icc le_rfl hs.2

theorem discount_bounds (hs : s ∈ Set.Icc cutoff 1) (ha : Adjacent b d e s) :
    discount cutoff (rate M b d) s ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_)⟩
  apply intervalIntegral.integral_nonneg hs.1
  intro v hv
  exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (M.rank_mono (ha v hv.2).1)))
    (cutoff_bounds.1.le.trans hv.1)

theorem difference_eq (hn : 0 < n) (hs : s ∈ Set.Icc cutoff 1) (ha : Adjacent b d e s)
    (h : Test B φ) (hc : Common M f d e φ) :
    difference M f b d φ s =
      ∫ v in cutoff..s, difference M f b d (drift M f d φ v) v / v := by
  have sub : Set.uIcc cutoff s ⊆ Set.uIcc cutoff 1 := by
    rw [Set.uIcc_of_le hs.1,Set.uIcc_of_le cutoff_bounds.2]
    exact Set.Icc_subset_Icc le_rfl hs.2
  have hi := (drift_integrable M f b h).mono_set sub
  obtain ⟨hi',he⟩ := discounted hs.1 (F := mean M f b φ) (a := φ [])
    (H := fun v => mean M f b (drift M f d φ v) v / v) (gap_int M b d hs) hi
    (fun v hv => equation M f b hn h v ⟨hv.1,hv.2.trans hs.2⟩)
    (fun v hv => loss M f b d e h hc v (ha v hv.2).1 (ha v hv.2).2)
  unfold difference
  rw [he,equation M f d hn h s hs,add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_sub ((drift_integrable M f d h).mono_set sub) hi']
  simp only [sub_div,mul_div_assoc]

end
end Secretary.Master.History
