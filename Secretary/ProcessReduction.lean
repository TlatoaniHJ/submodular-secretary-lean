import Secretary.CheckpointCombine

/-! The analytic combination leaves only estimates about the process. -/
open Set MeasureTheory
namespace Secretary.General.Enclosure.Program
open Combination Forecast
noncomputable section

open SubmodularSecretary

variable {n : ℕ} {f : Objective n} {O : Items n} {d : Fin n → ℝ} {X : Profile}

def EarlyEstimate (X : Profile) (f : Objective n) (d : Fin n → ℝ) (O : Items n) (t : ℝ) :=
  H (zeroed f) d O (horizon t) (prob t) ≤
    horizon t * potential X (f O) t + (1-horizon t) * (cum start X.n t + X.j t)

theorem scalar_of_early (hf : Nonnegative f) (hs : Submodular f) (hn : O.Nonempty)
    (hd : Caps (zeroed f) O d) (hz : X.z = star (zeroed f) d O)
    {t : ℝ} (ht : t ∈ Ioo start switchTime) (h : EarlyEstimate X f d O t) :
    Scalar X t := by
  have he : zeroed f O = f O := ite_eq_right hn.ne_empty
  have hm := Forecast.scalar (by simp [Normalized,zeroed]) (zeroed_nonneg hf)
    (zeroed_submodular _ hf hs) hd ⟨t,ht⟩ (V:=potential X (f O) t)
    (N:=cum start X.n t) (J:=X.j t) h
  rw [he, potential,add_sub_cancel_right,← hz] at hm
  exact hm

theorem guarantee_of_rows
    (h : ∀ (n : ℕ) (M : Constraint n) (f : Objective n), Nonnegative f → Submodular f →
      ∀ O, Best M f O → O.Nonempty → f ∅ < 0.28121 * f O →
      ∀ d, Caps (zeroed f) O d → ∃ X : Profile,
        Inputs X ∧ Dynamics X (f O) ∧ X.z = star (zeroed f) d O ∧
        (∀ᵐ t ∂window, H (zeroed f) d O 1 (prob t) ≤ potential X (f O) t) ∧
        (∀ᵐ t ∂window, t < switchTime → EarlyEstimate X f d O t) ∧
        Comparisons X (f O) ∧
        (∀ᵐ t ∂window, Residual X t ∧ ∀ i, Applicable i t → 0 ≤ forecastGap X (f O) i t) ∧
        total X ≤ positiveExpected M f) : GeneralMatroidGuarantee := by
  apply guarantee_of_process
  intro n M f hf hs O ho hn hlt d hd
  obtain ⟨X,hi,hx,hz,hq,he,hc,hl,hv⟩ := h n M f hf hs O ho hn hlt d hd
  have hr := regular hi.g hi.n hi.v hi.phi hi.j
  refine ⟨X,hr,hx,hz,hq,combined_margin hi hr hc ?_,hv⟩
  filter_upwards [he,hl,interior] with t ha hb ht
  exact ⟨hb.1,fun hu => scalar_of_early hf hs hn hd hz ⟨ht.1,hu⟩ (ha hu),hb.2⟩

end
end Secretary.General.Enclosure.Program
