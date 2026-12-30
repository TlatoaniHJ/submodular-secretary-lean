import Secretary.LateTest

/-! Sum the separate deletion comparisons. For an early birth the
indicator is paid for by an early scan hit or a high buyer. For a
birth after the current time the deleted run is exactly the full run. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Master.Late
open Payments Payments.Track Calendar Arrival Residual Coupling Probe Virtual
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (O : List (Fin n)) (z : ℝ)
variable (t s : ℝ) (l : List ℝ)

def mass (a : ℝ) (b : Fin n → ℝ) :=
  (∑ x, if b x ≤ a then test M f O z t l x b else 0) /
    (Fintype.card (Marks n l) : ℝ)

def earlyRank : Measurement n (Snapshot M f O z) := fun r U S =>
  ((picked M r.data S ∩ U).card : ℝ)

def buyers : Measurement n (Snapshot M f O z) := fun r _ _ => (r.data.B.card : ℝ)

theorem after (hl : ∀ v ∈ l, v ≤ s) (x : Fin n) (b : Fin n → ℝ) (hx : s < b x) :
    (∑ w, flag x (scan M f O z t l b w)) =
      if b x ≤ t then test M f O z t l x b else 0 := by
  split
  next ht =>
    have he : ∀ v ∈ l, eraseAt x (visible b) v = visible b v := by
      intro v hv
      exact erase_eq_of_notMem (by simpa using (hl v hv).trans_lt hx |>.not_ge)
    simp only [test,insert_eq_of_mem ((mem_visible b t x).mpr ht),run_eq M f l he,
      scan,logState]
  next ht =>
    apply sum_eq_zero
    intro w _
    apply ite_eq_right
    intro h
    exact ht ((mem_visible b t x).mp (mem_inter.mp (mem_filter.mp h).1).2)

theorem mark (hm : MonotoneObjective f) (hf : Submodular f)
    (ho : l.Pairwise (· ≤ ·)) (hl : ∀ v ∈ l, v ≤ s)
    (hs : 0 ≤ s) (hst : s ≤ t) (b : Fin n → ℝ) (x : Fin n) :
    s * (∑ w, flag x (scan M f O z t l b w)) +
      t * (if b x ≤ s then test M f O z t l x b else 0) ≤
    t * (∑ w, flag x (scan M f O z t l b w ∩ visible b s)) +
      (t-s) * (∑ w, flag x (logState M f O z l b w).B) +
      s * (if b x ≤ t then test M f O z t l x b else 0) := by
  by_cases hx : b x ≤ s
  · have he (w : Marks n l) : flag x (scan M f O z t l b w ∩ visible b s) =
        flag x (scan M f O z t l b w) := by simp [flag,hx]
    simp only [he,hx,hx.trans hst,ite_true]
    linarith only [mul_le_mul_of_nonneg_left
      (early M f O z t l hm hf ho x b (hx.trans hst)) (sub_nonneg.mpr hst)]
  · rw [after M f O z t s l hl x b (lt_of_not_ge hx),ite_eq_right hx,mul_zero,add_zero]
    exact le_add_of_nonneg_left (add_nonneg
      (mul_nonneg (hs.trans hst) (sum_nonneg fun _ _ => flag_nonneg ..))
      (mul_nonneg (sub_nonneg.mpr hst) (sum_nonneg fun _ _ => flag_nonneg ..)))

theorem calendar_bound (hm : MonotoneObjective f) (hf : Submodular f)
    (ho : l.Pairwise (· ≤ ·)) (hl : ∀ v ∈ l, v ≤ s)
    (hs : 0 ≤ s) (hst : s ≤ t) (b : Fin n → ℝ) :
    s * avg M f (lift (get M f O z (q M))) t s l b + t * mass M f O z t l s b ≤
    t * avg M f (earlyRank M f O z) t s l b +
      (t-s) * avg M f (buyers M f O z) t s l b + s * mass M f O z t l t b := by
  have he := sum_le_sum (s := univ) fun i _ => mark M f O z t s l hm hf ho hl hs hst b i
  simp only [sum_add_distrib,← mul_sum] at he
  rw [sum_comm (f := fun x w => flag x (scan M f O z t l b w)),
    sum_comm (f := fun x w => flag x (scan M f O z t l b w ∩ visible b s)),
    sum_comm (f := fun x w => flag x (logState M f O z l b w).B)] at he
  simp only [flag_sum,scan,picked_size] at he
  simp only [avg,mass,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right he (Nat.cast_nonneg _)

end
end Secretary.Master.Late
