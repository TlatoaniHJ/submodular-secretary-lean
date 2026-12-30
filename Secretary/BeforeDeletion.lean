import Secretary.VirtualCompare
import Secretary.VirtualCalculus
import Secretary.CalendarCharge

/-! The rank bound with tracking sets (ms:lem:before-deletion).
The rate of j combines transfer gains and nonnegative erasure gains.
The same master clock supplies payments, both ranks and all losses. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Master.Virtual
open Payments Payments.Track Calendar Arrival Residual Coupling Probe
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (O : List (Fin n)) (z : ℝ)
open Payments.Weight

def past (t : ℝ) := ∫ s in cutoff..t, value M f O z (q M) t s
def growth (t : ℝ) := ∫ s in cutoff..t, rate M f O z (j M) t s

theorem fixed (hn : 0 < n) (hm : MonotoneObjective f) (hf : Submodular f)
    (hi : M.indep O.toFinset = true) (t : ℝ) (ht : t ∈ Set.Icc cutoff 1) :
    t * value M f O z (q M) t t - past M f O z t + growth M f O z t ≤
      cutoff * surplus M f O z t + difference M f O z t := by
  have hu : Set.uIcc cutoff t ⊆ Set.uIcc cutoff 1 := by
    rw [Set.uIcc_of_le ht.1,Set.uIcc_of_le cutoff_bounds.2]
    exact Set.Icc_subset_Icc_right ht.2
  let V := f O.toFinset
  have ht' : Measurable (fun _ : ℝ => t) := measurable_const
  exact product_bound cutoff_bounds.1 ht.1
    (R := value M f O z (q M) t) (G := rate M f O z (q M) t)
    (J := rate M f O z (j M) t)
    ((divided M f (drift M f (get M f O z (q M))) t).mono_set hu)
    (interval M f (lift (get M f O z (q M))) ht' measurable_id)
    (interval M f (drift M f (get M f O z (j M))) ht' measurable_id)
    (interval M f (lostSample M f V z O) ht' measurable_id)
    (interval M f (damage M f V z (population M f O z)) ht' measurable_id)
    (fun s hs => q_identity M f O z hn hi t s ⟨hs.1,hs.2.trans ht.2⟩)
    (fun s hs => erasure_rate M f O z hm hf t s hs.2)

theorem difference_integrable :
    IntervalIntegrable (fun t => difference M f O z t / t^2) volume cutoff 1 := by
  simp only [difference,sub_div]
  exact (exposed_integrable M f O z).sub (loss_integrable M f O z (population M f O z))

theorem before_deletion (hn : 0 < n) (hm : MonotoneObjective f) (hf : Submodular f)
    (hd : O.Nodup) (hi : M.indep O.toFinset = true) (ho : Optimal M f O) (hz : 0 < z) :
    cutoff * (Probe.owners f O z).card +
      ((∫ t in cutoff..b, value M f O z (q M) t t / t) -
       (∫ t in cutoff..b, past M f O z t / t^2) +
       (∫ t in cutoff..b, growth M f O z t / t^2)) ≤ income M f O z + debit M f O z := by
  have ha : Set.uIcc cutoff b ⊆ Set.uIcc cutoff 1 := by
    rw [Set.uIcc_of_le pb.le,Set.uIcc_of_le cutoff_bounds.2]
    exact Set.Icc_subset_Icc_right b1.le
  have hQ : IntervalIntegrable (fun t => value M f O z (q M) t t / t) volume cutoff b := by
    simp only [div_eq_mul_inv]
    apply (interval M f (lift (get M f O z (q M))) measurable_id measurable_id).mul_continuousOn
    rw [Set.uIcc_of_le pb.le]
    exact continuousOn_id.inv₀ fun _ h => (cutoff_bounds.1.trans_le h.1).ne'
  have hP : IntervalIntegrable (fun t => past M f O z t / t^2) volume cutoff b :=
    (square (triangle M f (lift (get M f O z (q M))))).mono_set ha
  have hG : IntervalIntegrable (fun t => growth M f O z t / t^2) volume cutoff b :=
    (square (triangle M f (drift M f (get M f O z (j M))))).mono_set ha
  have hS := (surplus_integrable M f O z hn).mono_set ha
  have hD := (difference_integrable M f O z).mono_set ha
  apply le_trans _ (calendar M f O z hn hm hf hd hi ho hz)
  rw [add_assoc (cutoff * _),← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hS.const_mul _) hD,
    ← intervalIntegral.integral_sub hQ hP,← intervalIntegral.integral_add (hQ.sub hP) hG]
  apply add_le_add le_rfl
  apply intervalIntegral.integral_mono_on pb.le ((hQ.sub hP).add hG) ((hS.const_mul _).add hD)
  intro t ht
  have hp := cutoff_bounds.1.trans_le ht.1
  have he := fixed M f O z hn hm hf hi t ⟨ht.1,ht.2.trans b1.le⟩
  convert! div_le_div_of_nonneg_right he (sq_nonneg t) using 1 <;> field_simp

end
end Secretary.Master.Virtual
