import Secretary.CubeFaces

/-! The boundary integral for a bounded measurable function on the positive cube. -/
open MeasureTheory Finset
namespace Secretary.Master.History.Cube
open Residual
noncomputable section
variable {n : ℕ} {s t B : ℝ} {F : (Fin n → ℝ) → ℝ}

def average (F : (Fin n → ℝ) → ℝ) (t : ℝ) :=
  ∫ b, F (stretch univ t b) ∂birthLaw n

def surface (F : (Fin n → ℝ) → ℝ) (t : ℝ) :=
  ∑ i, ∫ b, face i F t b ∂birthLaw n

theorem face_int (i : Fin n) (s t : ℝ) (hm : Measurable F) (hb : ∀ b, ‖F b‖ ≤ B) :
    IntervalIntegrable (fun v => ∫ b, face i F v b ∂birthLaw n) volume s t := by
  rw [intervalIntegrable_iff]
  unfold Set.uIoc
  exact bounded (integrated_meas (F := face i F)
    (face_meas i hm measurable_fst measurable_snd)) (B := B)
      fun v => mean_norm fun b => face_bound i hb v b

theorem surface_int (s t : ℝ) (hm : Measurable F) (hb : ∀ b, ‖F b‖ ≤ B) :
    IntervalIntegrable (surface F) volume s t := by
  rw [intervalIntegrable_iff]
  exact integrable_finsetSum _ fun i _ => intervalIntegrable_iff.mp (face_int i s t hm hb)

theorem growing (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ 1)
    (hm : Measurable F) (hb : ∀ b, ‖F b‖ ≤ B) :
    t ^ n * average F t = s ^ n * average F s + ∫ v in s..t, surface F v := by
  have hi := bounded (μ := birthLaw n) hm hb
  have h1 (v : ℝ) (hv : v ∈ Set.Ioc (0:ℝ) 1) :
      v ^ n * average F v = ∫ b, gate univ v F b ∂birthLaw n := by
    simpa only [card_univ,Fintype.card_fin,average] using (scale univ hv hm hb).symm
  rw [h1 t ⟨hs.trans_le hst,ht⟩,h1 s ⟨hs,hst.trans ht⟩,← sub_eq_iff_eq_add',
    ← integral_sub (gate_int _ _ hi) (gate_int _ _ hi)]
  have he : (fun b => gate univ t F b - gate univ s F b) =ᵐ[birthLaw n]
      fun b => ∑ i, edge i F s t b := by
    filter_upwards [no_ties n] with b h
    exact gate_split hst F b h
  unfold surface
  rw [integral_congr_ae he,integral_finsetSum _ (fun i _ => edge_int i hm hb),
    intervalIntegral.integral_finsetSum (fun i _ => face_int i s t hm hb)]
  exact sum_congr rfl fun i _ => integrated_jump i (face i F) hs.le hst ht
    (edge_int i hm hb) (fun v b u => by simp only [face,Function.update_idem])

end
end Secretary.Master.History.Cube
