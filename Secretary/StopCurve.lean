import Secretary.StopResample

/-! Condition on the number of core arrivals before an earlier time.
Only the earlier count matters for statistics of the past. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n : ℕ} (f : Objective n)
open Residual (birthLaw unitBirth)
open Calendar (visible visible_mono)

variable (l : List Stop) (g : (ℝ → ℕ) → ℝ)

def counts (t : ℝ) (b : Fin n → ℝ) (s : ℝ) := (visible b (s/t)).card

def curve (t : ℝ) (m : ℕ) := ∫ b, g (counts t b) ∂birthLaw m

theorem curve_integrable (hg : depends l g) (t : ℝ) (m : ℕ) :
    Integrable (fun b => g (counts t b)) (birthLaw m) := by
  apply Residual.observable 0 (l.map (fun a => a.time/t))
  intro b c _ h
  apply hg
  exact fun e he => congrArg card (h _ (List.mem_map_of_mem he))

theorem curve_one (hg : depends l g) (k : ℕ) :
    curve g 1 k = countMean l k g := by
  rw [countMean_eq l k g hg]
  unfold curve counts
  simp

theorem curve_restrict (hg : depends l g) (t : ℝ) (S : Items n) :
    (∫ b, g (fun s => (slotSet S b (s/t)).card) ∂birthLaw n) = curve g t S.card := by
  let a : Fin S.card ≃ S := Fintype.equivOfCardEq (by simp)
  have hm := restrictBirth_law S a
  have he := integral_map (μ:=birthLaw n) hm.measurable.aemeasurable
    (f:=fun b => g (counts t b)) (by rw [hm.map_eq]; exact (curve_integrable l g hg t _).aestronglyMeasurable)
  rw [hm.map_eq] at he
  unfold counts at he
  unfold curve counts
  simpa only [restrictBirth_count] using he.symm

theorem split_count (b c : Fin n → ℝ) {v t : ℝ} (hv : 0 < v) (ht : 0 < t) (s : ℝ) (hs : s ≤ v) :
    counts t (resample (v/t) b c) s =
      (slotSet (visible b (v/t)) c (s/v)).card := by
  let S := visible b (v/t)
  have he (i : Fin n) : resample (v/t) b c i ≤ s/t ↔ i ∈ S ∧ c i ≤ s/v := by
    by_cases hi : b i ≤ v/t
    · simp only [S,Calendar.mem_visible,hi,true_and,resample,redraw,ite_true]
      rw [le_div_iff₀ ht,div_mul_eq_mul_div,mul_comm v,div_mul_cancel₀ _ ht.ne',le_div_iff₀ hv]
    · simp [S,resample,redraw,hi,not_le.mpr ((div_le_div_of_nonneg_right hs ht.le).trans_lt
        (lt_of_not_ge hi))]
  have h : visible (resample (v/t) b c) (s/t) =
      (slotSet S c (s/v)).map (Function.Embedding.subtype (· ∈ S)) := by
    ext i
    rw [Calendar.mem_visible,he]
    simp [slotSet,and_comm]
  rw [counts,h,card_map]

theorem curve_split (hg : depends l g) (m : ℕ) {v t : ℝ}
    (hv : 0 < v) (ht : v ≤ t) (hl : ∀ e ∈ l, e.time ≤ v) :
    curve g t m = binomial (v/t) m (curve g v) := by
  have ht' := hv.trans_le ht
  have h : v/t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(div_pos hv ht').le,(div_le_one ht').mpr ht⟩
  have hm := resample_law (n:=m) (v/t) h
  have hi := curve_integrable l g hg t m
  have he := integral_map (μ:=(birthLaw m).prod (birthLaw m)) hm.measurable.aemeasurable
    (f:=fun b => g (counts t b)) (by rw [hm.map_eq]; exact hi.aestronglyMeasurable)
  rw [hm.map_eq] at he
  have hf := (integral_prod _ (hm.integrable_comp_of_integrable hi))
  have hb := visible_binomial (v/t) (univ : Items m) h (curve g v)
  simp only [univ_inter,card_univ,Fintype.card_fin] at hb
  refine he.trans (hf.trans (Eq.trans ?_ hb))
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun b => ?_
  refine Eq.trans ?_ (curve_restrict l g hg v (visible b (v/t)))
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun c => ?_
  exact hg _ _ (fun e he' => split_count b c hv ht' e.time (hl e he'))

end
end Secretary.RankStop
