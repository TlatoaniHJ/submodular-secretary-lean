import Secretary.RingOutlook

/-! The two visibility factors in the ordered estimate. Hiding the
unchosen owner preserves a nomination of a different buyer. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open SubmodularSecretary
open scoped Classical ENNReal
variable {n : ℕ}
open Finset
variable (M : Constraint n) (f : Objective n)

variable {O : Items n} {d : Fin n → ℝ} {c i : Fin n}

theorem choice_mem {S : Items n} {q : State n}
    (hq : Valid M q) (hs : q.1 ⊆ S) (hc : c ∈ choices M f S q) :
    c ∈ S \ q.1 :=
  (Arrival.nominee_basis M S q.1 S (fun j => f (insert j q.2))
    hs Finset.Subset.rfl hq.2).1 hc

theorem choice_erase {S : Items n} {q : State n}
    (hq : Valid M q) (hs : q.1 ⊆ S) (hi : i ∉ q.1) (hne : c ≠ i)
    (hc : c ∈ choices M f S q) : c ∈ choices M f (S.erase i) q := by
  have ht := Finset.subset_erase.mpr ⟨hs,hi⟩
  have he := Finset.mem_erase.mpr ⟨hne,(Finset.mem_sdiff.mp (choice_mem M f hq hs hc)).1⟩
  let v := fun j => f (insert j q.2)
  unfold choices at hc ⊢
  rw [Arrival.nominees_ext M (v:=v) hs (Finset.Subset.refl S) (fun _ _ => rfl)] at hc
  rw [Arrival.nominees_ext M (v:=v) ht (Finset.Subset.refl _) (fun _ _ => rfl)]
  exact Arrival.nominees_restrict M univ q.1 v ht (erase_subset _ _) (subset_univ _)
    hq.2 (Finset.mem_inter.mpr ⟨hc,he⟩)

variable (O d)

def decrease (c i : Fin n) (S U : Items n) (q : State n) :=
  orderedLoss M f O d q S U c i

def buyerGap (c : Fin n) (_S U : Items n) (q : State n) :=
  capped f d q c - orderedWeight f O d U q.2 c

variable {f O d}

theorem decrease_test (hf : Submodular f) (hd : Caps f O d) (hne : c ≠ i) :
    EligibleTest M f i (decrease M f O d c i) := by
  refine ⟨fun _ _ _ => le_max_left _ _,fun S U l => orderedLoss_spent M hf hd l S U c i,?_⟩
  intro S U q hq hs hi
  by_cases hc : c ∈ choices M f S q
  · have he := choice_erase M f hq hs hi hne hc
    simp only [decrease,orderedLoss,purchase,hc,he,↓reduceIte,le_refl]
  rw [decrease,orderedLoss_zero M hf hd q S U c i (by simp [purchase,hc])]
  exact le_max_left _ _

theorem buyerGap_test (hf : Submodular f) (hd : Caps f O d) (c : Fin n) :
    EligibleTest M f c (buyerGap f O d c) := by
  refine ⟨fun S U q => sub_nonneg.mpr (ordered_range hf hd U q.2 c).2,?_,
    fun _ _ _ _ _ _ => le_rfl⟩
  intro S U l hc
  have he := ordered_range hf hd U (runList M f l).2 c
  rw [buyerGap,capped,spent M hf l c hc,min_eq_right (hd.nonneg c)]
  rw [spent M hf l c hc,min_eq_right (hd.nonneg c)] at he
  exact sub_eq_zero.mpr (le_antisymm he.1 he.2)

variable (f O d)

def readTest (s t : ℝ) (w : Items n → Items n → State n → ℝ) (z : Seeds n) :=
  outlook O w s t z (replay M f s z)

theorem readTest_int (s t : ℝ) (w : Items n → Items n → State n → ℝ) :
    Integrable (readTest M f O s t w) (joint n) :=
  outlook_int O w (a:=id) measurable_id (replay_meas M f s) s t

def unpaid (c : Fin n) (S U : Items n) (q : State n) :=
  if c ∈ choices M f S q then buyerGap f O d c S U q else 0

variable {f O d} {s t : ℝ}

theorem speed_horizon (hs : start ≤ s) : speed s * horizon s = 1 := by
  have he := speed_positive hs
  rw [speed,inv_pos] at he
  exact inv_mul_cancel₀ he.ne'

theorem unpaid_mean (hf : Submodular f) (hd : Caps f O d) (hs : start ≤ s)
    (t : ℝ) (c : Fin n) :
    speed s * (∫ z, readTest M f O s t (unpaid M f O d c) z ∂joint n) ≤
      ∫ z, readTest M f O s t (buyerGap f O d c) z ∂joint n := by
  have hw := buyerGap_test M hf hd c
  have hi := readTest_int M f O s t (buyerGap f O d c)
  have hj := readTest_int M f O s t (unpaid M f O d c)
  by_cases hc : c ∈ O
  · have hh : (∫ z, readTest M f O s t (unpaid M f O d c) z ∂joint n) ≤
        horizon s * ∫ z, readTest M f O s t (buyerGap f O d c) z ∂joint n := by
      refine le_trans ?_ (outlook_posterior M f hc hw le_rfl hs t)
      apply integral_mono hj (included_int c hi s)
      intro z
      simp only [readTest,outlook,included,unpaid]
      have hv := replay_valid M f s z
      split
      next h =>
        rw [ite_eq_left (Finset.mem_sdiff.mp (choice_mem M f hv.1 hv.2 h)).1]
      split
      · exact hw.nonneg _ _ _
      exact le_rfl
    simpa only [← mul_assoc,speed_horizon hs,one_mul] using
      mul_le_mul_of_nonneg_left hh (speed_positive hs).le
  have hz (S U : Items n) (q : State n) : buyerGap f O d c S U q = 0 := by
    have he := ordered_range hf hd U q.2 c
    rw [buyerGap,capped,hd.outside _ hc,min_eq_left (show 0 ≤ gain f q.2 c from le_max_left _ _)]
    rw [hd.outside _ hc,min_eq_left (show 0 ≤ gain f q.2 c from le_max_left _ _)] at he
    exact sub_eq_zero.mpr (le_antisymm he.1 he.2)
  simp [readTest,outlook,unpaid,hz]


end
end Secretary.General.Forecast.Rings
