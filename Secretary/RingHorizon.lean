import Secretary.RingBudget

/-! Two observation horizons. Rank plus purchases can grow between them
only through the rank added by newly visible elements. -/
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

variable {f} (d : Fin n → ℝ) {s t : ℝ}

theorem horizon_area (hf : Submodular f) (hd : ∀ i, 0 ≤ d i)
    (hst : s ≤ t) (z : Seeds n) :
    excess M f d t z + area M f d (shown z t) (replay M f t z) ≤
    excess M f d s z + area M f d (shown z t) (replay M f s z) := by
  obtain ⟨r,hr⟩ := schedule_prefix z hst
  have ho := chronological t z
  have hv (a : Slot n) (ha : a ∈ schedule t z) :
      a.1 ∈ shown z (time z a) ∧ shown z (time z a) ⊆ shown z t :=
    ⟨shown_mem.mpr (mem_schedule.mp ha).2.1,shown_mono z (mem_schedule.mp ha).2.2.2⟩
  unfold replay excess
  rw [← hr] at ho hv ⊢
  clear hr
  induction r using List.reverseRecOn with
  | nil => simp
  | append_singleton r a ih =>
    rw [← List.append_assoc] at ho hv ⊢
    obtain ⟨hp,_,hc⟩ := List.pairwise_append.mp ho
    have hh := ih hp (fun b hb => hv b (List.mem_append_left _ hb))
    have hS := (hv a (by simp)).2
    obtain ⟨hq,hs⟩ := fold_valid M f (K:=shown z (time z a))
      hp (q:=(∅,∅)) ⟨Finset.Subset.rfl,M.empty⟩ (empty_subset _) (by
        intro b hb
        have hm := (hv b (List.mem_append_left _ hb)).1
        exact ⟨empty_subset _,hm,shown_mono z (hc b hb a (by simp)) hm⟩)
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,split_extra,accumulated,
      accumulated,add_zero,add_assoc]
    exact (add_le_add le_rfl (area_broad M d hS hf hd hq hs a.1)).trans hh

theorem path_growth (hf : Submodular f) (hd : ∀ i, 0 ≤ d i)
    (hst : s ≤ t) {z : Seeds n} (hz : Fresh z) :
    excess M f d t z + area M f d (shown z t) (replay M f t z) ≤
    excess M f d s z + area M f d (shown z s) (replay M f s z) +
      (totalPivot M f d s t z - totalPivot M f d s s z) := by
  rw [add_assoc]
  exact (horizon_area M d hf hd hst z).trans
    (add_le_add le_rfl (totalPivot_growth M hd hz hst))

variable {O : Items n}

theorem expected_growth (hn : Normalized f) (hf : Submodular f) (hd : Caps f O d)
    (hs : start ≤ s) (hst : s ≤ t) :
    N M f d t + R M f d t ≤ N M f d s + R M f d s +
      (horizon t - horizon s) * budget M f d s := by
  have he (u : ℝ) := excess_int M hn hf hd u
  have ha := area_int M f d
  have hp := totalPivot_int M f d s
  rw [sub_mul,← totalPivot_mean M f d s t (hs.trans hst),
    ← totalPivot_mean M f d s s hs,← integral_sub (hp _) (hp _)]
  unfold N R
  rw [← integral_add (he t) (ha t),← integral_add (he s) (ha s)]
  have hi := integral_mono_ae ((he t).add (ha t))
    (((he s).add (ha s)).add ((hp t).sub (hp s))) (fresh.mono fun _ hz =>
      path_growth M d hf hd.nonneg hst hz)
  simp only [Pi.add_apply,Pi.sub_apply] at hi
  have hr := integral_add ((he s).add (ha s)) ((hp t).sub (hp s))
  simp only [Pi.add_apply,Pi.sub_apply] at hr
  exact hi.trans_eq hr

theorem Phi_anti (hn : Normalized f) (hf : Submodular f) (hd : Caps f O d) :
    AntitoneOn (Phi M f d) (Ici start) := by
  intro s hs t ht hst
  have hp : 0 < horizon s := start_lt.1.trans_le (hor_range hs).1
  have hp' := hp.trans_le (horizon_mono hst)
  have hb := budget_bound M hn hf hd hs
  have he := expected_growth M d hn hf hd hs hst
  rw [Phi,Phi,speed,speed,← div_eq_inv_mul,← div_eq_inv_mul,div_le_div_iff₀ hp' hp]
  have hu := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr (horizon_mono hst))
  linarith only [hu,mul_le_mul_of_nonneg_right he hp.le]

end
end Secretary.General.Forecast.Rings
