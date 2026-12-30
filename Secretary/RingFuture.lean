import Secretary.RingPack

/-! The envelope with the options supplied by future visible rings.
Its value on all unpinned owners dominates the full sample. -/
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

variable (O : Items n) (d : Fin n → ℝ)

/-- All owners and precisely those outsiders with a visible ring
in the remaining interval (s,t]. -/
def options (s t : ℝ) (z : Seeds n) :=
  O ∪ (Finset.univ.filter fun i => z i ∉ quiet s t)

theorem options_meas (s t : ℝ) : Measurable (options O s t) := by
  rw [measurable_finset_iff]
  intro i
  simp only [options,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases h : i ∈ O
  · simp [h]
  simp only [h,false_or]
  exact measurableSet_setOfPred.mp ((quiet_meas s t).compl.preimage (measurable_pi_apply i))

theorem born_all : ∀ᵐ z ∂joint n, ∀ i, (z i).1 ≤ 1 := by
  have he : ∀ᵐ w ∂law, w ∈ born 1 := by
    rw [ae_iff]
    change law (born 1)ᶜ = 0
    rw [← measureReal_eq_zero_iff,measureReal_compl (born_meas _),probReal_univ,
      born_probability ⟨zero_le_one,le_rfl⟩,sub_self]
  exact ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : Fin n => law) i).quasiMeasurePreserving.ae he

variable {s t : ℝ}

theorem options_draw (hs : start ≤ s) {z : Seeds n} (hz : ∀ i, (z i).1 ≤ 1) :
    options O s t z ⊆ draw O 1 t z := by
  intro i hi
  rw [mem_draw]
  by_cases ho : i ∈ O
  · exact Or.inl ⟨ho,hz i⟩
  have hn := (Finset.mem_filter.mp ((Finset.mem_union.mp hi).resolve_left ho)).2
  refine Or.inr ⟨ho,fun h => hn ?_⟩
  intro j hj he
  exact h j hj ⟨he.1,hs.trans_lt he.2.1,he.2.2⟩

def envelope (s t : ℝ) (z : Seeds n) :=
  Forecast.capped f d (options O s t z) (replay M f s z).2 (O \ (replay M f s z).2)

theorem envelope_int (s t : ℝ) : Integrable (envelope M f O d s t) (joint n) :=
  finite_int (a:=fun z => (options O s t z,(replay M f s z).2))
    (fun p : Items n × Items n => Forecast.capped f d p.1 p.2 (O \ p.2))
    ((options_meas O s t).prodMk (replay_meas M f s).snd)

variable {O f d}

theorem full_envelope (hd : Caps f O d) (hs : start ≤ s) (h : s ≤ t) (ht : t ≤ 1) :
    H f d O 1 (prob t) ≤ ∫ z, envelope M f O d s t z ∂joint n := by
  rw [← sample_mean O ⟨zero_le_one,le_rfl⟩ ⟨hs.trans h,ht⟩]
  refine integral_mono_ae (finite_int _ (draw_meas O 1 t)) (envelope_int M f O d s t) ?_
  filter_upwards [born_all] with z hz
  have ho := options_draw O (t:=t) hs hz
  have ha := (replay_grows z M f h).1.trans (replay_draw M f (hor_mem (hs.trans h)).2 z O)
  refine sample_lower f d (Finset.union_subset ha ho)
    (Finset.sdiff_subset.trans (Finset.subset_union_left.trans ho)) ?_
  intro i _ hi hn
  exact hd.outside i (fun he => hn (Finset.mem_sdiff.mpr ⟨he,hi⟩))

end
end Secretary.General.Forecast.Rings
