import Secretary.ClockRate

/-! Expected cardinalities of sets determined by the visible labels and
the ordered purchase labels. The statistic averages over marks, births,
rings and finally their Poisson count. -/
open MeasureTheory SubmodularSecretary Finset
namespace Secretary.Master
open Calendar Coupling Residual
noncomputable section
variable {n m : ℕ} (M : Constraint n) (f : Objective n)

structure Tally (n : ℕ) where
  labels : Items n → Log n → Items n
  congr : ∀ S L D, L.map Prod.snd = D.map Prod.snd → labels S L = labels S D

namespace Tally
variable (T : Tally n)

def value (s : ℝ) (l : List ℝ) (b : Fin n → ℝ) (u : Marks n l) : ℝ :=
  (T.labels (visible b s) (run M f (visible b) l ∅ u)).card

def avg (s : ℝ) (l : List ℝ) (b : Fin n → ℝ) : ℝ :=
  (∑ u, T.value M f s l b u) / (Fintype.card (Marks n l) : ℝ)

theorem avg_integrable (s : ℝ) (l : List ℝ) :
    Integrable (T.avg M f s l) (birthLaw n) := by
  apply observable s l
  intro b c hs hl
  simp only [avg,value,hs,run_eq M f l hl]

theorem avg_bounds (s : ℝ) (l : List ℝ) (b : Fin n → ℝ) :
    T.avg M f s l b ∈ Set.Icc (0:ℝ) (2*n) := by
  have hv (u : Marks n l) : T.value M f s l b u ∈ Set.Icc (0:ℝ) (2*n) := by
    unfold value
    constructor
    · positivity
    · apply le_trans (b := (n:ℝ))
      · have hl (A : Items n) : A.card ≤ n := by simpa using card_le_univ A
        exact Nat.cast_le.mpr (hl _)
      · linarith
  unfold avg
  refine ⟨div_nonneg (sum_nonneg fun u _ => (hv u).1) (by positivity),?_⟩
  by_cases h : Fintype.card (Marks n l) = 0
  · simp [h]
  apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero h)).mpr
  apply (sum_le_sum (s := univ) fun u _ => (hv u).2).trans
  simp [mul_comm]

theorem same_view {s t : ℝ} {u v : Fin m → ℝ} {b c : Fin n → ℝ}
    (h : view s u b = view t v c) :
    T.avg M f s (rings (schedule u) s) b = T.avg M f t (rings (schedule v) t) c := by
  obtain ⟨ht,hi,I,h₁,h₂⟩ := view_data h
  rw [h₁,h₂]
  obtain ⟨e,he⟩ := same_labels M f _ _ b c hi I
  unfold avg
  rw [Fintype.card_congr e,← Equiv.sum_comp e (T.value M f t _ c)]
  congr 1
  apply sum_congr rfl
  intro w _
  unfold value
  rw [ht,T.congr _ _ _ (he w ∅)]

def read (s : ℝ) (l : List ℝ) := ∫ b, T.avg M f s l b ∂birthLaw n

theorem read_bounds (s : ℝ) (l : List ℝ) :
    T.read M f s l ∈ Set.Icc (0:ℝ) (2*n) :=
  mean_bounds (T.avg_integrable M f s l) (T.avg_bounds M f s l)

theorem read_measurable (m : ℕ) :
    Measurable (fun p : ℝ × (Fin m → ℝ) => T.read M f p.1 (rings (schedule p.2) p.1)) := by
  let Ω := (ℝ × (Fin m → ℝ)) × (Fin n → ℝ)
  let q := fun ω : Ω => view ω.1.1 ω.1.2 ω.2
  let g := fun ω : Ω => T.avg M f ω.1.1 (rings (schedule ω.1.2) ω.1.1) ω.2
  have hg : g.FactorsThrough q := fun _ _ h => T.same_view M f h
  let G := Function.extend q g (fun _ => 0)
  have he : (fun ω => G (q ω)) = g := funext (hg.extend_apply _)
  have hm : Measurable g := by
    rw [← he]
    exact (measurable_of_countable G).comp (measurable_view
      (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst) measurable_snd)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := birthLaw n)).measurable

def statistic : Statistic n where
  read := T.read M f
  bounds := T.read_bounds M f
  integrable := by
    intro s m
    have hx : Measurable (fun u : Fin m → ℝ => (s,u)) :=
      measurable_const.prodMk measurable_id
    have hm := (T.read_measurable M f m).comp hx
    refine bounded (B := 2*(n:ℝ)) hm ?_
    intro u
    have hb := T.read_bounds M f s (rings (schedule u) s)
    exact (Real.norm_of_nonneg hb.1).le.trans hb.2

theorem observable_stat : Observable (T.statistic M f) := T.read_measurable M f

end Tally
end
end Secretary.Master
