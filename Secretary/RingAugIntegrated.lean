import Secretary.RingAugHeight

/-! Passing the rank comparison through the height integral. Each deleted
owner contributes the length of exactly one interval of heights. -/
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

variable {f} {O : Items n} {d : Fin n → ℝ}

theorem drop_integral (O T : Items n) (c : Fin n) (w u : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i) :
    let g := fun v => ((((above O w v ∩ T) \ (above O u v ∩ T)).erase c).card : ℝ)
    Integrable g volume ∧
      (∫ v, g v) = ∑ i ∈ O.erase c, if i ∈ T then max 0 (w i - u i) else 0 := by
  intro g
  have hi (i : Fin n) : Integrable ((Ioc (u i) (w i)).indicator (fun _ => (1:ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const measure_Ioc_lt_top.ne)
  have he (v : ℝ) : g v = ∑ i ∈ O.erase c ∩ T,
      (Ioc (u i) (w i)).indicator (fun _ => (1:ℝ)) v := by
    simp only [Set.indicator,Finset.sum_boole,g]
    congr 2
    ext i
    simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_sdiff,Finset.mem_inter,above,
      Set.mem_Ioc]
    have h := hu i
    grind
  rw [funext he]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i),Finset.sum_ite_mem]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator_const _ measurableSet_Ioc,smul_eq_mul,mul_one,Real.volume_real_Ioc,
    max_comm]

theorem aug_integrated (hf : Submodular f) (hd : Caps f O d) (ho : M.indep O = true)
    (U : Items n) (b : Bool) {l : Record n} {a : Items n × Fin n} {T : Items n}
    (hl : Growing (l ++ [a])) (ht : a.1 ⊆ T) (ha : a.2 ∈ a.1) :
    augWorth M f O d (runList M f l) T (insert a.2 U) -
        augCorr M f O d b l T (insert a.2 U) ≤
      augWorth M f O d (runList M f (l ++ [a])) T U -
        augCorr M f O d b (l ++ [a]) T U +
        heightFee M f O d a.2 (runList M f l) a.1 T U +
        orderedFee M f O d a.2 (runList M f l) a.1 T U := by
  obtain ⟨hq,hs⟩ := run_valid M f hl.snoc.1 hl.snoc.2
  have e : runList M f (l ++ [a]) = purchase M f a.1 a.2 (runList M f l) := by
    rw [run_snoc,serve,ite_eq_left ha]
  have hv : Valid M (runList M f (l ++ [a])) := e.symm ▸ (purchase_valid M f hq hs a.2).1
  obtain ⟨hi,he⟩ := drop_integral O T a.2
    (orderedWeight f O d (insert a.2 U) (runList M f l).2)
    (orderedWeight f O d U (runList M f (l ++ [a])).2)
    (fun i => (ordered_range hf hd U _ i).1)
  have he' := he
  rw [e] at he'
  have hk : orderedFee M f O d a.2 (runList M f l) a.1 T U = _ := he'.symm
  rw [← e] at hk
  have h₀ := augWorth_int M hf hd hq T (insert a.2 U)
  have h₁ := augCorr_int M hf hd b l T (insert a.2 U)
  have h₂ := augWorth_int M hf hd hv T U
  have h₃ := augCorr_int M hf hd b (l ++ [a]) T U
  have h₄ := heightFee_int M hf hd hq hs T U a.2
  unfold augWorth augCorr heightFee
  rw [hk,← integral_sub' h₀ h₁,← integral_sub' h₂ h₃,← integral_add (h₂.sub h₃) h₄,
    ← integral_add ((h₂.sub h₃).fun_add h₄) hi]
  exact integral_mono (h₀.sub h₁) (((h₂.sub h₃).fun_add h₄).fun_add hi)
    (fun v => aug_step M hf hd ho U v b hl ht ha)

end
end Secretary.General.Forecast.Rings
