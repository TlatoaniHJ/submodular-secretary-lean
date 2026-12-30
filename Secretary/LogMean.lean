import Secretary.LogTest

/-! Average bounded tests over marks, conditional on a birth calendar.
The schedule may itself be random and jointly observed by the test. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n m : ℕ} (M : Constraint n) (f : Objective n) (b : Fin n → ℝ)

def total (φ : Log n → ℝ) (l : List ℝ) (A : Items n) :=
  ∑ w, φ (run M f (visible b) l A w)

theorem total_cons (φ : Log n → ℝ) (s : ℝ) (l : List ℝ) (A : Items n) :
    total M f b φ (s::l) A = ∑ i : Fin n,
      if i ∈ roster M f A (visible b s) then
        total M f b (fun L => φ ((s,i)::L)) l (insert i A)
      else total M f b φ l A := by
  change (∑ w : Fin n × Marks n l, φ (run M f (visible b) (s::l) A w)) = _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ roster M f A (visible b s) <;> simp only [run,ring,hi,ite_true,ite_false,total]

theorem card_marks (l : List ℝ) : Fintype.card (Marks n l) = n^l.length := by
  induction l with
  | nil => exact (Fintype.card_unit.trans (pow_zero _).symm)
  | cons s l ih =>
    change Fintype.card (Fin n × Marks n l) = _
    rw [Fintype.card_prod,Fintype.card_fin,ih,List.length_cons,pow_succ,mul_comm]

def avg (φ : Log n → ℝ) (l : List ℝ) :=
  total M f b φ l ∅ / (Fintype.card (Marks n l) : ℝ)

def given (φ : Log n → ℝ) (s : ℝ) (m : ℕ) :=
  ∫ u, avg M f b φ (rings (schedule u) s) ∂birthLaw m

def mean (φ : Log n → ℝ) (s : ℝ) :=
  ∫ m, given M f b φ s m ∂poissonMeasure n

variable {Ω : Type} [MeasurableSpace Ω] {g : Ω → Log n → ℝ}
    {a : Ω → Fin m → ℝ} {c : Ω → Fin n → ℝ}

theorem total_meas (hc : Measurable c) (ha : Measurable a)
    (hg : ∀ {L : Ω → Log n}, Path L → Measurable (fun w => g w (L w)))
    (I : List (Fin m)) (A : Items n) :
    Measurable (fun w => total M f (c w) (g w) (I.map (a w)) A) := by
  induction I generalizing g A with
  | nil =>
    change Measurable (fun w => ∑ _ : Unit, g w [])
    simpa using hg .nil
  | cons j I ih =>
    simp only [List.map_cons,total_cons]
    apply Finset.measurable_sum
    intro i _
    have ht := (measurable_pi_apply j).comp ha
    exact Measurable.ite (hit_meas M f hc ht A i)
      (ih (g := fun w L => g w ((a w j,i) :: L)) (fun hl => hg (.cons i ht hl)) _)
      (ih hg A)

theorem avg_meas (hc : Measurable c) (ha : Measurable a)
    (hg : ∀ {L : Ω → Log n}, Path L → Measurable (fun w => g w (L w)))
    {s : Ω → ℝ} (hs : Measurable s) :
    Measurable (fun w => avg M f (c w) (g w) (rings (schedule (a w)) (s w))) := by
  let q := fun w => ((view (s w) (a w) (c w)).1,(view (s w) (a w) (c w)).2.1)
  let I := fun d : (Fin m × Fin m → Bool) × (Fin m → Bool) =>
    ((List.finRange m).mergeSort (fun i j => d.1 (i,j))).filter d.2
  let T := fun w i => time (a w i)
  have hT : Measurable T := Measurable.of_eval fun i =>
    (((measurable_pi_apply i).comp ha).sub_const _).exp
  have eq (w : Ω) : rings (schedule (a w)) (s w) = (I (q w)).map (T w) := by
    simp only [rings,schedule,order,List.filter_map]; rfl
  simp only [eq,avg,card_marks,List.length_map]
  have hv := measurable_view hs ha hc
  apply select_real q (hv.fst.prodMk hv.snd.fst)
    (fun d w => total M f (c w) (g w) ((I d).map (T w)) ∅ / (↑(n^(I d).length) : ℝ))
  intro d
  exact (total_meas M f hc hT hg _ _).div_const _

variable {B : ℝ} {φ : Log n → ℝ}

theorem avg_bound (h : Test B φ) (l : List ℝ) : ‖avg M f b φ l‖ ≤ B := by
  have hb := (norm_nonneg _).trans (h.2 [])
  unfold avg total
  by_cases hc : Fintype.card (Marks n l) = 0
  · simpa [hc]
  rw [norm_div,Real.norm_natCast]
  apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hc)).mpr
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (s := univ) (g := fun _ => B) fun w _ => h.2 _).trans
  simp [mul_comm]

theorem given_bound (h : Test B φ) (s : ℝ) (m : ℕ) : ‖given M f b φ s m‖ ≤ B :=
  mean_norm fun _ => avg_bound M f b h _

theorem mean_bound (h : Test B φ) (s : ℝ) : ‖mean M f b φ s‖ ≤ B :=
  mean_norm (given_bound M f b h s)

end
end Secretary.Master.History
