import Secretary.StopCurve

/-! Derivative of a binomial average and the drift between fixed stops. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n : ℕ} (f : Objective n)
open Residual (birthLaw unitBirth)
open Calendar (visible visible_mono)


theorem binomial_sum (p : ℝ) (m : ℕ) (g : ℕ → ℝ) :
    binomial p m g = ∑ T ∈ (range m).powerset, p^T.card * (1-p)^(m-T.card) * g T.card := by
  rw [binomial,sum_powerset,card_range]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_powersetCard j (range m) (fun b => p^b * (1-p)^(m-b) * g b),
    card_range,nsmul_eq_mul]
  ring

theorem binomial_succ (p : ℝ) (m : ℕ) (g : ℕ → ℝ) :
    binomial p (m+1) g =
      (1-p) * binomial p m g + p * binomial p m (fun j => g (j+1)) := by
  rw [binomial_sum,range_add_one,sum_powerset_insert (notMem_range_self),
    binomial_sum,binomial_sum,mul_sum,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro T h
    have hh : T.card ≤ m := (card_le_card (mem_powerset.mp h)).trans_eq (card_range _)
    rw [show m+1-T.card = m-T.card+1 by omega,pow_succ (1-p)]
    ring
  · refine sum_congr rfl fun T h => ?_
    have hm : m ∉ T := fun a => notMem_range_self ((mem_powerset.mp h) a)
    rw [card_insert_of_notMem hm,pow_succ p,Nat.add_sub_add_right]
    ring

theorem binomial_deriv (p : ℝ) (m : ℕ) (g : ℕ → ℝ) :
    HasDerivAt (fun x => binomial x m g)
      ((m : ℝ) * (binomial p (m-1) (fun j => g (j+1)) - binomial p (m-1) g)) p := by
  induction m generalizing g with
  | zero =>
    simpa [binomial] using hasDerivAt_const p (g 0)
  | succ m ih =>
    have h := (((hasDerivAt_const p (1:ℝ)).sub (hasDerivAt_id' p)).mul (ih g)).add
      ((hasDerivAt_id' p).mul (ih (fun j => g (j+1))))
    simp only [Pi.sub_apply] at h
    simp only [Nat.succ_sub_one,Nat.cast_succ]
    simp_rw [binomial_succ _ m g]
    convert h using 1
    cases m with
    | zero => simp; ring
    | succ r =>
      simp only [Nat.succ_sub_one,binomial_succ p r,Nat.cast_succ]
      ring

theorem thinning_deriv (v t : ℝ) (ht : 0 < t) (m : ℕ) (g : ℕ → ℝ) :
    HasDerivAt (fun x => binomial (v/x) m g)
      (m/t * (binomial (v/t) (m-1) g - binomial (v/t) m g)) t := by
  have h := (binomial_deriv (v/t) m g).comp t
    ((hasDerivAt_const t v).div (hasDerivAt_id' t) ht.ne')
  convert h using 1
  · rfl
  cases m with
  | zero => simp
  | succ r =>
    simp only [Nat.succ_sub_one,Nat.cast_succ,binomial_succ (v/t) r]
    field_simp
    ring

theorem curve_deriv (l : List Stop) (g : (ℝ → ℕ) → ℝ) (hg : depends l g) (m : ℕ)
    {t : ℝ} (ht : 0 < t) (hl : ∀ e ∈ l, e.time < t) :
    HasDerivAt (fun x => curve g x m)
      (m/t * (curve g t (m-1) - curve g t m)) t := by
  obtain ⟨v,hv,hvt,hs⟩ : ∃ v, 0 < v ∧ v < t ∧ ∀ e ∈ l, e.time ≤ v := by
    let S := insert 0 (l.map Stop.time).toFinset
    have hn : S.Nonempty := ⟨0,mem_insert_self ..⟩
    have hlt : S.max' hn < t := by
      apply (max'_lt_iff _ _).mpr
      intro s h
      rcases mem_insert.mp h with rfl|he
      · exact ht
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
      exact hl a ha
    obtain ⟨v,hv,hvt⟩ := exists_between hlt
    refine ⟨v,(le_max' S _ (mem_insert_self ..)).trans_lt hv,hvt,fun a h => ?_⟩
    exact (le_max' S _ (mem_insert_of_mem (List.mem_toFinset.mpr
      (List.mem_map_of_mem h)))).trans hv.le
  rw [curve_split l g hg (m-1) hv hvt.le hs,curve_split l g hg m hv hvt.le hs]
  apply (thinning_deriv v t ht m (curve g v)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hvt] with x hx
  exact curve_split l g hg m hv hx.le hs

end
end Secretary.RankStop
