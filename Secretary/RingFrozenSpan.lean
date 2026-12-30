import Secretary.VisibleIntensity
import Secretary.Spanning

/-! The spanning time returned by the counted scan identifies exactly
the interval on which a proposed birth increases the visible rank,
including the constant-visibility portion after the freeze. -/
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

open Arrival
variable (S : Items n) (b : Fin n → ℝ) (e : Fin n) (t : ℝ)

def frozenSpan : ℝ :=
  sigma M (insert e S) e b t (General.visible S b t)

def rankIntensity (y : ℝ) : ℝ :=
  speed y * M.rank (General.visible S b y)

def rankIntegral : ℝ := ∫ y in start..t, rankIntensity M S b y

theorem frozenSpan_le : frozenSpan M S b e t ≤ t :=
  sigma_le _ _ _ _ _ _ fun _ hi => (Finset.mem_filter.mp hi).2.trans (min_le_left _ _)

theorem frozenSpan_time : frozenSpan M S b e t = t ∨ frozenSpan M S b e t ≤ freeze := by
  unfold frozenSpan sigma
  rcases span_mem M (insert e S) e b t (Arrival.ordered (General.visible S b t) (-b)) ∅ with h|⟨i,hi,h⟩
  · exact Or.inl h
  exact Or.inr (h.le.trans ((Finset.mem_filter.mp ((ordered_mem _ _ _).mp hi)).2.trans
    (min_le_right _ _)))

theorem rankIntensity_int : FiniteInt (rankIntensity M S b) := by
  have h : Monotone (fun y => (M.rank (General.visible S b y) : ℝ)) := by
    intro x y h
    apply Nat.cast_le.mpr
    apply M.rank_mono
    exact fun i hi => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,
      (Finset.mem_filter.mp hi).2.trans (horizon_mono h)⟩
  exact h.intervalIntegrable.continuousOn_mul speed_cont

variable {S e t} {y β : ℝ}

theorem frozenSpan_rank (he : e ∉ S) (hi : M.indep {e} = true) (hy : y < t) :
    M.rank (insert e (General.visible S b y)) =
      M.rank (General.visible S b y) + if y < frozenSpan M S b e t then 1 else 0 := by
  have sub : General.visible S b t ⊆ S := Finset.filter_subset _ _
  have h := sigma_rank M (insert e S) e b t (General.visible S b t) (horizon y)
    ((min_le_left y freeze).trans_lt hy) (fun h => he (sub h)) (sub.trans (Finset.subset_insert _ _))
    (Finset.mem_insert_self _ _) hi
  have hs : (General.visible S b t).filter (fun i => b i ≤ horizon y) = General.visible S b y := by
    ext i
    simp only [General.visible,Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans (horizon_mono hy.le)⟩,h.2⟩⟩
  have hiff : horizon y < frozenSpan M S b e t ↔ y < frozenSpan M S b e t := by
    rcases frozenSpan_time M S b e t with hx|hx
    · rw [hx]
      exact iff_of_true ((min_le_left _ _).trans_lt hy) hy
    rw [horizon,min_lt_iff,or_iff_left hx.not_gt]
  change M.rank (insert e _) = _ + if horizon y < frozenSpan M S b e t then 1 else 0 at h
  simp only [hs,hiff] at h
  exact h

theorem visible_insert (he : e ∉ S) (β y : ℝ) :
    General.visible (insert e S) (Function.update b e β) y =
      if β ≤ horizon y then insert e (General.visible S b y) else General.visible S b y := by
  ext i
  by_cases hi : i = e
  · subst i
    split <;> simp_all [General.visible]
  split <;> simp [General.visible,hi]

theorem rankIntensity_diff (he : e ∉ S) (hi : M.indep {e} = true)
    (hb : β ≤ horizon t) (hy : y < t) :
    rankIntensity M (insert e S) (Function.update b e β) y - rankIntensity M S b y =
      if β ≤ y ∧ y < frozenSpan M S b e t then speed y else 0 := by
  have h : β ≤ horizon y ↔ β ≤ y :=
    le_min_iff.trans (and_iff_left (hb.trans (min_le_right _ _)))
  simp only [rankIntensity,visible_insert b he,h]
  split
  next hβ =>
    rw [frozenSpan_rank M b he hi hy]
    split <;> simp_all
    ring
  next hβ => simp [hβ]

theorem rankIntegral_diff (he : e ∉ S) (hi : M.indep {e} = true)
    (ht : t ∈ Icc start 1) (hb : β ≤ horizon t) :
    rankIntegral M (insert e S) (Function.update b e β) t - rankIntegral M S b t =
      ∫ y in max start β..max (max start β) (frozenSpan M S b e t), speed y := by
  let a := max start β
  let v := max a (frozenSpan M S b e t)
  have ha : start ≤ a := le_max_left _ _
  have hb' : β ≤ a := le_max_right _ _
  have hv : a ≤ v := le_max_left _ _
  have hvt : v ≤ t := max_le (max_le ht.1 (hb.trans (min_le_left _ _))) (frozenSpan_le ..)
  let g := fun y => rankIntensity M (insert e S) (Function.update b e β) y - rankIntensity M S b y
  have h₁ := rankIntensity_int M (insert e S) (Function.update b e β)
  have h₂ := rankIntensity_int M S b
  have hg : FiniteInt g := h₁.sub h₂
  have h₀ : (∫ y in start..a, g y) = 0 := by
    rw [← intervalIntegral.integral_zero (a:=start) (b:=a) (μ:=volume) (E:=ℝ)]
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le ha]
    intro y hy
    have hy' : ¬β ≤ y := fun h => hy.2.not_ge (max_le hy.1.le h)
    exact (rankIntensity_diff M b he hi hb (hy.2.trans_le (hv.trans hvt))).trans
      (ite_eq_right fun h => hy' h.1)
  have hmid : (∫ y in a..v, g y) = ∫ y in a..v, speed y := by
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le hv]
    intro y hy
    exact (rankIntensity_diff M b he hi hb (hy.2.trans_le hvt)).trans (ite_eq_left
      ⟨hb'.trans hy.1.le,(lt_max_iff.mp hy.2).resolve_left hy.1.not_gt⟩)
  have hend : (∫ y in v..t, g y) = 0 := by
    rw [← intervalIntegral.integral_zero (a:=v) (b:=t) (μ:=volume) (E:=ℝ)]
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le hvt]
    intro y hy
    exact (rankIntensity_diff M b he hi hb hy.2).trans (ite_eq_right fun h =>
      h.2.not_ge ((le_max_right a _).trans hy.1.le))
  have hr := subregion le_rfl ht.2 ht.1
  rw [rankIntegral,rankIntegral,← intervalIntegral.integral_sub (h₁.mono_set hr) (h₂.mono_set hr)]
  change (∫ y in start..t, g y) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg.mono_set (subregion le_rfl ((hv.trans hvt).trans ht.2) ha))
      (hg.mono_set (subregion ha ht.2 (hv.trans hvt))),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hg.mono_set (subregion ha (hvt.trans ht.2) hv))
      (hg.mono_set (subregion (ha.trans hv) ht.2 hvt)),h₀,hmid,hend,zero_add,add_zero]

def frozenChance (M : Constraint n) (S : Items n) (b : Fin n → ℝ) (e : Fin n) (t β : ℝ) :=
  factor (max start β) / factor (max (max start β) (frozenSpan M S b e t))

theorem frozenChance_eq (he : e ∉ S) (hi : M.indep {e} = true)
    (ht : t ∈ Icc start 1) (hb : β ≤ horizon t) :
    Real.exp (-rankIntegral M (insert e S) (Function.update b e β) t) =
      Real.exp (-rankIntegral M S b t) * frozenChance M S b e t β := by
  have h := rankIntegral_diff M b he hi ht hb
  have hv := (max_le (max_le ht.1 (hb.trans (min_le_left _ _))) (frozenSpan_le M S b e t))
  rw [sub_eq_iff_eq_add'.mp h,neg_add,Real.exp_add,
    no_point (le_max_left _ _) (le_max_left _ _) (hv.trans ht.2)]
  rfl

end
end Secretary.General.Forecast.Rings
