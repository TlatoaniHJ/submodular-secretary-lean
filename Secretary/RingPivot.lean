import Secretary.RingCorrection
import Secretary.Contract

/-! Diminishing returns for the rank area as a function of the visible set. -/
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
variable (d : Fin n → ℝ) {S T : Items n} {q : State n} {x : Fin n}

theorem rank_int_any (hq : Valid M q) (hd : ∀ i, 0 ≤ d i) (S : Items n) :
    Integrable (fun u => (rank M f d S q u : ℝ)) volume := by
  have ha : (S ∪ q.1) \ q.1 = S \ q.1 := by ext i; simp; tauto
  simpa only [rank,ha] using rank_int M f d hq (subset_union_right (s₁:=S)) hd

theorem area_mono (hq : Valid M q) (hd : ∀ i, 0 ≤ d i) (h : S ⊆ T) :
    area M f d S q ≤ area M f d T q := by
  apply integral_mono (rank_int_any M f d hq hd S) (rank_int_any M f d hq hd T)
  intro u
  exact Nat.cast_le.mpr (Nat.sub_le_sub_right (M.rank_mono (union_subset_union
    Finset.Subset.rfl (filter_subset_filter _ (sdiff_subset_sdiff h Finset.Subset.rfl)))) _)

def layer (q : State n) (S : Items n) (u : ℝ) :=
  q.1 ∪ high f d q.2 (S \ q.1) u

theorem layer_union (q : State n) (S T : Items n) (u : ℝ) :
    layer f d q (S ∪ T) u = layer f d q S u ∪ layer f d q T u := by
  ext i
  simp only [layer,high,Finset.mem_union,Finset.mem_filter,Finset.mem_sdiff]
  tauto

theorem rank_increment (hq : Valid M q) (h : S ⊆ T) (U : Items n) (u : ℝ) :
    rank M f d (T ∪ U) q u + rank M f d S q u ≤
      rank M f d (S ∪ U) q u + rank M f d T q u := by
  have hl (Y : Items n) := M.rank_lower q.1 (layer f d q Y u) hq.2 subset_union_left
  have he (Y : Items n) : rank M f d Y q u = M.rank (layer f d q Y u) - q.1.card := rfl
  have hm : layer f d q S u ⊆ layer f d q T u :=
    union_subset_union Finset.Subset.rfl (filter_subset_filter _ (sdiff_subset_sdiff h Finset.Subset.rfl))
  have hc := M.rank_increment hm (layer f d q U u)
  rw [← layer_union,← layer_union] at hc
  simp only [he]
  have h₁ := hl (T ∪ U)
  have h₂ := hl S
  omega

theorem area_increment (hq : Valid M q) (hd : ∀ i, 0 ≤ d i) (h : S ⊆ T) (x : Fin n) :
    area M f d (insert x T) q - area M f d T q ≤
      area M f d (insert x S) q - area M f d S q := by
  suffices area M f d (insert x T) q + area M f d S q ≤
      area M f d (insert x S) q + area M f d T q by linarith only [this]
  have hi := rank_int_any M f d hq hd
  unfold area
  rw [← integral_add (hi _) (hi _),← integral_add (hi _) (hi _)]
  apply integral_mono ((hi _).add (hi _)) ((hi _).add (hi _))
  intro u
  have he := rank_increment M f d hq h {x} u
  rw [Finset.union_singleton,Finset.union_singleton] at he
  simp only [Pi.add_apply]
  exact_mod_cast he

def pivot (S : Items n) (q : State n) (x : Fin n) :=
  max 0 (area M f d (insert x S) q - area M f d (S.erase x) q)

theorem pivot_eq (hq : Valid M q) (hd : ∀ i, 0 ≤ d i) (S : Items n) (x : Fin n) :
    pivot M f d S q x = area M f d (insert x S) q - area M f d (S.erase x) q :=
  max_eq_right (sub_nonneg.mpr (area_mono M f d hq hd
    ((erase_subset x S).trans (subset_insert _ _))))

theorem pivots_born (hq : Valid M q) (hd : ∀ i, 0 ≤ d i)
    (h : T ⊆ S) : ∑ i ∈ T, pivot M f d S q i ≤ area M f d T q := by
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact integral_nonneg fun _ => Nat.cast_nonneg _
  | @insert i T hi ih =>
    obtain ⟨his,ht⟩ := Finset.insert_subset_iff.mp h
    have he := area_increment M f d hq hd (show T ⊆ S.erase i from
      fun j hj => mem_erase.mpr ⟨fun h => hi (h ▸ hj),ht hj⟩) i
    rw [insert_erase his] at he
    rw [Finset.sum_insert hi,pivot_eq M f d hq hd S i,Finset.insert_eq_of_mem his]
    exact (add_le_add he (ih ht)).trans_eq (sub_add_cancel _ _)

theorem pivots_late (hq : Valid M q) (hd : ∀ i, 0 ≤ d i) (S T : Items n) :
    area M f d (S ∪ T) q ≤ area M f d S q + ∑ i ∈ T, pivot M f d S q i := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have he := area_increment M f d hq hd
      ((erase_subset i S).trans (subset_union_left (s₂:=T))) i
    rw [Finset.insert_erase_eq_insert] at he
    rw [Finset.union_insert,Finset.sum_insert hi,pivot_eq M f d hq hd S i]
    linarith only [he,ih]

theorem pivot_bound (hq : Valid M q) (hd : ∀ i, 0 ≤ d i) (S : Items n) (x : Fin n) :
    pivot M f d S q x ≤ max 0 (gain f q.2 x - d x) := by
  have he := area_increment M f d hq hd (empty_subset (S.erase x)) x
  rw [Finset.insert_erase_eq_insert] at he
  rw [pivot_eq M f d hq hd]
  refine he.trans ((sub_le_self _ (show 0 ≤ area M f d ∅ q from
    integral_nonneg fun _ => Nat.cast_nonneg _)).trans ?_)
  have hh : max 0 (gain f q.2 x - d x) = prize f d q.2 {x} := by simp [prize]
  change area M f d {x} q ≤ _
  rw [hh,← massAt_integral]
  apply integral_mono (rank_int_any M f d hq hd _) (massAt_int ..)
  intro u
  have hs : q.1 ∪ high f d q.2 ({x} \ q.1) u ⊆ q.1 ∪ high f d q.2 {x} u :=
    union_subset_union Finset.Subset.rfl (filter_subset_filter _ sdiff_subset)
  have hr := M.rank_mono hs
  have hi : M.rank q.1 ≤ q.1.card := by
    have hb := (Arrival.nominee_basis M q.1 ∅ q.1 (fun _ => 0)
      (empty_subset _) Finset.Subset.rfl M.empty).2.1
    rw [← hb.card]
    exact Finset.card_le_card hb.1
  unfold rank massAt
  apply Nat.cast_le.mpr
  by_cases hu : u ∈ Ioc (d x) (gain f q.2 x)
  · have ht := M.rank_insert_le q.1 x
    simp only [high,Finset.filter_singleton,hu,↓reduceIte,Finset.union_singleton,
      Finset.card_singleton] at hr ⊢
    omega
  simp only [high,Finset.filter_singleton,hu,↓reduceIte,Finset.union_empty,Finset.card_empty] at hr ⊢
  omega

end
end Secretary.General.Forecast.Rings
