import Secretary.RingMatch

/-! Agreement before the first purchase of a label and the resulting
comparison of the capped scores. -/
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

def Growing (l : Record n) := l.Pairwise fun a b => a.1 ⊆ b.1

theorem growing_marks (z : Seeds n) (l : List (Slot n)) (h : l.Pairwise (earlier z)) :
    Growing (marks z l) := List.pairwise_map.mpr (h.imp fun ht => shown_mono z ht)

theorem Growing.snoc {l : Record n} {a : Items n × Fin n} (h : Growing (l ++ [a])) :
    Growing l ∧ ∀ p ∈ l, p.1 ⊆ a.1 := by
  rw [Growing,List.pairwise_append] at h
  exact ⟨h.1,fun p hp => h.2.2 p hp _ (by simp)⟩

theorem serve_grows (q : State n) (a : Items n × Fin n) :
    q.1 ⊆ (serve M f q a).1 ∧ q.2 ⊆ (serve M f q a).2 := by
  unfold serve purchase
  split_ifs <;> simp

theorem run_valid {l : Record n} (h : Growing l) {T : Items n} (ht : ∀ a ∈ l, a.1 ⊆ T) :
    Valid M (runList M f l) ∧ (runList M f l).1 ⊆ T := by
  induction l using List.reverseRecOn generalizing T with
  | nil => exact ⟨⟨Finset.Subset.rfl,M.empty⟩,empty_subset _⟩
  | append_singleton l a ih =>
    obtain ⟨hv,hs⟩ := ih h.snoc.1 h.snoc.2
    have hx := ht a (by simp)
    rw [run_snoc,serve]
    split
    next ha =>
      have hp := purchase_valid M f hv hs a.2
      exact ⟨hp.1,hp.2.trans (insert_subset (hx ha) (hs.trans hx))⟩
    exact ⟨hv,hs.trans hx⟩

theorem sync {l : Record n} (h : Growing l) (x : Fin n) (hx : x ∉ (runList M f l).1) :
    shadow M f x l = runList M f l := by
  induction l using List.reverseRecOn with
  | nil => simp [shadow,omitLabel,reassign,runList]
  | append_singleton l a ih =>
    obtain ⟨S,i⟩ := a
    rw [run_snoc] at hx
    have hn : x ∉ (runList M f l).1 := fun hh => hx ((serve_grows M f _ _).1 hh)
    have hv := run_valid M f h.snoc.1 h.snoc.2
    have hs : (runList M f l).1 ⊆ S.erase x :=
      fun j hj => mem_erase.mpr ⟨fun he => hn (he ▸ hj),hv.2 hj⟩
    rw [shadow_snoc,run_snoc,ih h.snoc.1 hn]
    exact (serve_sync M f x hv.1 hs i hx).symm

variable {f}

theorem gain_mono (hf : Submodular f) {A B : Items n} (hs : A ⊆ B) (x : Fin n) :
    gain f B x ≤ gain f A x :=
  max_le (le_max_left _ _) (gain_le hf hs x)

theorem spent (hf : Submodular f) (l : Record n) (x : Fin n) (hx : x ∈ (runList M f l).1) :
    gain f (runList M f l).2 x = 0 := by
  induction l using List.reverseRecOn with
  | nil => exact (notMem_empty x hx).elim
  | append_singleton l a ih =>
    rw [run_snoc] at hx ⊢
    by_cases ho : x ∈ (runList M f l).1
    · exact le_antisymm ((gain_mono hf (serve_grows M f _ _).2 x).trans_eq (ih ho))
        (le_max_left _ _)
    unfold serve purchase at hx ⊢
    split at * <;> try contradiction
    split at * <;> try contradiction
    simp only [*,↓reduceIte]
    have he : x = a.2 := (mem_insert.mp hx).resolve_right ho
    subst x
    split
    · simp [gain]
    next ht => exact max_eq_left (sub_nonpos.mpr (le_of_not_gt ht))

variable (f) (d : Fin n → ℝ)

def capped (q : State n) (x : Fin n) := min (d x) (gain f q.2 x)

def gap (l : Record n) (x : Fin n) :=
  capped f d (shadow M f x l) x - capped f d (runList M f l) x

variable {f d}

theorem gap_nonneg (hf : Submodular f) (hd : ∀ i, 0 ≤ d i) {l : Record n}
    (h : Growing l) (x : Fin n) : 0 ≤ gap M f d l x := by
  by_cases hx : x ∈ (runList M f l).1
  · rw [gap,capped,capped,spent M hf l x hx,min_eq_right (hd x),sub_zero]
    exact le_min (hd x) (le_max_left _ _)
  rw [gap,sync M f h x hx,sub_self]

theorem new_buyer {q : State n} {S : Items n} {x i : Fin n}
    (ho : x ∉ q.1) (hx : x ∈ (serve M f q (S,i)).1) :
    x = i ∧ f (serve M f q (S,i)).2 - f q.2 = gain f q.2 x := by
  simp only [serve,purchase] at hx ⊢
  split at * <;> try contradiction
  split at * <;> try contradiction
  simp only [*,↓reduceIte]
  have he : x = i := (mem_insert.mp hx).resolve_right ho
  subst x
  refine ⟨rfl,?_⟩
  split
  next ht => exact (max_eq_right (sub_nonneg.mpr ht.le)).symm
  next ht => rw [sub_self,gain,max_eq_left (sub_nonpos.mpr (le_of_not_gt ht))]

theorem serve_le (q : State n) (a : Items n × Fin n) : f q.2 ≤ f (serve M f q a).2 := by
  unfold serve purchase
  split_ifs <;> first | exact le_rfl | assumption | exact le_of_lt (by assumption)

theorem gap_step (hf : Submodular f) (hd : ∀ i, 0 ≤ d i) {l : Record n}
    {S : Items n} {i : Fin n} (h : Growing (l ++ [(S,i)])) (x : Fin n) :
    gap M f d (l ++ [(S,i)]) x ≤ gap M f d l x +
      if x = i then min (d i) (f (runList M f (l ++ [(S,i)])).2 - f (runList M f l).2) else 0 := by
  have hg : capped f d (shadow M f x (l ++ [(S,i)])) x ≤ capped f d (shadow M f x l) x := by
    rw [shadow_snoc]
    exact min_le_min le_rfl (gain_mono hf (serve_grows M f _ _).2 x)
  have hp : 0 ≤ (if x = i then min (d i)
      (f (runList M f (l ++ [(S,i)])).2 - f (runList M f l).2) else 0) := by
    rw [run_snoc]
    split
    · exact le_min (hd _) (sub_nonneg.mpr (serve_le M _ _))
    exact le_rfl
  by_cases hx : x ∈ (runList M f (l ++ [(S,i)])).1
  · have he : capped f d (runList M f (l ++ [(S,i)])) x = 0 := by
      rw [capped,spent M hf _ x hx,min_eq_right (hd x)]
    by_cases ho : x ∈ (runList M f l).1
    · have he' : capped f d (runList M f l) x = 0 := by
        rw [capped,spent M hf _ x ho,min_eq_right (hd x)]
      rw [gap,gap,he,he',sub_zero,sub_zero]
      exact hg.trans (le_add_of_nonneg_right hp)
    rw [run_snoc] at hx
    obtain ⟨rfl,he'⟩ := new_buyer M ho hx
    rw [gap,gap,he,sub_zero,ite_eq_left rfl,run_snoc,he',← capped,sub_add_cancel]
    exact hg
  rw [gap,sync M f h x hx,sub_self]
  exact add_nonneg (gap_nonneg M hf hd h.snoc.1 x) hp

theorem total_gap_step (hf : Submodular f) (hd : ∀ i, 0 ≤ d i) {l : Record n}
    {S : Items n} {i : Fin n} (h : Growing (l ++ [(S,i)])) :
    let q := runList M f l
    let r := runList M f (l ++ [(S,i)])
    f q.2 - ∑ x, gap M f d l x ≤
      f r.2 - ∑ x, gap M f d (l ++ [(S,i)]) x - extra f d q r i := by
  have hu := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => gap_step M hf hd h x)
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _)] at hu
  dsimp only [extra]
  rcases le_total (d i) (f (runList M f (l ++ [(S,i)])).2 - f (runList M f l).2) with ha|ha
  · rw [min_eq_left ha] at hu
    rw [max_eq_right (sub_nonneg.mpr ha)]
    linarith only [hu]
  rw [min_eq_right ha] at hu
  rw [max_eq_left (sub_nonpos.mpr ha)]
  linarith only [hu]

end
end Secretary.General.Forecast.Rings
