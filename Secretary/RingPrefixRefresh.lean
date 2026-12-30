import Secretary.RingCountedRefresh

/-! The starting conditions of the gap equation hold along every
distinct-label prefix of the program, almost surely in its private law. -/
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


structure CacheTime (m : Data n) (S : Items n) : Prop where
  started : start ≤ m.previous
  ordered : ∀ t ∈ m.clocks, m.previous ≤ max start t
  sorted : m.clocks.Pairwise (· ≤ ·)
  births : m.previous < freeze → ∀ i ∈ S, m.birth i ≤ m.previous

variable {M f} {m : Data n} {S out : Items n} {e : Fin n}

theorem nextCache_clock (h : Sound M f m S out) (e : Fin n) :
    let r := nextCache M f m S out e
    r.previous = max start (m.clocks.headD 1) ∧ r.clocks = m.clocks.tail := by
  obtain ⟨b,y,hy,_⟩ := h.step_save (e:=e) (reply f m S out e)
  dsimp only [nextCache]
  rw [hy]
  exact ⟨rfl,rfl⟩

theorem nextCache_before (h : Sound M f m S out) (he : e ∉ S)
    (hd : TapeBounded m.coins) (hp : m.previous < freeze)
    (hb : ∀ i ∈ S, m.birth i ≤ m.previous)
    (ht : m.previous ≤ max start (m.clocks.headD 1))
    (hf : max start (m.clocks.headD 1) < freeze) :
    ∀ i ∈ insert e S, (nextCache M f m S out e).birth i ≤ max start (m.clocks.headD 1) := by
  intro i hi
  have hlo := start_lt.1.le
  by_cases h₀ : m.clocks.headD 1 ≤ start
  · simp only [nextCache,General.step,ite_eq_left h₀,Test.run,General.save]
    by_cases h' : i = e
    · rw [h',Function.update_self]; exact le_max_right _ _
    rw [Function.update_of_ne h']
    exact (hb i ((Finset.mem_insert.mp hi).resolve_left h')).trans ht
  have h₁ := lt_of_not_ge h₀
  have h₂ := (le_max_right _ _).trans_lt hf
  rw [nextCache_late M f out he h₁,trial_birth _ h he,beforeTests_early _ h e hp h₂.le]
  by_cases h' : i = e
  · rw [h',Function.update_self]
    split
    · exact (mul_le_of_le_one_right (hor_mem h₁.le).1 (hd (e,.inr 1)).2).trans
        ((min_le_left _ _).trans (le_max_right _ _))
    · exact le_max_right _ _
  rw [Function.update_of_ne h',Master.History.batch_apply]
  split
  · exact (mul_le_of_le_one_right (hlo.trans h₁.le) (hd (e,.inl i)).2).trans (le_max_right _ _)
  · exact (hb i ((Finset.mem_insert.mp hi).resolve_left h')).trans ht

theorem CacheTime.next (h : CacheTime m S) (hs : Sound M f m S out)
    (he : e ∉ S) (hd : TapeBounded m.coins) (hc : m.clocks.headD 1 ∈ m.clocks) :
    CacheTime (nextCache M f m S out e) (insert e S) := by
  obtain ⟨hp,ht⟩ := nextCache_clock hs e
  have hh := h.ordered _ hc
  constructor
  · rw [hp]; exact le_max_left _ _
  · rw [hp,ht]
    have ho := h.sorted
    cases heq : m.clocks with
    | nil => simp
    | cons t ts =>
      rw [heq] at ho
      exact fun u hu => max_le_max le_rfl ((List.pairwise_cons.mp ho).1 u hu)
  · rw [ht]; exact h.sorted.sublist (List.tail_sublist _)
  · rw [hp]
    intro hf
    have hprec := hh.trans_lt hf
    exact nextCache_before hs he hd hprec (h.births hprec) hh hf

theorem execution_cacheTime (M : Constraint n) (hn : Nonnegative f) (hf : Submodular f)
    {d : Draws n} (hd : TapeBounded d) {xs : List (Fin n)} (hx : xs.Nodup) :
    CacheTime (cacheAfter M f d xs) xs.toFinset := by
  induction xs using List.reverseRecOn with
  | nil =>
    refine ⟨le_rfl,fun _ _ => le_max_left _ _,?_,by simp⟩
    change (Arrival.init d.1 (f ∅)).clocks.Pairwise (· ≤ ·)
    simpa only [Arrival.init,decide_eq_true_eq] using
      List.pairwise_mergeSort (le:=fun a b : ℝ => decide (a ≤ b))
        (by simp only [decide_eq_true_eq]; exact fun _ _ _ => le_trans)
        (by simp only [Bool.or_eq_true,decide_eq_true_eq]; exact le_total)
        ((List.finRange n).map fun i => d.1 (i,.inr 0))
  | append_singleton xs e ih =>
    have hlen := hx.length_le_card
    simp only [List.length_append,List.length_singleton,Fintype.card_fin] at hlen
    obtain ⟨hx,_,hh⟩ := List.nodup_append.mp hx
    have he : e ∉ xs.toFinset := fun hi => hh e (List.mem_toFinset.mp hi) e (by simp) rfl
    have hc := (execution_tracks d hn hf (fun i => (hd (i,.inr 1)).2) hx (M:=M)).1
    have hd' : TapeBounded (cacheAfter M f d xs).coins := hc.symm ▸ hd
    obtain ⟨hseen,hs⟩ := execution_sound M f hn hf d xs hx
    rw [hseen] at hs
    rw [cacheAfter_step,hseen,show (xs ++ [e]).toFinset = insert e xs.toFinset by simp]
    exact (ih hx).next hs he hd' (execution_head_mem d M hn hf hx hlen)

theorem execution_frozen_visible (M : Constraint n) (hn : Nonnegative f) (hf : Submodular f)
    {d : Draws n} (hd : TapeBounded d) {xs : List (Fin n)} (hx : xs.Nodup) :
    let m := cacheAfter M f d xs
    m.purchases ⊆ General.visible xs.toFinset m.birth freeze := by
  dsimp only
  intro i hi
  obtain ⟨hs,h⟩ := execution_sound M f hn hf d xs hx
  have h₁ : i ∈ xs.toFinset := hs ▸ h.subset hi
  have hb : i ∈ Payments.bought (programLog M f d xs) :=
    (execution_stores M f hn hf d xs hx).buyers.symm ▸ hi
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
  have hv := ((execution_tracks d hn hf (fun i => (hd (i,.inr 1)).2) hx (M:=M)).2 p hp).2
  exact Finset.mem_filter.mpr ⟨h₁,hv.trans (by simp [horizon])⟩

theorem prefix_refresh (hn : Nonnegative f) (hf : Submodular f)
    {d : Draws n} (hd : TapeBounded d) {xs : List (Fin n)} (hx : xs.Nodup)
    (e : Fin n) {t : ℝ} (ht : (cacheAfter M f d xs).previous < t)
    {X : RaceRow n → ℝ} {B : ℝ} (hm : Measurable X) (hB : ∀ c, ‖X c‖ ≤ B) :
    let m := cacheAfter M f d xs
    let S := xs.toFinset
    let o := outAfter M f d xs
    let D := refreshDrift M (zeroed f) S (m.purchases,m.positive) (readBirths S X)
    IntervalIntegrable (fun s => countedAverage M f m S o e s (D s)) volume m.previous t ∧
      countedAverage M f m S o e t X - readBirths S X m.birth =
        ∫ s in m.previous..t, countedAverage M f m S o e s (D s) := by
  obtain ⟨hs,h⟩ := execution_sound M f hn hf d xs hx
  rw [hs] at h
  have hc := execution_cacheTime M hn hf hd hx
  exact counted_refresh e h hc.started ht (execution_frozen_visible M hn hf hd hx) hc.births hm hB

end
end Secretary.General.Forecast.Rings
