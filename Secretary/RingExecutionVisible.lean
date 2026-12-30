import Secretary.RingBuyerBirth

/-! On each prefix the logged purchases are visible at the next
clock. Only the proposal coordinates need to be bounded by one. -/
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

open Payments

variable {M f} (u : Draws n)

theorem cacheAfter_step (M : Constraint n) (f : Objective n) (xs : List (Fin n)) (e : Fin n) :
    let s := (General.algorithm n).run M f u xs
    cacheAfter M f u (xs ++ [e]) = nextCache M f s.memory s.seen s.accepted e := by
  unfold cacheAfter
  rw [Rule.snoc (General.algorithm n) M f u xs e]
  rfl

def ProposalsBounded (u : Draws n) := ∀ i, u.1 (i,.inr 1) ≤ 1

theorem execution_tracks (hn : Nonnegative f) (hf : Submodular f)
    (hu : ProposalsBounded u) {xs : List (Fin n)} (hx : xs.Nodup) :
    let m := cacheAfter M f u xs
    m.coins = u ∧ ∀ p ∈ programLog M f u xs, start < p.1 ∧ m.birth p.2 ≤ horizon p.1 := by
  induction xs using List.reverseRecOn with
  | nil =>
    simp only [programLog,List.reverseRecOn_nil]
    exact ⟨rfl,by simp⟩
  | append_singleton xs e ih =>
    obtain ⟨hx,_,hd⟩ := List.nodup_append.mp hx
    obtain ⟨hc,ht⟩ := ih hx
    let s := (General.algorithm n).run M f u xs
    let m := cacheAfter M f u xs
    obtain ⟨hseen,h⟩ := execution_sound M f hn hf u xs hx
    have he : e ∉ s.seen := by
      rw [show s.seen = _ from hseen,List.mem_toFinset]
      exact fun h => hd e h e (by simp) rfl
    have h₁ : m.coins.1 (e,.inr 1) ≤ 1 := by rw [show m.coins = _ from hc]; exact hu e
    dsimp only
    rw [cacheAfter_step]
    constructor
    · let a := reply f s.memory s.seen s.accepted e
      obtain ⟨b,y,hy,_⟩ := h.step_save (e:=e) a
      change (nextCache M f m s.seen s.accepted e).coins = u
      unfold nextCache
      erw [hy]
      exact hc
    · intro p hp
      have hb : p ∈ programLog M f u xs ∨
          p = (m.clocks.headD 1,e) ∧ e ∈ (cacheAfter M f u (xs ++ [e])).purchases := by
        rw [programLog_snoc] at hp
        split at hp
        next h' =>
          rcases List.mem_append.mp hp with h | h
          · exact Or.inl h
          · exact Or.inr ⟨List.mem_singleton.mp h,h'⟩
        next => exact Or.inl hp
      rcases hb with hlog | ⟨rfl,hy⟩
      · have hi : p.2 ∈ m.purchases := by
          have hs := execution_stores M f hn hf u xs hx
          rw [show m.purchases = _ from hs.buyers.symm]
          exact List.mem_toFinset.mpr (List.mem_map_of_mem hlog)
        rw [nextCache_old h he hi]
        exact ht p hlog
      · rw [cacheAfter_step] at hy
        exact nextCache_new h he h₁ hy

theorem execution_visible (hn : Nonnegative f) (hf : Submodular f)
    (hu : ProposalsBounded u) {xs : List (Fin n)} (hx : xs.Nodup) {t : ℝ}
    (ht : t ∈ (cacheAfter M f u xs).clocks) :
    let m := cacheAfter M f u xs
    m.purchases ⊆ General.visible xs.toFinset m.birth t := by
  dsimp only
  obtain ⟨hs,h⟩ := execution_sound M f hn hf u xs hx
  intro i hi
  have h₁ : i ∈ xs.toFinset := hs ▸ h.subset hi
  have hb : i ∈ bought (programLog M f u xs) :=
    (execution_stores M f hn hf u xs hx).buyers.symm ▸ hi
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
  have htime := (program_clock_order u hn hf hx (M:=M)).2 p hp _ ht
  have hv := ((execution_tracks u hn hf hu hx (M:=M)).2 p hp).2
  exact Finset.mem_filter.mpr ⟨h₁,hv.trans (min_le_min_right _ htime)⟩

theorem execution_head_mem (M : Constraint n) (hn : Nonnegative f) (hf : Submodular f)
    {xs : List (Fin n)} (hx : xs.Nodup) (hl : xs.length < n) :
    (cacheAfter M f u xs).clocks.headD 1 ∈ (cacheAfter M f u xs).clocks := by
  have hc := (program_clock_sublist u hn hf hx (M:=M)).1
  cases heq : (cacheAfter M f u xs).clocks with
  | nil => rw [heq,List.length_nil] at hc; omega
  | cons y ys => exact List.mem_cons_self

def TapeBounded (u : Draws n) := ∀ i, u.1 i ∈ Icc (0:ℝ) 1

theorem tapeBounded_ae (n : ℕ) : ∀ᵐ u ∂draws n, TapeBounded u := by
  let := Arrival.law_probability n
  let : IsProbabilityMeasure (volume.restrict (Icc (0:ℝ) 1)) := ⟨by simp⟩
  have h : ∀ᵐ c ∂Arrival.law n, ∀ i, c i ∈ Icc (0:ℝ) 1 :=
    ae_all_iff.mpr fun i =>
      (measurePreserving_eval (fun _ => volume.restrict (Icc (0:ℝ) 1)) i).quasiMeasurePreserving.ae
        (ae_restrict_mem measurableSet_Icc)
  exact Measure.quasiMeasurePreserving_fst.ae h

theorem clock_bounded (hn : Nonnegative f) (hf : Submodular f) (hu : TapeBounded u)
    {xs : List (Fin n)} (hx : xs.Nodup) {t : ℝ}
    (ht : t ∈ (cacheAfter M f u xs).clocks) : t ∈ Icc (0:ℝ) 1 := by
  have h := (program_clock_sublist u hn hf hx (M:=M)).2.subset (List.mem_append_right _ ht)
  simp only [Arrival.init,List.mem_mergeSort,List.mem_map] at h
  obtain ⟨i,_,rfl⟩ := h
  exact hu _

end
end Secretary.General.Forecast.Rings
