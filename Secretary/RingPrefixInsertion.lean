import Secretary.RingUnseenCoins

/-! The birth insertion formula on a prefix of the actual counted
algorithm. Only the arriving label's proposal and acceptance coordinates
are resampled. All refresh coordinates are fixed. -/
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


def prefixTime (d : Draws n) (xs : List (Fin n)) :=
  (cacheAfter M f d xs).clocks.headD 1

def prefixBirth (d : Draws n) (xs : List (Fin n)) (e : Fin n) :=
  let m := cacheAfter M f d xs
  beforeTests M m xs.toFinset e (prefixTime M f d xs)
    (reply f m xs.toFinset (outAfter M f d xs) e)

variable {M f} {xs : List (Fin n)} {e : Fin n}

theorem redraw_result (hn : Nonnegative f) (hf : Submodular f) (d : Draws n)
    (hx : xs.Nodup) (he : e ∉ xs) (ht : start < prefixTime M f d xs) (u v : ℝ) :
    cacheAfter M f (redraw e u v d) (xs ++ [e]) =
      trial M f (cacheAfter M f d xs) xs.toFinset (outAfter M f d xs) e
        (prefixTime M f d xs) (prefixBirth M f d xs e) u v := by
  let m := cacheAfter M f d xs
  let o := outAfter M f d xs
  let S := xs.toFinset
  let t := prefixTime M f d xs
  let a := reply f m S o e
  obtain ⟨hm,ho,_⟩ := redraw_prefix (M:=M) e u v hn hf d hx he
  have hs : e ∉ S := fun h => he (List.mem_toFinset.mp h)
  rw [(prefix_decision (M:=M) hn hf (redraw e u v d) hx e).1,hm,ho]
  change nextCache M f (trialData m e u v) S o e = _
  rw [nextCache_late M f o hs (m:=trialData m e u v) ht,trial_id]
  have ha : reply f (trialData m e u v) S o e = a := rfl
  have hc : (trialData m e u v).clocks.headD 1 = t := rfl
  rw [ha,hc,redraw_refresh]
  rfl

theorem redraw_log (hn : Nonnegative f) (hf : Submodular f) (d : Draws n)
    (hx : xs.Nodup) (he : e ∉ xs) (u v : ℝ) :
    let r := cacheAfter M f (redraw e u v d) (xs ++ [e])
    let l := programLog M f d xs
    programLog M f (redraw e u v d) (xs ++ [e]) =
      if e ∈ r.purchases then l ++ [(prefixTime M f d xs,e)] else l := by
  obtain ⟨hm,_,hl⟩ := redraw_prefix (M:=M) e u v hn hf d hx he
  unfold cacheAfter at hm
  rw [programLog_snoc,hl,hm]
  rfl

theorem prefix_insert (hn : Nonnegative f) (hf : Submodular f) (d : Draws n)
    (hd : TapeBounded d) (hx : xs.Nodup) (he : e ∉ xs)
    (ht : start < prefixTime M f d xs) (X : (Fin n → ℝ) → Calendar.Log n → ℝ) :
    let l := programLog M f d xs
    let t := prefixTime M f d xs
    let b := prefixBirth M f d xs e
    let reject := X (Function.update b e t) l
    birthWeight M (zeroed f) xs.toFinset b t l *
      (∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1,
        X (cacheAfter M f (redraw e u v d) (xs ++ [e])).birth
          (programLog M f (redraw e u v d) (xs ++ [e])) - reject) =
      speed t * ∫ β in (0:ℝ)..horizon t,
        birthWeight M (zeroed f) (insert e xs.toFinset) (Function.update b e β)
          t (l ++ [(t,e)]) * (X (Function.update b e β) (l ++ [(t,e)]) - reject) := by
  let m := cacheAfter M f d xs
  let o := outAfter M f d xs
  let S := xs.toFinset
  let t := prefixTime M f d xs
  let b := prefixBirth M f d xs e
  let l := programLog M f d xs
  have hlen : xs.length < n := by
    have h := (List.nodup_cons.mpr ⟨he,hx⟩).length_le_card
    rw [List.length_cons,Fintype.card_fin] at h
    exact h
  have hc := execution_head_mem d M hn hf hx hlen
  have ht' : t ∈ Icc start 1 := ⟨ht.le,(clock_bounded d hn hf hd hx hc).2⟩
  have hv := execution_visible d hn hf (fun i => (hd (i,.inr 1)).2) hx hc
  have hv' : m.purchases ⊆ General.visible S b t :=
    refreshed_visible M hv e (reply f m S o e)
  have he' : e ∉ S := fun h => he (List.mem_toFinset.mp h)
  obtain ⟨hseen,h⟩ := execution_sound M f hn hf d xs hx
  have hs := execution_stores M f hn hf d xs hx
  dsimp only at hs
  rw [hseen] at h hs
  have h₀ := trial_change b h hs hv' he' ht' (program_clock_order d hn hf hx (M:=M)).1 X
  have h₁ (u v : ℝ) :
      X (cacheAfter M f (redraw e u v d) (xs ++ [e])).birth
          (programLog M f (redraw e u v d) (xs ++ [e])) - X (Function.update b e t) l =
        trialChange M f m S o e t b l X u v := by
    rw [redraw_log hn hf d hx he,redraw_result hn hf d hx he ht]
    rfl
  dsimp only
  simp only [show prefixBirth M f d xs e = b from rfl,show prefixTime M f d xs = t from rfl,
    show programLog M f d xs = l from rfl,h₁]
  exact h₀

end
end Secretary.General.Forecast.Rings
