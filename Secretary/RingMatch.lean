import Secretary.RingAdaptive
import Secretary.Replay
import Secretary.Swap

/-! A permutation for comparing the full replay with the replay omitting x. -/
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

def serve (q : State n) (a : Items n × Fin n) :=
  if a.2 ∈ a.1 then purchase M f a.1 a.2 q else q

def runList (l : Record n) := l.foldl (serve M f) (∅,∅)

theorem run_snoc (l : Record n) (a : Items n × Fin n) :
    runList M f (l ++ [a]) = serve M f (runList M f l) a := by
  simp only [runList,List.foldl_append,List.foldl_cons,List.foldl_nil]

variable (x : Fin n)

theorem choose_perm (q : State n) (S : Items n) :
    ∃ σ : Equiv.Perm (Fin n), Valid M q → q.1 ⊆ S.erase x → ∀ i,
      Coupling.ring (choices M f S q) i = some x ∨
      Coupling.ring (choices M f S q) i = Coupling.ring (choices M f (S.erase x) q) (σ i) := by
  by_cases h : Valid M q ∧ q.1 ⊆ S.erase x
  · let v := fun i => f (insert i q.2)
    have hs := h.2.trans (erase_subset _ _)
    have hs' := Arrival.nominees_ext M (v:=v) (u:=v) hs (Finset.Subset.refl S) (fun _ _ => rfl)
    have ht' := Arrival.nominees_ext M (v:=v) (u:=v) h.2 (Finset.Subset.refl _) (fun _ _ => rfl)
    have hg := Arrival.nominee_basis M univ q.1 S v hs (subset_univ _) h.1.2
    have hd := Arrival.nominee_basis M univ q.1 (S.erase x) v h.2 (subset_univ _) h.1.2
    have hp : ∃ σ : Equiv.Perm (Fin n), ∀ i,
        Coupling.ring (choices M f S q) (σ i) = some x ∨
        Coupling.ring (choices M f S q) (σ i) = Coupling.ring (choices M f (S.erase x) q) i := by
      unfold choices
      rw [hs',ht']
      apply Coupling.pair
      · exact fun hh => notMem_erase x S (mem_sdiff.mp (hd.1 hh)).1
      · intro i hi
        by_cases hn : i = x
        · exact mem_insert.mpr (Or.inl hn)
        have he := mem_erase.mpr ⟨hn,(mem_sdiff.mp (hg.1 hi)).1⟩
        exact mem_insert.mpr (Or.inr
          (Arrival.nominees_restrict M univ q.1 v h.2 (erase_subset _ _) (subset_univ _)
            h.1.2 (mem_inter.mpr ⟨hi,he⟩)))
      · exact hd.2.2.le.trans ((Nat.sub_le_sub_right (M.rank_mono (erase_subset _ _)) _).trans
          hg.2.2.ge)
    obtain ⟨σ,hσ⟩ := hp
    exact ⟨σ.symm,fun _ _ i => by simpa only [Equiv.apply_symm_apply] using hσ (σ.symm i)⟩
  exact ⟨Equiv.refl _,fun hv hs => (h ⟨hv,hs⟩).elim⟩

def perm (q : State n) (S : Items n) := (choose_perm M f x q S).choose

def reassign (l : Record n) : Record n :=
  List.reverseRec (motive:=fun _ : Record n => Record n) []
    (fun r a p => p ++ [(a.1,perm M f x (runList M f r) a.1 a.2)]) l

theorem reassign_snoc (l : Record n) (S : Items n) (i : Fin n) :
    reassign M f x (l ++ [(S,i)]) =
      reassign M f x l ++ [(S,perm M f x (runList M f l) S i)] := by
  rw [reassign,List.reverseRec_concat]
  rfl

theorem reassign_adaptive : Adaptive (reassign M f x) :=
  ⟨by simp [reassign],fun l S => ⟨perm M f x (runList M f l) S,reassign_snoc M f x l S⟩⟩

def omitLabel (x : Fin n) (l : Record n) : Record n := l.map fun a => (a.1.erase x,a.2)

def shadow (l : Record n) := runList M f (omitLabel x (reassign M f x l))

theorem shadow_snoc (l : Record n) (S : Items n) (i : Fin n) :
    shadow M f x (l ++ [(S,i)]) =
      serve M f (shadow M f x l) (S.erase x,perm M f x (runList M f l) S i) := by
  simp only [shadow,reassign_snoc,omitLabel,List.map_append,List.map_cons,List.map_nil,run_snoc]

theorem serve_sync {q : State n} {S : Items n} (hq : Valid M q) (hs : q.1 ⊆ S.erase x)
    (i : Fin n) (hx : x ∉ (serve M f q (S,i)).1) :
    serve M f q (S,i) = serve M f q (S.erase x,perm M f x q S i) := by
  have hc := (Arrival.nominee_basis M S q.1 S (fun j => f (insert j q.2))
    (hs.trans (erase_subset _ _)) Finset.Subset.rfl hq.2).1
  have hd := (Arrival.nominee_basis M (S.erase x) q.1 (S.erase x) (fun j => f (insert j q.2))
    hs Finset.Subset.rfl hq.2).1
  let g (a : Option (Fin n)) : State n := match a with
    | none => q
    | some j => (insert j q.1,if f q.2 < f (insert j q.2) then insert j q.2 else q.2)
  have he (T : Items n) (h : choices M f T q ⊆ T \ q.1) (j : Fin n) :
      serve M f q (T,j) = g (Coupling.ring (choices M f T q) j) := by
    by_cases hj : j ∈ choices M f T q
    · simp [serve,purchase,g,Coupling.ring,hj,(mem_sdiff.mp (h hj)).1]
    simp [serve,purchase,g,Coupling.ring,hj]
  rw [he S hc i] at hx ⊢
  rw [he (S.erase x) hd]
  rcases (choose_perm M f x q S).choose_spec hq hs i with h|h
  · rw [h] at hx
    exact (hx (mem_insert_self _ _)).elim
  rw [h]; rfl

end
end Secretary.General.Forecast.Rings
