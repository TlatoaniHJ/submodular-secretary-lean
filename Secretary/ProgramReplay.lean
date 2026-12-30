import Secretary.OnlineOrder
import Secretary.OracleLink
import Secretary.SampleLink

/-! Equality of purchased sets for the actual finite-cache execution and the replay, for fixed draws with distinct dated arrivals. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History.Online
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)

variable (p : Inputs n) (b : Fin n → ℝ)

theorem linked_list (hr : ∀ i, Good (p.2 i)) (l : List (Fin n))
    (ho : l.Pairwise (fun i j => b i < b j)) {s : RunState n} {z : Snapshot n}
    (hz : Valid M z) (h : Linked f p s z (l.map b))
    (hl : ∀ i ∈ l, z.last < b i ∧ b i ≤ 1 ∧ i ∉ s.seen) :
    Linked f p (l.foldl (counted M f) s) (runList M f b p.2 l z) [] := by
  induction l generalizing z s with
  | nil => exact h
  | cons i l ih =>
    obtain ⟨ha,hb,he⟩ := hl i (by simp)
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp ho
    have ht : b i ∈ Set.Icc z.last 1 := ⟨ha.le,hb⟩
    have hk := linked_step M f hz h ht (hz.time.1.trans_lt ha) he (hr i)
    obtain ⟨hv,hu,_⟩ := advance_valid M f hz ht (show i ∉ visible z.birth z.last by rwa [h.seen]) (hr i)
    apply ih h₂ hv hk
    intro j hj
    have hne : j ≠ i := fun h => (h₁ j hj).ne (congrArg b h.symm)
    obtain ⟨_,hb',he'⟩ := hl j (List.mem_cons_of_mem _ hj)
    rw [hu,counted_seen]
    exact ⟨h₁ j hj,hb',by simp [hne,he']⟩

theorem sample_split (hb : Function.Injective b) (ht : ∀ i, b i ≤ 1)
    (l : List (Fin n)) (ho : l.Pairwise (fun i j => b i < b j))
    (hu : ∀ i, i ∈ l) :
    ∃ xs : List (Fin n), xs.toFinset = visible b cutoff ∧ l = xs ++ sequence b 1 := by
  let xs := l.filter (fun i => decide (b i ≤ cutoff))
  have hx (i : Fin n) : i ∈ xs ↔ b i ≤ cutoff := by simp [xs,hu i]
  have hd : l.Nodup := ho.imp (fun h he => h.ne (congrArg b he))
  have hs : xs.toFinset = visible b cutoff := by ext i; simp [hx,mem_visible]
  refine ⟨xs,hs,?_⟩
  apply List.Perm.eq_of_pairwise (le := fun i j => b i < b j)
    (fun _ _ _ _ h g => False.elim (lt_asymm h g)) ho
  · refine List.pairwise_append.mpr ⟨ho.sublist List.filter_sublist,sequence_lt b hb _,?_⟩
    intro i hi j hj
    exact ((hx i).mp hi).trans_lt ((sequence_mem _ _ _).mp hj).1
  · have hh : (xs ++ sequence b 1).Nodup := by
      refine List.nodup_append.mpr ⟨hd.filter _,ordered_nodup _ _,?_⟩
      intro i hi j hj he
      subst j
      exact ((sequence_mem _ _ _).mp hj).1.not_ge ((hx i).mp hi)
    apply (List.perm_ext_iff_of_nodup hd hh).mpr
    intro i
    simp only [hu i,List.mem_append,hx,sequence_mem,ht i,and_true,true_iff]
    exact le_or_gt _ _

theorem program_eq (hr : ∀ i, Good (p.2 i)) (hb : Function.Injective b) (ht : ∀ i, b i ≤ 1)
    (l : List (Fin n)) (ho : l.Pairwise (fun i j => b i < b j))
    (hu : ∀ i, i ∈ l) (hc : clocks p.1 = l.map b) :
    (execute M f p l).accepted = bought (played M f b p.2 1).log := by
  obtain ⟨xs,hx,hl⟩ := sample_split b hb ht l ho hu
  rw [hl,List.map_append] at hc
  have hh := sample_link M f p b xs hx _ hc
  have hs := linked_list M f p b hr _ (sequence_lt b hb 1) (initial_valid M b) hh (by
    intro i hi
    obtain ⟨h₁,h₂⟩ := (sequence_mem _ _ _).mp hi
    have hv : visible (initial b).birth (initial b).last = visible b cutoff :=
      visible_stored b (Payments.Weight.pb.trans Payments.Weight.b1) le_rfl
    rw [← hh.seen,hv,mem_visible]
    exact ⟨h₁,h₂,h₁.not_ge⟩)
  rw [hl]
  change ((xs ++ sequence b 1).foldl (counted M f) (execute M f p [])).accepted = _
  rw [List.foldl_append]
  exact hs.accepted.symm

end
end Secretary.Master.History.Online
