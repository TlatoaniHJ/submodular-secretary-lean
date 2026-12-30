import Secretary.OnlineOrder

/-! Visibility, gaps, and insertion of the next label in the replay of dated arrivals. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History.Online
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)

variable (b : Fin n → ℝ) (r : Rows n) {a t : ℝ} (e : Fin n)

theorem gap (ha : a ≤ t) (h : ∀ i, ¬ (a < b i ∧ b i ≤ t)) :
    played M f b r t = played M f b r a := by
  have he : events b cutoff t = events b cutoff a := by
    ext i
    simp only [mem_events]
    grind
  rw [played,played,sequence,sequence,he]

theorem push_event (hb : Function.Injective b) (ha : cutoff ≤ a)
    (he : a < b e) (h : ∀ i, ¬ (a < b i ∧ b i < b e)) :
    sequence b (b e) = sequence b a ++ [e] := by
  apply List.Perm.eq_of_pairwise (le := fun i j => b i < b j)
    (fun _ _ _ _ h g => False.elim (lt_asymm h g)) (sequence_lt b hb _)
  · refine List.pairwise_append.mpr ⟨sequence_lt b hb a,by simp,?_⟩
    intro i hi j hj
    rw [List.mem_singleton.mp hj]
    exact ((sequence_mem b a i).mp hi).2.trans_lt he
  · have hd : (sequence b a ++ [e]).Nodup := by
      refine List.nodup_append.mpr ⟨ordered_nodup _ _,by simp,?_⟩
      simp [sequence_mem]
      exact fun i _ hi h => he.not_ge ((congrArg b h).symm.trans_le hi)
    apply (List.perm_ext_iff_of_nodup (ordered_nodup _ _) hd).mpr
    intro i
    simp only [List.mem_append,List.mem_singleton,sequence,ordered_mem,mem_events]
    have hh := h i
    have hf := @hb i e
    grind

theorem played_next (hb : Function.Injective b) (ha : cutoff ≤ a)
    (he : a < b e) (h : ∀ i, ¬ (a < b i ∧ b i < b e)) :
    played M f b r (b e) = advance M f (played M f b r a) e (b e) (r e) := by
  rw [played,push_event b e hb ha he h,runList,List.foldl_append]
  rfl

theorem list_ext (c : Fin n → ℝ) (q : Rows n) (l : List (Fin n))
    (hc : ∀ i ∈ l, c i = b i) (hq : ∀ i ∈ l, q i = r i) (z : Snapshot n) :
    runList M f c q l z = runList M f b r l z := by
  induction l generalizing z with
  | nil => rfl
  | cons i l ih =>
    unfold runList
    rw [List.foldl_cons,List.foldl_cons,hc i (by simp),hq i (by simp)]
    exact ih (fun j hj => hc j (List.mem_cons_of_mem _ hj))
      (fun j hj => hq j (List.mem_cons_of_mem _ hj)) _

theorem fresh (he : a < b e) (d : Draw n) :
    played M f b (Function.update r e d) a = played M f b r a := by
  apply list_ext M f b r b _ _ (fun _ _ => rfl)
  intro i hi
  exact Function.update_of_ne (fun h : i = e => he.not_ge ((congrArg b h).symm.trans_le ((sequence_mem _ _ _).mp hi).2)) _ _

theorem hidden (ha : cutoff ≤ a) (he : a < b e) (v : ℝ) (hv : a < v) :
    played M f (Function.update b e v) r a = played M f b r a := by
  let c := Function.update b e v
  have hc (i : Fin n) (h : b i ≤ a) : c i = b i :=
    Function.update_of_ne (fun hi : i = e => he.not_ge ((congrArg b hi).symm.trans_le h)) _ _
  have h1 : initial c = initial b := by
    have hs : stored cutoff c = stored cutoff b := by
      funext i
      by_cases hi : i = e
      · simp [stored,c,hi,(ha.trans_lt hv).not_ge,(ha.trans_lt he).not_ge]
      · simp [stored,c,hi]
    rw [initial,initial,hs]
  have h2 : sequence c a = sequence b a := by
    have heq : events c cutoff a = events b cutoff a := by
      ext i
      by_cases hi : i = e
      · simp [hi,c,hv.not_ge,he.not_ge]
      · simp [c,hi]
    rw [sequence,sequence,heq]
    exact ordered_ext fun i hi => congrArg Neg.neg (hc i ((mem_events _ _ _ _).mp hi).2)
  change played M f c r a = _
  rw [played,h1,h2,played]
  exact list_ext M f b r c r _ (fun i hi => hc i ((sequence_mem _ _ _).mp hi).2)
    (fun _ _ => rfl) _

end
end Secretary.Master.History.Online
