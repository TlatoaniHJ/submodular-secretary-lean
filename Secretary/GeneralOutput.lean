import Secretary.General
import Secretary.Basis

/-! Pathwise verification of the positive-purchase filter. -/
open Finset SubmodularSecretary
namespace Secretary.General
open Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)

def zeroed (S : Items n) := if S = ∅ then (0 : ℝ) else f S

theorem zeroed_submodular (hn : Nonnegative f) (hs : Submodular f) :
    Submodular (zeroed f) := by
  intro A B
  by_cases ha : A = ∅
  · simp [ha,add_comm]
  by_cases hb : B = ∅
  · simp [hb]
  have hu : A ∪ B ≠ ∅ := fun h => ha (union_eq_empty.mp h).1
  simp only [zeroed,ha,hb,hu,ite_false]
  split
  next h => have h' := hs A B; rw [h] at h'; linarith [hn ∅]
  next => exact hs A B

/-- The first purchased row was scored against the empty set. -/
def First (m : Data n) : Prop :=
  match m.first with
  | none => m.purchases = ∅
  | some i => i ∈ m.purchases ∧ m.scoreBase i = ∅

structure Sound (m : Data n) (S out : Items n) : Prop where
  subset : m.purchases ⊆ S
  positive : m.positive ⊆ m.purchases
  output : out ⊆ m.positive
  independent : M.indep m.purchases = true
  first : First m
  empty : m.emptyValue = f ∅
  value : m.positiveValue = zeroed f m.positive
  dominates : max (f ∅) (zeroed f m.positive) ≤ f out

variable {M f} {m : Data n} {S out : Items n} {e : Fin n}

def reply (f : Objective n) (m : Data n) (S out : Items n) (e : Fin n) :=
  (step m (insert e S) out e).answers (insert e S) f

theorem Sound.new_value (h : Sound M f m S out) (he : e ∉ S) :
    reply f m S out e e = f (insert e m.positive) := by
  have hne : e ∉ m.purchases := fun g => he (h.subset g)
  have hv := insert_subset_insert e (h.positive.trans h.subset)
  simp [reply,step,Batch.answers,request,hne,inter_eq_left.mpr hv]

theorem Sound.singleton (h : Sound M f m S out) (he : e ∉ S) :
    reply f m S out e (m.first.getD e) = f {e} := by
  have hf := h.first
  unfold First at hf
  cases hfirst : m.first with
  | none =>
    rw [hfirst] at hf
    have hp : m.positive = ∅ := subset_empty.mp (show m.positive ⊆ ∅ by rw [← show m.purchases = ∅ from hf]; exact h.positive)
    rw [Option.getD_none,h.new_value he,hp]
    rfl
  | some i =>
    rw [hfirst] at hf
    have hi : i ∈ insert e S := mem_insert_of_mem (h.subset hf.1)
    have sub : ({e} : Items n) ⊆ insert e S := singleton_subset_iff.mpr (mem_insert_self _ _)
    simp [reply,step,Batch.answers,request,hi,hf.1,hf.2,inter_eq_left.mpr sub]

theorem Sound.first_save (h : Sound M f m S out) (he : e ∉ S)
    (t : ℝ) (ans b : Fin n → ℝ) (y : Bool) : First (save m out e t ans b y).1 := by
  cases y
  · exact h.first
  · have hf := h.first
    unfold First at hf ⊢
    cases hfirst : m.first with
    | none =>
      rw [hfirst] at hf
      have hp : m.positive = ∅ := subset_empty.mp (show m.positive ⊆ ∅ by rw [← show m.purchases = ∅ from hf]; exact h.positive)
      simp [save,hfirst,hp]
    | some i =>
      rw [hfirst] at hf
      have hi : i ≠ e := fun heq => he (heq ▸ h.subset hf.1)
      simp [save,hfirst,hi,hf.1,hf.2]

theorem Sound.marginal (h : Sound M f m S out) (hs : Submodular f) (he : e ∉ S)
    (hp : zeroed f m.positive < f (insert e m.positive)) :
    f (insert e m.positive) ≤ f (insert e out) ∧
    (out.Nonempty → f out < f (insert e out)) := by
  by_cases hz : m.positive = ∅
  · have h0 : out = ∅ := subset_empty.mp (show out ⊆ ∅ by rw [← hz]; exact h.output)
    simp [hz,h0]
  have hn : e ∉ m.positive := fun h' => he (h.subset (h.positive h'))
  have hu : insert e out ∪ m.positive = insert e m.positive := by
    rw [insert_union,union_eq_right.mpr h.output]
  have hi : insert e out ∩ m.positive = out := by
    ext x
    rw [mem_inter,mem_insert]
    constructor
    · rintro ⟨rfl|hx,hy⟩
      · exact (hn hy).elim
      · exact hx
    · exact fun hx => ⟨Or.inr hx,h.output hx⟩
  have hd := hs (insert e out) m.positive
  rw [hu,hi] at hd
  have old := (max_le_iff.mp h.dominates).2
  simp only [zeroed,hz,ite_false] at old hp
  constructor
  · linarith
  · intro _; linarith

/-- All three sets are nested and the output safeguards the initial value. -/
theorem Sound.saved (h : Sound M f m S out) (hs : Submodular f) (he : e ∉ S)
    (t : ℝ) (b : Fin n → ℝ) (y : Bool)
    (hi : y = true → M.indep (insert e m.purchases) = true) :
    let r := save m out e t (reply f m S out e) b y
    Sound M f r.1 (insert e S)
      (if r.2 && M.indep (insert e out ∩ insert e S) then insert e out else out) := by
  dsimp only
  have guard : y = true → M.indep (insert e out ∩ insert e S) = true :=
    fun hy => M.hereditary (inter_subset_left.trans
      (insert_subset_insert _ (h.output.trans h.positive))) (hi hy)
  have hf := h.first_save he t (reply f m S out e) b y
  cases y
  · exact ⟨h.subset.trans (subset_insert _ _),h.positive,h.output,h.independent,
      hf,h.empty,h.value,h.dominates⟩
  · have g := guard rfl
    have hnew := h.new_value he
    have hsing := h.singleton he
    have hpos : insert e m.positive ≠ ∅ := insert_ne_empty _ _
    by_cases pos : m.positiveValue < reply f m S out e e
    · have hp := pos
      rw [h.value,hnew] at hp
      obtain ⟨hgain,hbetter⟩ := h.marginal hs he hp
      have old := (max_le_iff.mp h.dominates).1
      refine ⟨insert_subset_insert _ h.subset,?_,?_,hi rfl,hf,h.empty,?_,?_⟩
      · simp only [save,pos,decide_true,Bool.and_self,ite_true]
        exact insert_subset_insert _ h.positive
      · simp only [save,pos,decide_true,Bool.and_self,ite_true,g,Bool.and_true]
        split
        · exact insert_subset_insert _ h.output
        · exact h.output.trans (subset_insert _ _)
      · simp only [save,pos,decide_true,Bool.and_self,ite_true,zeroed,hpos,ite_false]
        exact hnew
      · simp only [save,pos,decide_true,Bool.and_self,ite_true,g,Bool.and_true,
          Bool.true_and,decide_eq_true_eq,h.empty,hsing,zeroed,hpos,ite_false]
        split
        next yes =>
          apply max_le _ hgain
          rcases yes with hn | hy
          · exact old.trans (hbetter hn).le
          · by_cases hn : out.Nonempty
            · exact old.trans (hbetter hn).le
            · rw [not_nonempty_iff_eq_empty.mp hn]
              exact hy.le
        next no =>
          push Not at no
          have hz := no.1
          rw [hz] at hgain
          exact max_le old (hgain.trans (no.2.trans old))
    · refine ⟨insert_subset_insert _ h.subset,?_,?_,hi rfl,hf,h.empty,?_,?_⟩ <;>
        simp only [save,pos,decide_false,Bool.true_and,Bool.false_and,Bool.false_eq_true,
          ite_false]
      · exact h.positive.trans (subset_insert _ _)
      · exact h.output
      · exact h.value
      · exact h.dominates

theorem nominee_indep {U V A : Items n} {ans : Fin n → ℝ}
    (hA : A ⊆ U) (hV : V ⊆ U) (hi : M.indep A = true)
    (hx : e ∈ ((nominees A V ans).run M U).1) :
    M.indep (insert e A) = true := by
  have hind := scan_indep M U A (ordered (V \ A) ans) ∅ (by simpa using hi)
    (by simpa using hA) (fun x hx => hV (mem_sdiff.mp ((ordered_mem _ _ _).mp hx)).1)
  exact M.hereditary (insert_subset (mem_union_right _ hx) subset_union_left) hind

theorem Sound.step_save (h : Sound M f m S out) (ans : Fin n → ℝ) :
    ∃ b y, (((step m (insert e S) out e).next ans).run M (insert e S)).1 =
      save m out e (m.clocks.headD 1) ans b y ∧
      (y = true → M.indep (insert e m.purchases) = true) := by
  simp only [step]
  split
  · exact ⟨_, false, rfl, by simp⟩
  · rw [Test.run_bind]
    simp only [tests,Test.run_bind]
    split
    next hx =>
      have hi := nominee_indep (h.subset.trans (subset_insert e S))
        (insert_subset (mem_insert_self _ _) ((filter_subset _ _).trans (erase_subset _ _)))
        h.independent hx
      rw [Test.run_bind]
      dsimp only
      split
      · rw [Test.run_bind]
        dsimp only
        split
        · exact ⟨_, true, rfl, fun _ => hi⟩
        · exact ⟨_, false, rfl, by simp⟩
      · exact ⟨_, false, rfl, by simp⟩
    · exact ⟨_, false, rfl, by simp⟩

theorem execution_sound (M : Constraint n) (f : Objective n) (hn : Nonnegative f)
    (hs : Submodular f) (u : (algorithm n).Seed) (l : List (Fin n)) (hl : l.Nodup) :
    let s := (algorithm n).run M f u l
    s.seen = l.toFinset ∧ Sound M f s.memory s.seen s.accepted := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨rfl,Subset.rfl,Subset.rfl,Subset.rfl,M.empty,rfl,rfl,?_,?_⟩
    · change (0 : ℝ) = zeroed f ∅
      simp [zeroed]
    · change max (f ∅) (zeroed f ∅) ≤ f ∅
      simp [zeroed,hn ∅]
  | append_singleton l e ih =>
    obtain ⟨hl, _, hd⟩ := List.nodup_append.mp hl
    obtain ⟨hseen, h⟩ := ih hl
    let s := (algorithm n).run M f u l
    have he : e ∉ s.seen := by
      rw [show s.seen = _ from hseen, List.mem_toFinset]
      exact fun h => hd e h e (by simp) rfl
    dsimp only
    rw [Rule.snoc]
    constructor
    · change insert e s.seen = _
      rw [show s.seen = _ from hseen]
      simp
    · let a := reply f s.memory s.seen s.accepted e
      let r := (((step s.memory (insert e s.seen) s.accepted e).next a).run M (insert e s.seen)).1
      change Sound M f r.1 (insert e s.seen)
        (if r.2 && M.indep (insert e s.accepted ∩ insert e s.seen)
          then insert e s.accepted else s.accepted)
      obtain ⟨b, y, hy, hi⟩ := h.step_save (e := e) a
      rw [show r = _ from hy]
      exact h.saved hs he _ b y hi

theorem payoff_lower (M : Constraint n) (f : Objective n) (hn : Nonnegative f)
    (hs : Submodular f) (π : Equiv.Perm (Fin n)) (u : Draws n) :
    f ∅ ≤ (algorithm n).payoff M f π u := by
  have hl := (List.nodup_finRange n).map π.injective
  exact (max_le_iff.mp (execution_sound M f hn hs u _ hl).2.dominates).1

end
end Secretary.General
