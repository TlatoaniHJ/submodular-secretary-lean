import SubmodularSecretary.Single
import Secretary.Integrability
import Secretary.ProgramValue

/-! The worst monotone budget, from the matroid algorithm on uniform matroids. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary
noncomputable section
variable {n : ℕ}

def uniform (n k : ℕ) : Constraint n where
  indep S := decide (S.card ≤ k)
  empty := by simp
  hereditary := by
    intro S T h hT
    simp only [decide_eq_true_eq] at hT ⊢
    exact (card_le_card h).trans hT
  exchange := by
    intro S T _ hT hc
    simp only [decide_eq_true_eq] at hT ⊢
    obtain ⟨x, hx, hx'⟩ := exists_mem_notMem_of_card_lt_card hc
    exact ⟨x, mem_sdiff.mpr ⟨hx, hx'⟩, by rw [card_insert_of_notMem hx']; omega⟩

/-- A rule for a publicly known matroid is an ordinary revealed-prefix policy. -/
def Rule.toPolicy (R : Rule n) (M : Constraint n) : Policy R.Seed n where
  State := R.Memory
  initial := R.initial
  step := fun q o =>
    let b := R.step q o.seen o.accepted o.current
    let out := (b.next (fun i =>
      if i ∈ b.indices ∩ o.seen then o.value (b.request i) else 0)).run M o.seen
    (out.1.1, out.1.2 && M.indep (insert o.current o.accepted ∩ o.seen))

structure Same (R : Rule n) (M : Constraint n)
    (s : ExecutionState (R.toPolicy M)) (t : State R) : Prop where
  memory : s.memory = t.memory
  seen : s.seen = t.seen
  accepted : s.accepted = t.accepted

theorem pick (k : ℕ) (A S : Items n) (e : Fin n) (q : Bool) (hs : A ⊆ S) :
    (if (q && (uniform n k).indep (insert e A ∩ insert e S)) = true ∧ A.card < k
      then insert e A else A) =
      if (q && (uniform n k).indep (insert e A ∩ insert e S)) = true then insert e A else A := by
  rw [show insert e A ∩ insert e S = insert e A from
    inter_eq_left.mpr (insert_subset_insert e hs)]
  by_cases hk : A.card < k
  · simp only [hk, and_true]
  simp only [hk, and_false, ite_false]
  split_ifs with h
  · have hc : (insert e A).card ≤ k := by simpa [uniform] using (Bool.and_eq_true_iff.mp h).2
    exact eq_of_subset_of_card_le (subset_insert e A) (by omega)
  · rfl

theorem same_advance (R : Rule n) (k : ℕ) (f : Objective n)
    (s : ExecutionState (R.toPolicy (uniform n k))) (t : State R) (e : Fin n)
    (h : Same R (uniform n k) s t) (hs : s.accepted ⊆ s.seen) :
    Same R (uniform n k) (advance (R.toPolicy (uniform n k)) k f s e)
      (R.advance (uniform n k) f t e) := by
  obtain ⟨m, S, A⟩ := s
  obtain ⟨m', S', A', v, c⟩ := t
  obtain ⟨h₁, h₂, h₃⟩ := h
  dsimp only at h₁ h₂ h₃ hs
  subst h₁ h₂ h₃
  exact ⟨rfl, rfl, pick k A S e _ hs⟩

theorem same_run (R : Rule n) (k : ℕ) (f : Objective n) (ω : R.Seed) (l : List (Fin n)) :
    Same R (uniform n k) (runList (R.toPolicy (uniform n k)) k f ω l)
      (R.run (uniform n k) f ω l) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | append_singleton l e ih =>
    rw [show runList (R.toPolicy (uniform n k)) k f ω (l ++ [e]) =
        advance _ k f (runList (R.toPolicy (uniform n k)) k f ω l) e by
          simp [runList, List.foldl_append],
      show R.run (uniform n k) f ω (l ++ [e]) =
        R.advance (uniform n k) f (R.run (uniform n k) f ω l) e by
          simp [Rule.run, List.foldl_append]]
    exact same_advance R k f _ _ e ih (runList_observed _ k f ω l)

/-- The two models accept the same set on every seed and every arrival order. -/
theorem output_eq (R : Rule n) (k : ℕ) (f : Objective n) (ω : R.Seed)
    (π : Equiv.Perm (Fin n)) :
    output (R.toPolicy (uniform n k)) k f ω π = (R.finish (uniform n k) f ω π).accepted :=
  (same_run R k f ω _).accepted

theorem expected_eq (R : Rule n) (k : ℕ) (f : Objective n) :
    @expectedValue R.Seed R.ms n R.law (R.toPolicy (uniform n k)) k f =
      R.expected (uniform n k) f := by
  let := R.ms
  unfold expectedValue Rule.expected Rule.payoff
  simp only [output_eq]

/-- The ratio of `Secretary.matroid`, for its explicit algorithm. -/
theorem arrival_ratio (m : ℕ) : (Arrival.algorithm m).CompetitiveRatio (1 / Real.exp 1) := by
  intro B g hg hs hm
  refine ⟨Arrival.payoff_integrable B g, fun A ha => ?_⟩
  by_cases hn : 0 < m
  · exact (Master.master_value B g hn hg hs hm A ha).trans
      (Master.History.Online.program_value B g hn).symm.le
  obtain rfl : m = 0 := by omega
  obtain rfl : A = ∅ := by ext x; exact x.elim0
  have hp : ∀ π u, (Arrival.algorithm 0).payoff B g π u = g ∅ := by
    intro π u
    unfold Rule.payoff
    congr 1
  let := (Arrival.algorithm 0).ms
  have := (Arrival.algorithm 0).probability
  have he : (Arrival.algorithm 0).expected B g = g ∅ := by
    unfold Rule.expected
    simp only [hp, integral_const, probReal_univ, one_smul, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  have h1 : 1 / Real.exp 1 ≤ 1 := by
    rw [div_le_one (Real.exp_pos 1)]; exact Real.one_le_exp zero_le_one
  rw [he]
  nlinarith [hg ∅]

open MonotoneSettled

theorem uniform_achievable (k : ℕ) : Achievable k (Real.exp (-1)) := by
  refine ⟨fun n => ⟨(Arrival.algorithm n).Seed, (Arrival.algorithm n).ms,
    (Arrival.algorithm n).law, (Arrival.algorithm n).probability,
    (Arrival.algorithm n).toPolicy (uniform n k), ?_⟩, ?_⟩
  · intro f π
    simp only [output_eq]
    exact Arrival.payoff_integrable (uniform n k) f π
  intro n _ f hf hs hm
  obtain ⟨O, hO, ho⟩ := Finset.exists_mem_eq_sup'
    (s := (univ : Finset (Fin n)).powerset.filter (fun S => S.card ≤ k)) ⟨∅, by simp⟩ f
  have h := ((arrival_ratio n) (uniform n k) f hf hs hm).2 O
    (by simpa [uniform] using (mem_filter.mp hO).2)
  rw [show optimum k f = f O from ho, Real.exp_neg, ← one_div]
  exact h.trans (expected_eq (Arrival.algorithm n) k f).symm.le

theorem monotone_lower (k : ℕ) (_ : 1 ≤ k) : Real.exp (-1) ≤ rhoMon k :=
  le_rhoMon (uniform_achievable k)

theorem monotone_inf : sInf (rhoMon '' {k : ℕ | 1 ≤ k}) = Real.exp (-1) := by
  have hmem : rhoMon 1 ∈ rhoMon '' {k : ℕ | 1 ≤ k} := ⟨1, by simp, rfl⟩
  have hl : Real.exp (-1) ∈ lowerBounds (rhoMon '' {k : ℕ | 1 ≤ k}) := by
    rintro r ⟨k, hk, rfl⟩
    exact monotone_lower k hk
  exact le_antisymm ((csInf_le ⟨_, hl⟩ hmem).trans
    (rhoMon_one_eq classicalSecretaryUpper Paper.singleChoiceAchievable).le)
    (le_csInf ⟨_, hmem⟩ hl)

end
end Secretary
