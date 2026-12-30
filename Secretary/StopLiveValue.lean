import Secretary.StopLive

/-! An equivalent value recursion. The state only records purchases,
and unused positions are represented by the change zero. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}

variable (f : Objective n) (P : ℝ → Items n)

def liveValue : List Stop → Items n → ℝ
  | [], A => f A
  | e :: l, A =>
      liveValue l A + (∑ i ∈ live f A (P e.time) e.rank,
        (liveValue l (insert i A) - liveValue l A)) / e.rank

theorem average_diff (G : Items n) (e : Stop) (hG : G.card ≤ e.rank)
    (g : Option (Fin n) → ℝ) :
    ∑ u, draw e.rank G u * g u =
      g none + (∑ i ∈ G, (g (some i) - g none)) / e.rank := by
  have hp : (0:ℝ) < e.rank := by exact_mod_cast e.pos
  rw [average,Nat.cast_sub hG,sum_sub_distrib,sum_const,nsmul_eq_mul]
  field_simp
  ring

theorem live_step (e : Stop) (s : State n) (hc : Clean f s univ)
    (first : Bool) (h : first = true → s.bought = ∅) (V : Items n → ℝ) :
    let G := nominees f e (P e.time) s first
    ∑ u, draw e.rank G u * V (advance f s G u).bought =
      V s.bought + (∑ i ∈ live f s.bought (P e.time) e.rank,
        (V (insert i s.bought) - V s.bought)) / e.rank := by
  intro G
  have hg : G.card ≤ e.rank := winners_card _ _ _
  rw [average_diff _ e hg,← nominees_live f _ _ _ hc first h,sum_filter]
  congr 2
  apply sum_congr rfl
  intro i hi
  change V (advance f s G (some i)).bought - V s.bought = _
  by_cases he : f s.bought < f (insert i s.bought)
  · simp [advance,hi,buy,he,profit,sub_pos]
  · simp [advance,hi,buy,he,profit,sub_pos]

theorem value_live (hf : Submodular f) (l : List Stop) (s : State n) (hc : Clean f s univ)
    (first : Bool) (h : first = true → s.bought = ∅) :
    value f P l s first = liveValue f P l s.bought := by
  induction l generalizing s first with
  | nil => rfl
  | cons e l ih =>
    rw [value,liveValue,← live_step f P e s hc first h (liveValue f P l)]
    apply sum_congr rfl
    intro i _
    exact congrArg (_ * ·) (ih _
      (clean_advance f _ _ _ hf hc (subset_univ _) _) false (by simp))

theorem initial_live (hf : Submodular f) (l : List Stop) :
    value f P l (initial n) true = liveValue f P l ∅ :=
  value_live f P hf l _ (by simp [Clean,initial]) _ (fun _ => rfl)

end
end Secretary.RankStop
