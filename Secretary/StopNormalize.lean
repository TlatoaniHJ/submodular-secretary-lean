import Secretary.StopBound

/-! With the ordinary opening the survival component is independent
of the number of core births. Normalize the reward for a core of c
points by k/c. -/
namespace Secretary.RankStop

variable {k : ℕ}

noncomputable section
def survivor (l : List Stop) : ℝ := l.foldl (fun d e => remaining e d) 1

theorem survivor_snoc (l : List Stop) (e : Stop) :
    survivor (l ++ [e]) = remaining e (survivor l) := by
  simp [survivor]

theorem survivor_bounds (l : List Stop) : survivor l ∈ Set.Icc (0:ℝ) 1 := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨zero_le_one,le_rfl⟩
  | append_singleton l e ih =>
    rw [survivor_snoc]
    exact remain_bounds e ih

theorem plain_snoc (k : ℕ) (g : ℝ → ℕ) (l : List Stop) (e : Stop) :
    positions k (plain k) g (l ++ [e]) = stepPair k e (g e.time) (positions k (plain k) g l) := by
  by_cases h : l = []
  · subst l
    rfl
  exact positions_snoc _ _ _ _ _ h

theorem plain_survivor (k : ℕ) (g : ℝ → ℕ) (l : List Stop) :
    (positions k (plain k) g l).1 = survivor l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l e ih =>
    rw [plain_snoc,survivor_snoc]
    exact congrArg (remaining e) ih

theorem moment_survivor (k : ℕ) (l : List Stop) (t : ℝ) (c : ℕ) :
    (moments k (plain k) l t c).1 = survivor l := by
  simp [moments,curve,plain_survivor]

def normalized (k : ℕ) (l : List Stop) (t : ℝ) (c : ℕ) : ℝ :=
  (k:ℝ) / c * (moments k (plain k) l t c).2

theorem normalized_terminal (hk : 0 < k) (l : List Stop) :
    normalized k l 1 k = scheduleScalar l k := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  simp only [normalized,div_self hp.ne',one_mul,moments,
    positions_plain,scheduleScalar]
  exact curve_one _ _ (scalar_depends l k) k


end
end Secretary.RankStop
