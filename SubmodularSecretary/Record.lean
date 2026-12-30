import SubmodularSecretary.Coverage
import SubmodularSecretary.FanModel
import SubmodularSecretary.Model

/-! ## GeneralEveryK.QueryModel -/
section
/-! An explicit, adaptive, finite oracle-query language. Compilation uses the
existing revealed-prefix Policy model. An algorithm cannot read the objective
except through a query node (and the single initial empty-set query). -/
namespace SubmodularSecretary.GeneralEveryK
open Finset MeasureTheory

/-- A terminating adaptive query program. The continuation sees one real answer. -/
inductive QueryTree (n : ℕ) (α : Type) where
  | pure : α → QueryTree n α
  | ask : Finset (Fin n) → (ℝ → QueryTree n α) → QueryTree n α

/-- Requests are intersected with the arrived set, as in Observation.value. -/
noncomputable def QueryTree.eval {n : ℕ} {α : Type}
    (o : Observation n) : QueryTree n α → α × ℕ
  | .pure a => (a, 0)
  | .ask S next =>
    let v := (next (o.value S)).eval o
    (v.1, v.2 + 1)

/-- A structural upper bound; no computational shortcuts to oracle answers. -/
def QueryTree.Bounded {n : ℕ} {α : Type} : QueryTree n α → ℕ → Prop
  | .pure _, _ => True
  | .ask _ next, b => ∀ x, ∃ c, c < b ∧ (next x).Bounded c

theorem QueryTree.eval_le {n : ℕ} {α : Type} (o : Observation n)
    (t : QueryTree n α) (b : ℕ) (h : t.Bounded b) : (t.eval o).2 ≤ b := by
  induction t generalizing b with
  | pure a => simp [eval]
  | ask S next ih =>
    obtain ⟨c, hc, ht⟩ := h (o.value S)
    have := ih (o.value S) c ht
    simpa only [eval] using (by omega : ((next (o.value S)).eval o).2 + 1 ≤ b)

/-- Step gets the prefix and accepted set, but no unrestricted oracle function. -/
structure QueryPolicy (Ω : Type) (n : ℕ) where
  State : Type
  initial : Ω → ℝ → State
  step : State → Finset (Fin n) → Finset (Fin n) → Fin n →
    QueryTree n (State × Bool)

/-- The second memory coordinate is the exact number of value queries so far. -/
noncomputable def QueryPolicy.compile {Ω : Type} {n : ℕ}
    (P : QueryPolicy Ω n) : Policy Ω n where
  State := P.State × ℕ
  initial := fun seed b => (P.initial seed b, 1)
  step := fun s o =>
    let v := (P.step s.1 o.seen o.accepted o.current).eval o
    ((v.1.1, s.2 + v.2), v.1.2)

noncomputable def QueryPolicy.queries {Ω : Type} {n : ℕ}
    (P : QueryPolicy Ω n) (k : ℕ) (f : Objective n) (seed : Ω)
    (π : Equiv.Perm (Fin n)) : ℕ :=
  (runList P.compile k f seed ((List.finRange n).map π)).memory.2

/-- Counts every query, including the initial empty-set query, on every run. -/
def QueryPolicy.QueryBound {Ω : Type} {n : ℕ}
    (P : QueryPolicy Ω n) (k b : ℕ) : Prop :=
  ∀ f seed π, P.queries k f seed π ≤ b

/-- Every request made by the interpreter is a subset of the observed prefix. -/
theorem queried_set_observed {n : ℕ} (o : Observation n) (S : Finset (Fin n)) :
    S ∩ o.seen ⊆ o.seen := inter_subset_right

/-- The compiled algorithm inherits exact oracle locality from Model.advance. -/
theorem compile_local {Ω : Type} {n : ℕ} (P : QueryPolicy Ω n) (k : ℕ)
    (f g : Objective n) (s : ExecutionState P.compile) (e : Fin n)
    (h : ∀ S, S ⊆ insert e s.seen → f S = g S) :
    advance P.compile k f s e = advance P.compile k g s e :=
  advance_congr _ _ _ _ _ _ h

/-- A uniform b-query step bound gives bn+1 total queries, pathwise. -/
theorem QueryPolicy.queryBound_of_step {Ω : Type} {n : ℕ}
    (P : QueryPolicy Ω n) (k b : ℕ)
    (h : ∀ s seen accepted e, (P.step s seen accepted e).Bounded b) :
    P.QueryBound k (b*n+1) := by
  have step (f : Objective n) (s : ExecutionState P.compile) (e : Fin n) :
      (advance P.compile k f s e).memory.2 ≤ s.memory.2 + b := by
    have hv := QueryTree.eval_le
      (⟨insert e s.seen, s.accepted, e, fun S => f S.val⟩ : Observation n)
      _ b (h s.memory.1 (insert e s.seen) s.accepted e)
    simpa [advance, compile] using Nat.add_le_add_left hv s.memory.2
  have aux (f : Objective n) (l : List (Fin n)) (s : ExecutionState P.compile) :
      (l.foldl (advance P.compile k f) s).memory.2 ≤ s.memory.2 + b*l.length := by
    induction l generalizing s with
    | nil => simp
    | cons e l ih =>
      have hi := ih (advance P.compile k f s e)
      have hs := step f s e
      simp only [List.foldl_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega
  intro f seed π
  have ha := aux f ((List.finRange n).map π)
    ⟨P.compile.initial seed (f ∅), ∅, ∅⟩
  simpa [queries, runList, compile, Nat.add_comm] using ha

/-- An actual uniformly chosen algorithm family, with its probability law fixed
before the objective. Admissibility prevents exploiting totalized integrals. -/
def Achievable (k q : ℕ) (r : ℝ) : Prop :=
  ∃ (Ω : Type) (_m : MeasurableSpace Ω) (law : Measure Ω),
    IsProbabilityMeasure law ∧
    ∃ P : (n : ℕ) → QueryPolicy Ω n, ∀ n, k ≤ n →
      (P n).QueryBound k (q*n+1) ∧ Admissible law (P n).compile k ∧
      ∀ f : Objective n, Nonnegative f → Submodular f →
        r * optimum k f ≤ expectedValue law (P n).compile k f

end SubmodularSecretary.GeneralEveryK
end

/-! ## GreedyBeta -/
section
namespace SubmodularSecretary
open Finset

theorem greedySigma_bounds (n : ℕ) (hn : 2 ≤ n) :
    1 ≤ greedySigma n ∧ greedySigma n ≤ n-1 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have he := Real.exp_one_gt_two
  have hep := Real.exp_pos (1 : ℝ)
  refine ⟨le_max_left _ _, max_le (by omega) ?_⟩
  have hf := Nat.floor_le (div_nonneg (Nat.cast_nonneg n) hep.le)
  have hd : (n : ℝ)/Real.exp 1 ≤ (n : ℝ)-1 :=
    (div_le_iff₀ hep).mpr (by nlinarith)
  have h := hf.trans hd
  have hcast : ((n-1 : ℕ) : ℝ) = (n : ℝ)-1 := by rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  rw [← hcast] at h
  exact_mod_cast h

theorem greedySigma_eq_floor (n : ℕ) (hn : 3 ≤ n) :
    greedySigma n = ⌊(n : ℝ)/Real.exp 1⌋₊ := by
  apply max_eq_right
  apply Nat.le_floor
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  apply (le_div_iff₀ (Real.exp_pos 1)).mpr
  norm_num only [Nat.cast_one, one_mul]
  linarith [Real.exp_one_lt_three]

theorem greedyBeta_trapezoid (n s : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n) :
    (s : ℝ)/n*Real.log (1/((s : ℝ)/n)) + (1-(s : ℝ)/n)/(2*n) ≤ greedyBeta n s := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hn0 : (0 : ℝ) < n := hs0.trans_le (by exact_mod_cast hsn)
  have h := mul_le_mul_of_nonneg_left (harmonic_trapezoid n s hs hsn) (div_nonneg hs0.le hn0.le)
  have hl : Real.log (n : ℝ)-Real.log (s : ℝ) = Real.log (1/((s : ℝ)/n)) := by
    rw [← Real.log_div (ne_of_gt hn0) (ne_of_gt hs0)]
    congr 1; field_simp
  rw [hl] at h
  calc
    _ = (s : ℝ)/n*(Real.log (1/((s : ℝ)/n))+(1/(s : ℝ)-1/(n : ℝ))/2) := by field_simp <;> ring
    _ ≤ _ := h

/-- A quadratic lower bound at the maximizer of y log(1/y), from log z ≤ z−1. -/
theorem entropy_peak_lower (y : ℝ) (hy : 0 < y) :
    1/Real.exp 1-Real.exp 1*(1/Real.exp 1-y)^2 ≤ y*Real.log (1/y) := by
  have he := Real.exp_pos (1 : ℝ)
  have h := Real.log_le_sub_one_of_pos (mul_pos he hy)
  rw [Real.log_mul (ne_of_gt he) (ne_of_gt hy), Real.log_exp] at h
  have hm := mul_le_mul_of_nonneg_left h hy.le
  rw [Real.log_div (by norm_num) (ne_of_gt hy), Real.log_one]
  have hid : 1/Real.exp 1-Real.exp 1*(1/Real.exp 1-y)^2 = 2*y-Real.exp 1*y^2 := by
    field_simp <;> ring
  rw [hid]
  nlinarith

theorem greedyBeta_large_strict (n : ℕ) (hn : 12 ≤ n) :
    Real.exp (-1) < greedyBeta n (greedySigma n) := by
  let s := greedySigma n
  let y : ℝ := s/n
  have hs := greedySigma_bounds n (by omega)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by dsimp [s]; omega)
  have hnR : (12 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have he := Real.exp_pos (1 : ℝ)
  have hy0 : 0 < y := div_pos hs0 hn0
  have hfloor : (s : ℝ) ≤ (n : ℝ)/Real.exp 1 := by
    dsimp [s]; rw [greedySigma_eq_floor n (by omega)]
    exact Nat.floor_le (by positivity)
  have hfloor' : (n : ℝ)/Real.exp 1 < (s : ℝ)+1 := by
    dsimp [s]; rw [greedySigma_eq_floor n (by omega)]
    exact Nat.lt_floor_add_one _
  have hyp : y ≤ 1/Real.exp 1 := by
    dsimp [y]
    apply (div_le_iff₀ hn0).mpr
    simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul] using hfloor
  have hδ : 1/Real.exp 1-y ≤ 1/(n : ℝ) := by
    calc
      _ = ((n : ℝ)/Real.exp 1-s)/n := by dsimp [y]; field_simp <;> ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hn0.le
  have hδ0 : 0 ≤ 1/Real.exp 1-y := sub_nonneg.mpr hyp
  have hδ2 : (1/Real.exp 1-y)^2 ≤ (1/(n : ℝ))^2 := by nlinarith
  have herr : Real.exp 1*(1/Real.exp 1-y)^2 < 3/(n : ℝ)^2 := by
    calc
      _ ≤ Real.exp 1*(1/(n : ℝ))^2 := mul_le_mul_of_nonneg_left hδ2 he.le
      _ = Real.exp 1/(n : ℝ)^2 := by ring
      _ < _ := div_lt_div_of_pos_right Real.exp_one_lt_three (sq_pos_of_pos hn0)
  have hyhalf : y ≤ 1/2 := hyp.trans ((div_le_div_iff₀ he (by norm_num)).mpr (by linarith [Real.exp_one_gt_two]))
  have hc : 3/(n : ℝ)^2 ≤ (1-y)/(2*n) := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hn0) (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_right hyhalf (sq_nonneg (n : ℝ))
    nlinarith
  have hb := greedyBeta_trapezoid n s hs.1 (by dsimp [s]; omega)
  have hp := entropy_peak_lower y hy0
  rw [Real.exp_neg, ← one_div]
  change _ < greedyBeta n s
  change y*Real.log (1/y)+(1-y)/(2*n) ≤ greedyBeta n s at hb
  linarith

end SubmodularSecretary
end

/-! ## GreedyBetaStrict -/
section
namespace SubmodularSecretary
open Finset

theorem greedyBetaStrict : GreedyBetaStrict := by
  intro n hn
  by_cases hlarge : 12 ≤ n
  · exact greedyBeta_large_strict n hlarge
  have hupper : n ≤ 11 := by omega
  have he := Real.exp_pos (1 : ℝ)
  have heL := Real.exp_one_gt_d9
  have heU := Real.exp_one_lt_d9
  have hfloor (m q : ℕ) (hl : (q : ℝ)*Real.exp 1 ≤ m)
      (hu : (m : ℝ) < (q+1 : ℝ)*Real.exp 1) : ⌊(m : ℝ)/Real.exp 1⌋₊ = q := by
    apply (Nat.floor_eq_iff (by positivity)).mpr
    exact ⟨(le_div_iff₀ he).mpr hl, (div_lt_iff₀ he).mpr hu⟩
  interval_cases n
  · have hs : greedySigma 2 = 1 := by
      unfold greedySigma
      rw [hfloor 2 0 (by norm_num <;> nlinarith) (by norm_num <;> nlinarith)]
      norm_num
    rw [hs]
    norm_num [greedyBeta, sum_Ico_succ_top]
    rw [Real.exp_neg, ← one_div]
    apply (div_lt_iff₀ he).mpr
    norm_num
    nlinarith
  · have hs : greedySigma 3 = 1 := by
      unfold greedySigma
      rw [hfloor 3 1 (by norm_num <;> nlinarith) (by norm_num <;> nlinarith)]
      norm_num
    rw [hs]
    norm_num [greedyBeta, sum_Ico_succ_top]
    rw [Real.exp_neg, ← one_div]
    apply (div_lt_iff₀ he).mpr
    norm_num
    nlinarith
  · have hs : greedySigma 4 = 1 := by
      unfold greedySigma
      rw [hfloor 4 1 (by norm_num <;> nlinarith) (by norm_num <;> nlinarith)]
      norm_num
    rw [hs]
    norm_num [greedyBeta, sum_Ico_succ_top]
    rw [Real.exp_neg, ← one_div]
    apply (div_lt_iff₀ he).mpr
    norm_num
    nlinarith
  · have hs : greedySigma 5 = 1 := by
      unfold greedySigma
      rw [hfloor 5 1 (by norm_num <;> nlinarith) (by norm_num <;> nlinarith)]
      norm_num
    rw [hs]
    norm_num [greedyBeta, sum_Ico_succ_top]
    rw [Real.exp_neg, ← one_div]
    apply (div_lt_iff₀ he).mpr
    norm_num
    nlinarith
  · have hs : greedySigma 6 = 2 := by
      unfold greedySigma
      rw [hfloor 6 2 (by norm_num <;> nlinarith) (by norm_num <;> nlinarith)]
      norm_num
    rw [hs]
    norm_num [greedyBeta, sum_Ico_succ_top]
    rw [Real.exp_neg, ← one_div]
    apply (div_lt_iff₀ he).mpr
    norm_num
    nlinarith
  · have hs : greedySigma 7 = 2 := by
      unfold greedySigma
      rw [hfloor 7 2 (by norm_num <;> nlinarith) (by norm_num <;> nlinarith)]
      norm_num
    rw [hs]
    norm_num [greedyBeta, sum_Ico_succ_top]
    rw [Real.exp_neg, ← one_div]
    apply (div_lt_iff₀ he).mpr
    norm_num
    nlinarith
  · have hs : greedySigma 8 = 2 := by
      unfold greedySigma
      rw [hfloor 8 2 (by norm_num <;> nlinarith) (by norm_num <;> nlinarith)]
      norm_num
    rw [hs]
    norm_num [greedyBeta, sum_Ico_succ_top]
    rw [Real.exp_neg, ← one_div]
    apply (div_lt_iff₀ he).mpr
    norm_num
    nlinarith
  · have hs : greedySigma 9 = 3 := by
      unfold greedySigma
      rw [hfloor 9 3 (by norm_num <;> nlinarith) (by norm_num <;> nlinarith)]
      norm_num
    rw [hs]
    norm_num [greedyBeta, sum_Ico_succ_top]
    rw [Real.exp_neg, ← one_div]
    apply (div_lt_iff₀ he).mpr
    norm_num
    nlinarith
  · have hs : greedySigma 10 = 3 := by
      unfold greedySigma
      rw [hfloor 10 3 (by norm_num <;> nlinarith) (by norm_num <;> nlinarith)]
      norm_num
    rw [hs]
    norm_num [greedyBeta, sum_Ico_succ_top]
    rw [Real.exp_neg, ← one_div]
    apply (div_lt_iff₀ he).mpr
    norm_num
    nlinarith
  · have hs : greedySigma 11 = 4 := by
      unfold greedySigma
      rw [hfloor 11 4 (by norm_num <;> nlinarith) (by norm_num <;> nlinarith)]
      norm_num
    rw [hs]
    norm_num [greedyBeta, sum_Ico_succ_top]
    rw [Real.exp_neg, ← one_div]
    apply (div_lt_iff₀ he).mpr
    norm_num
    nlinarith

end SubmodularSecretary
end

/-! ## GeneralEveryK.SingletonPolicy -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset MeasureTheory

/-- Higher singleton values win; larger labels break ties. -/
abbrev Priority (n : ℕ) := ℝ ×ₗ Fin n

def singletonPriority {n : ℕ} (f : Objective n) (e : Fin n) : Priority n :=
  toLex (f {e}, e)

theorem singletonPriority_injective {n : ℕ} (f : Objective n) :
    Function.Injective (singletonPriority f) := by
  intro a b h
  exact congrArg (fun x : Priority n => (ofLex x).2) h

/-- The finite-horizon singleton rule skips s arrivals, then takes the first
proper record. For n ≥ 2 we use s = max 1 floor(n/e); this is a discrete
replacement for the source's time-1/e rule, with the same promised bound.
The hard cap is one. Continuing after an improper record can only help. -/
noncomputable def singletonPolicy (n s : ℕ) : QueryPolicy Unit n where
  State := ℝ × List (Priority n)
  initial := fun _ b => (b, [])
  step := fun st _ _ e => .ask {e} (fun v =>
    .pure ((st.1, st.2 ++ [toLex (v,e)]),
      decide (s ≤ st.2.length ∧ st.1 < v ∧ ∀ w ∈ st.2, w < toLex (v,e))))

theorem singleton_queryBound (n s : ℕ) :
    (singletonPolicy n s).QueryBound 1 (n+1) := by
  simpa using (QueryPolicy.queryBound_of_step (singletonPolicy n s) 1 1 (by
    intro st seen accepted e x
    exact ⟨0, by omega, trivial⟩))

noncomputable def singletonLaw : Measure Unit := Measure.dirac ()

instance : IsProbabilityMeasure singletonLaw := by unfold singletonLaw; infer_instance

theorem singleton_admissible (n s : ℕ) :
    Admissible singletonLaw (singletonPolicy n s).compile 1 := by
  intro f π
  have h : IntegrableOn (fun seed => f (output (singletonPolicy n s).compile 1 f seed π))
      Set.univ singletonLaw := IntegrableOn.of_finite (Set.toFinite _)
  simpa using h

theorem runList_append_one {Ω : Type} {n : ℕ} (P : Policy Ω n) (k : ℕ)
    (f : Objective n) (seed : Ω) (l : List (Fin n)) (e : Fin n) :
    runList P k f seed (l ++ [e]) = advance P k f (runList P k f seed l) e := by
  simp [runList, List.foldl_append]

theorem singleton_advance_memory {n : ℕ} (s : ℕ) (f : Objective n)
    (st : ExecutionState (singletonPolicy n s).compile) (e : Fin n) :
    (advance (singletonPolicy n s).compile 1 f st e).memory =
      ((st.memory.1.1, st.memory.1.2 ++ [singletonPriority f e]), st.memory.2+1) := by
  have ho : ({e} : Finset (Fin n)) ∩ insert e st.seen = {e} :=
    inter_eq_left.mpr (singleton_subset_iff.mpr (mem_insert_self _ _))
  simp only [advance, QueryPolicy.compile, singletonPolicy, QueryTree.eval,
    Observation.value, ho, singletonPriority]

theorem singleton_advance_accept {n : ℕ} (s : ℕ) (f : Objective n)
    (st : ExecutionState (singletonPolicy n s).compile) (e : Fin n) :
    (advance (singletonPolicy n s).compile 1 f st e).accepted =
      if s ≤ st.memory.1.2.length ∧ st.memory.1.1 < f {e} ∧
          (∀ w ∈ st.memory.1.2, w < singletonPriority f e) ∧ st.accepted.card < 1
      then insert e st.accepted else st.accepted := by
  have ho : ({e} : Finset (Fin n)) ∩ insert e st.seen = {e} :=
    inter_eq_left.mpr (singleton_subset_iff.mpr (mem_insert_self _ _))
  simp only [advance, QueryPolicy.compile, singletonPolicy, QueryTree.eval,
    Observation.value, singletonPriority, decide_eq_true_eq]
  change (if (s ≤ st.memory.1.2.length ∧ st.memory.1.1 < f ({e} ∩ insert e st.seen) ∧
      ∀ w ∈ st.memory.1.2, w < toLex (f ({e} ∩ insert e st.seen), e)) ∧
      st.accepted.card < 1 then insert e st.accepted else st.accepted) = _
  rw [ho]
  simp only [and_assoc]
  rfl

/-- Initial maximum and query history are exact, even after the cap is reached. -/
theorem singleton_run_memory {n : ℕ} (s : ℕ) (f : Objective n) (l : List (Fin n)) :
    (runList (singletonPolicy n s).compile 1 f () l).memory =
      ((f ∅, l.map (singletonPriority f)), l.length+1) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | @append_singleton l e ih =>
    rw [runList_append_one, singleton_advance_memory, ih]
    simp [List.map_append, Nat.add_assoc]
    rfl

theorem singleton_step_accept {n : ℕ} (s : ℕ) (f : Objective n)
    (l : List (Fin n)) (e : Fin n) :
    (runList (singletonPolicy n s).compile 1 f () (l ++ [e])).accepted =
      if s ≤ l.length ∧ f ∅ < f {e} ∧
          (∀ a ∈ l, singletonPriority f a < singletonPriority f e) ∧
          (runList (singletonPolicy n s).compile 1 f () l).accepted.card < 1
      then insert e (runList (singletonPolicy n s).compile 1 f () l).accepted
      else (runList (singletonPolicy n s).compile 1 f () l).accepted := by
  rw [runList_append_one, singleton_advance_accept, singleton_run_memory]
  simp

/-- On every path the empty-set value is retained or strictly improved. -/
theorem singleton_value_baseline {n : ℕ} (s : ℕ) (f : Objective n) (l : List (Fin n)) :
    f ∅ ≤ f (runList (singletonPolicy n s).compile 1 f () l).accepted := by
  induction l using List.reverseRecOn with
  | nil => exact le_rfl
  | @append_singleton l e ih =>
    rw [singleton_step_accept]
    split_ifs with h
    · have hempty := Finset.card_eq_zero.mp (by omega :
        (runList (singletonPolicy n s).compile 1 f () l).accepted.card = 0)
      simpa [hempty] using h.2.1.le
    · exact ih

/-- A rejected prefix leaves the accepted set empty. -/
theorem singleton_no_record {n : ℕ} (s : ℕ) (f : Objective n) (l : List (Fin n))
    (h : ∀ (pre : List (Fin n)) (e : Fin n) (post : List (Fin n)),
      l = pre ++ e :: post → s ≤ pre.length →
      ∃ a ∈ pre, singletonPriority f e ≤ singletonPriority f a) :
    (runList (singletonPolicy n s).compile 1 f () l).accepted = ∅ := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | @append_singleton l e ih =>
    have hl : (runList (singletonPolicy n s).compile 1 f () l).accepted = ∅ := by
      apply ih
      intro pre x post he hs
      apply h pre x (post ++ [e])
      · simp [he, List.append_assoc]
      · exact hs
    rw [singleton_step_accept, hl]
    split_ifs with ha
    · obtain ⟨a, ha', hle⟩ := h l e [] (by simp) ha.1
      exact False.elim ((not_lt_of_ge hle) (ha.2.2.1 a ha'))
    · rfl

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.RecordCounting -/
section
/-! Exact finite-permutation counting for the one-choice secretary rule. -/
namespace SubmodularSecretary.GeneralEveryK
open Finset

variable {n : ℕ} {α : Type*} [LinearOrder α]

/-- Position a holds the largest priority among the first j arrivals. -/
def PrefixBest (score : Fin n → α) (π : Equiv.Perm (Fin n)) (j : ℕ)
    (a : Fin n) : Prop :=
  a.val < j ∧ ∀ b : Fin n, b.val < j → score (π b) ≤ score (π a)

instance (score : Fin n → α) (π : Equiv.Perm (Fin n)) (j : ℕ) (a : Fin n) :
    Decidable (PrefixBest score π j a) := inferInstanceAs (Decidable (_ ∧ _))

theorem prefixBest_unique (score : Fin n → α) (hs : Function.Injective score)
    (π : Equiv.Perm (Fin n)) (j : ℕ) {a b : Fin n}
    (ha : PrefixBest score π j a) (hb : PrefixBest score π j b) : a = b :=
  π.injective (hs (le_antisymm (hb.2 a ha.1) (ha.2 b hb.1)))

theorem prefixBest_exists (score : Fin n → α) (π : Equiv.Perm (Fin n))
    (j : ℕ) (hj : 0 < j) (hjn : j ≤ n) :
    ∃ a, PrefixBest score π j a := by
  classical
  let S := (univ : Finset (Fin n)).filter (fun a => a.val < j)
  have hS : S.Nonempty := ⟨⟨0, by omega⟩, by simp [S, hj]⟩
  obtain ⟨a, ha, hmax⟩ := S.exists_max_image (score ∘ π) hS
  exact ⟨a, (mem_filter.mp ha).2, fun b hb => hmax b (by simp [S, hb])⟩

theorem prefixBest_swap (score : Fin n → α) (π : Equiv.Perm (Fin n))
    (j : ℕ) (a b : Fin n) (ha : a.val < j) (hb : b.val < j) :
    PrefixBest score (π * Equiv.swap a b) j b ↔ PrefixBest score π j a := by
  have preserve (c : Fin n) (hc : c.val < j) : (Equiv.swap a b c).val < j := by
    by_cases hca : c = a
    · subst c; simpa using hb
    by_cases hcb : c = b
    · subst c; simpa using ha
    simpa [Equiv.swap_apply_of_ne_of_ne hca hcb] using hc
  constructor
  · intro h
    refine ⟨ha, fun c hc => ?_⟩
    simpa [Equiv.Perm.mul_apply] using h.2 (Equiv.swap a b c) (preserve c hc)
  · intro h
    refine ⟨hb, fun c hc => ?_⟩
    simpa [Equiv.Perm.mul_apply] using h.2 (Equiv.swap a b c) (preserve c hc)

/-- All positions of the best prefix item have equal mass, even conditioning
on a specified item occupying the next position. -/
theorem prefixBest_fiber_card (score : Fin n → α) (j : Fin n) (e a b : Fin n)
    (ha : a.val < j.val) (hb : b.val < j.val) :
    (univ.filter (fun π : Equiv.Perm (Fin n) =>
      π j = e ∧ PrefixBest score π j.val a)).card =
    (univ.filter (fun π : Equiv.Perm (Fin n) =>
      π j = e ∧ PrefixBest score π j.val b)).card := by
  classical
  let swap := fun π : Equiv.Perm (Fin n) => π * Equiv.swap a b
  have hj : Equiv.swap a b j = j :=
    Equiv.swap_apply_of_ne_of_ne (by intro h; subst j; omega) (by intro h; subst j; omega)
  have ht (π : Equiv.Perm (Fin n)) : swap (swap π) = π := by simp [swap, mul_assoc]
  apply card_nbij' swap swap
  · intro π hπ
    obtain ⟨he, hp⟩ := (mem_filter.mp hπ).2
    exact mem_filter.mpr ⟨mem_univ _, by simpa [swap, Equiv.Perm.mul_apply, hj] using he,
      (prefixBest_swap score π j.val a b ha hb).mpr hp⟩
  · intro π hπ
    obtain ⟨he, hp⟩ := (mem_filter.mp hπ).2
    refine mem_filter.mpr ⟨mem_univ _, by simpa [swap, Equiv.Perm.mul_apply, hj] using he, ?_⟩
    simpa [swap, Equiv.swap_comm a b] using
      (prefixBest_swap score π j.val b a hb ha).mpr hp
  · intro π _; exact ht π
  · intro π _; exact ht π

/-- A designated item is equally likely at each position of a uniform permutation. -/
theorem position_fiber_card (j : Fin n) (e : Fin n) :
    n * (univ.filter (fun π : Equiv.Perm (Fin n) => π j = e)).card =
      Fintype.card (Equiv.Perm (Fin n)) := by
  classical
  have heq (d : Fin n) :
      (univ.filter (fun π : Equiv.Perm (Fin n) => π j = d)).card =
      (univ.filter (fun π : Equiv.Perm (Fin n) => π j = e)).card := by
    apply card_nbij' (fun π => Equiv.swap d e * π) (fun π => Equiv.swap d e * π)
    · intro π hπ
      have he : π j = d := by simpa using hπ
      simp [Equiv.Perm.mul_apply, he]
    · intro π hπ
      have he : π j = e := by simpa using hπ
      simp [Equiv.Perm.mul_apply, he]
    · intro π _; simp [← mul_assoc]
    · intro π _; simp [← mul_assoc]
  have ht := sum_card_fiberwise_eq_card_filter (univ : Finset (Equiv.Perm (Fin n)))
    (univ : Finset (Fin n)) (fun π => π j)
  simpa [heq] using ht


noncomputable def prefixWinner (score : Fin n → α) (j : Fin n) (hj : 0 < j.val)
    (π : Equiv.Perm (Fin n)) : Fin n :=
  Classical.choose (prefixBest_exists score π j.val hj j.isLt.le)

theorem prefixWinner_spec (score : Fin n → α) (j : Fin n) (hj : 0 < j.val)
    (π : Equiv.Perm (Fin n)) : PrefixBest score π j.val (prefixWinner score j hj π) :=
  Classical.choose_spec (prefixBest_exists score π j.val hj j.isLt.le)

theorem prefixWinner_eq_iff (score : Fin n → α) (hs : Function.Injective score)
    (j : Fin n) (hj : 0 < j.val) (π : Equiv.Perm (Fin n)) (a : Fin n) :
    prefixWinner score j hj π = a ↔ PrefixBest score π j.val a := by
  constructor
  · intro h; rw [← h]; exact prefixWinner_spec score j hj π
  · intro h; exact prefixBest_unique score hs π j.val (prefixWinner_spec score j hj π) h

/-- Exact secretary success mass at the designated best item's position. -/
theorem secretary_position_mass (score : Fin n → α) (hs : Function.Injective score)
    (j : Fin n) (s : ℕ) (hs0 : 0 < s) (hsj : s ≤ j.val) (e : Fin n) :
    permutationAverage (fun π : Equiv.Perm (Fin n) =>
      if π j = e ∧ (prefixWinner score j (by omega) π).val < s then (1 : ℝ) else 0) =
      (s : ℝ) / (n * j.val) := by
  classical
  let hj : 0 < j.val := by omega
  let a : Fin n := ⟨0, by omega⟩
  let F := (univ : Finset (Equiv.Perm (Fin n))).filter (fun π => π j = e)
  let C := (F.filter (fun π => prefixWinner score j hj π = a)).card
  have hcard (b : Fin n) (hb : b < j) :
      (F.filter (fun π => prefixWinner score j hj π = b)).card = C := by
    simp only [C, F, filter_filter, prefixWinner_eq_iff score hs]
    exact prefixBest_fiber_card score j e b a hb (by simp [a]; exact hj)
  have htotal : j.val * C = F.card := by
    have h := sum_card_fiberwise_eq_card_filter F (Iio j) (prefixWinner score j hj)
    have hin : F.filter (fun π => prefixWinner score j hj π ∈ Iio j) = F := by
      apply filter_true_of_mem
      intro π _
      exact mem_Iio.mpr (prefixWinner_spec score j hj π).1
    rw [hin, sum_congr rfl (fun b hb => hcard b (mem_Iio.mp hb))] at h
    simpa using h
  have hgood : (F.filter (fun π => (prefixWinner score j hj π).val < s)).card = s*C := by
    let t : Fin n := ⟨s, by omega⟩
    have h := sum_card_fiberwise_eq_card_filter F (Iio t) (prefixWinner score j hj)
    have he : ∀ b ∈ Iio t, (F.filter (fun π => prefixWinner score j hj π = b)).card = C := by
      intro b hb
      apply hcard b
      have := mem_Iio.mp hb
      change b.val < s at this
      change b.val < j.val
      omega
    rw [sum_congr rfl he] at h
    simpa [t, Fin.lt_def] using h.symm
  have hpos := position_fiber_card j e
  change n * F.card = _ at hpos
  have hrel : n * j.val * C = Fintype.card (Equiv.Perm (Fin n)) := by
    rw [mul_assoc, htotal, hpos]
  have hrelR : (n : ℝ) * j.val * C = Fintype.card (Equiv.Perm (Fin n)) := by
    exact_mod_cast hrel
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hjR : (j.val : ℝ) ≠ 0 := by exact_mod_cast (show j.val ≠ 0 by omega)
  have hperm : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hcount : (∑ π : Equiv.Perm (Fin n),
      if π j = e ∧ (prefixWinner score j hj π).val < s then (1 : ℝ) else 0) = s*C := by
    rw [sum_boole]
    have he : (univ.filter (fun π : Equiv.Perm (Fin n) =>
        π j = e ∧ (prefixWinner score j hj π).val < s)) =
        F.filter (fun π => (prefixWinner score j hj π).val < s) := by
      simp [F, filter_filter]
    rw [he, hgood, Nat.cast_mul]
  unfold permutationAverage
  rw [hcount]
  apply (eq_div_iff (mul_ne_zero hn hjR)).mpr
  calc
    _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
        ((n : ℝ) * j.val * C) * s := by ring
    _ = s := by rw [hrelR]; field_simp

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.SingletonSuccess -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset MeasureTheory

/-- A full cap freezes the accepted set for any continuation. -/
theorem fold_full {Ω : Type} {n : ℕ} (P : Policy Ω n) (k : ℕ)
    (f : Objective n) (l : List (Fin n)) (st : ExecutionState P)
    (h : k ≤ st.accepted.card) :
    (l.foldl (advance P k f) st).accepted = st.accepted := by
  induction l generalizing st with
  | nil => rfl
  | cons e l ih =>
    have he : (advance P k f st e).accepted = st.accepted := by
      simp [advance, not_lt.mpr h]
    change (l.foldl _ (advance P k f st e)).accepted = _
    rw [ih _ (by simpa [he] using h), he]

/-- If the sample contains the maximum of a prefix, no later item in that
prefix is a record, so the one-choice rule has not accepted anything. -/
theorem singleton_no_record_of_sample {n : ℕ} (s : ℕ) (f : Objective n)
    (l : List (Fin n)) (a : Fin n) (ha : a ∈ l.take s)
    (hmax : ∀ e ∈ l, singletonPriority f e ≤ singletonPriority f a) :
    (runList (singletonPolicy n s).compile 1 f () l).accepted = ∅ := by
  apply singleton_no_record
  intro pre e post he hs
  refine ⟨a, ?_, hmax e (by simp [he])⟩
  rw [he, List.take_append_of_le_length hs] at ha
  exact List.mem_of_mem_take ha

theorem arrivalPrefix_take {n : ℕ} (π : Equiv.Perm (Fin n)) (j s : ℕ)
    (h : s ≤ j) : (arrivalPrefix π j).take s = arrivalPrefix π s := by
  simp [arrivalPrefix, ← List.map_take, List.take_take, Nat.min_eq_left h]

/-- Favorable permutation event implies actual selection of the best element. -/
theorem singleton_success {n : ℕ} (s : ℕ) (f : Objective n)
    (π : Equiv.Perm (Fin n)) (j : Fin n) (hs0 : 0 < s) (hsj : s ≤ j.val)
    (e : Fin n) (he : π j = e)
    (hbest : ∀ a, singletonPriority f a ≤ singletonPriority f e)
    (hproper : f ∅ < f {e})
    (hwin : (prefixWinner (singletonPriority f) j (by omega) π).val < s) :
    output (singletonPolicy n s).compile 1 f () π = {e} := by
  let a := prefixWinner (singletonPriority f) j (by omega) π
  have haspec := prefixWinner_spec (singletonPriority f) j (by omega) π
  have hnone : (runList (singletonPolicy n s).compile 1 f () (arrivalPrefix π j.val)).accepted = ∅ := by
    apply singleton_no_record_of_sample s f _ (π a)
    · rw [arrivalPrefix_take π j.val s hsj, mem_arrivalPrefix]
      simpa using hwin
    · intro b hb
      have hpos := (mem_arrivalPrefix π j.val b).mp hb
      simpa [a] using haspec.2 (π.symm b) hpos
  have hlt : ∀ b ∈ arrivalPrefix π j.val,
      singletonPriority f b < singletonPriority f (π j) := by
    intro b hb
    apply lt_of_le_of_ne (by simpa [he] using hbest b)
    intro h
    have hbe := singletonPriority_injective f h
    have hpos := (mem_arrivalPrefix π j.val b).mp hb
    rw [hbe, Equiv.symm_apply_apply] at hpos
    exact (lt_irrefl _) hpos
  have hlen : (arrivalPrefix π j.val).length = j.val := by
    simp [arrivalPrefix, Nat.min_eq_left j.isLt.le]
  have hchosen : (runList (singletonPolicy n s).compile 1 f ()
      (arrivalPrefix π (j.val+1))).accepted = {e} := by
    rw [arrivalPrefix_succ, singleton_step_accept]
    simp only [hnone, hlen, hsj, he, hproper, true_and, card_empty, Nat.zero_lt_one, and_true]
    rw [if_pos (by simpa [he] using hlt)]
    simp
  let full := (List.finRange n).map π
  have hdecomp : full = arrivalPrefix π (j.val+1) ++ full.drop (j.val+1) := by
    simpa only [full, arrivalPrefix, List.map_take] using
      (List.take_append_drop (j.val+1) full).symm
  change (runList (singletonPolicy n s).compile 1 f () full).accepted = _
  rw [hdecomp]
  simp only [runList, List.foldl_append]
  change ((full.drop (j.val+1)).foldl (advance (singletonPolicy n s).compile 1 f)
    (runList (singletonPolicy n s).compile 1 f () (arrivalPrefix π (j.val+1)))).accepted = _
  rw [fold_full _ _ _ _ _ (by rw [hchosen]; simp), hchosen]

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.SingletonExpectation -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset MeasureTheory

/-- The usual favorable event: the best item is at j, and the largest priority
among the preceding items was in the rejected sample. -/
def SecretaryEvent {n : ℕ} {α : Type*} [LinearOrder α] (score : Fin n → α)
    (s : ℕ) (e : Fin n) (π : Equiv.Perm (Fin n)) (j : Fin n) : Prop :=
  π j = e ∧ s ≤ j.val ∧ ∃ a : Fin n, a.val < s ∧ PrefixBest score π j.val a

instance {n : ℕ} {α : Type*} [LinearOrder α] (score : Fin n → α)
    (s : ℕ) (e : Fin n) (π : Equiv.Perm (Fin n)) (j : Fin n) :
    Decidable (SecretaryEvent score s e π j) := inferInstanceAs (Decidable (_ ∧ _))

theorem secretaryEvent_iff {n : ℕ} {α : Type*} [LinearOrder α]
    (score : Fin n → α) (hs : Function.Injective score)
    (s : ℕ) (hs0 : 0 < s) (e : Fin n) (π : Equiv.Perm (Fin n))
    (j : Fin n) (hsj : s ≤ j.val) :
    SecretaryEvent score s e π j ↔
      π j = e ∧ (prefixWinner score j (by omega) π).val < s := by
  constructor
  · rintro ⟨he, _, a, ha, hp⟩
    exact ⟨he, (prefixWinner_eq_iff score hs j (by omega) π a).mpr hp ▸ ha⟩
  · rintro ⟨he, hw⟩
    exact ⟨he, hsj, _, hw, prefixWinner_spec score j (by omega) π⟩

theorem secretary_event_mass {n : ℕ} {α : Type*} [LinearOrder α]
    (score : Fin n → α) (hs : Function.Injective score)
    (s : ℕ) (hs0 : 0 < s) (e : Fin n) (j : Fin n) :
    permutationAverage (fun π => if SecretaryEvent score s e π j then (1 : ℝ) else 0) =
      if s ≤ j.val then (s : ℝ)/(n*j.val) else 0 := by
  by_cases hsj : s ≤ j.val
  · simp_rw [secretaryEvent_iff score hs s hs0 e _ j hsj]
    rw [secretary_position_mass score hs j s hs0 hsj e, if_pos hsj]
  · have hn (π : Equiv.Perm (Fin n)) : ¬SecretaryEvent score s e π j := fun h => hsj h.2.1
    simp [hn, hsj]

theorem secretary_event_sum {n : ℕ} {α : Type*} [LinearOrder α]
    (score : Fin n → α) (hs : Function.Injective score)
    (s : ℕ) (hs0 : 0 < s) (e : Fin n) :
    permutationAverage (fun π => ∑ j : Fin n,
      if SecretaryEvent score s e π j then (1 : ℝ) else 0) = greedyBeta n s := by
  have hswap : permutationAverage (fun π => ∑ j : Fin n,
      if SecretaryEvent score s e π j then (1 : ℝ) else 0) =
      ∑ j : Fin n, permutationAverage (fun π =>
        if SecretaryEvent score s e π j then (1 : ℝ) else 0) := by
    simp only [permutationAverage, mul_sum]
    rw [sum_comm]
  rw [hswap]
  simp_rw [secretary_event_mass score hs s hs0 e]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ =>
    if s ≤ j then (s : ℝ)/((n : ℝ)*(j : ℝ)) else 0) n]
  have hi : (range n).filter (fun j => s ≤ j) = Ico s n := by ext j; simp; omega
  rw [← sum_filter, hi]
  unfold greedyBeta
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

/-- Finite-horizon probability analysis is connected to the actual compiled
one-query-per-arrival policy, not merely an abstract selection map. -/
theorem singleton_expected_lower {n : ℕ} (s : ℕ) (hs : 0 < s)
    (f : Objective n) (hnon : Nonnegative f) (e : Fin n)
    (hbest : ∀ a, singletonPriority f a ≤ singletonPriority f e)
    (hproper : f ∅ < f {e}) :
    greedyBeta n s * f {e} ≤ expectedValue singletonLaw (singletonPolicy n s).compile 1 f := by
  classical
  have hpath (π : Equiv.Perm (Fin n)) :
      (∑ j : Fin n, if SecretaryEvent (singletonPriority f) s e π j then (1 : ℝ) else 0) * f {e} ≤
        f (output (singletonPolicy n s).compile 1 f () π) := by
    rw [sum_eq_single (π.symm e)]
    · split_ifs with h
      · have hevent := (secretaryEvent_iff _ (singletonPriority_injective f) s hs e π _ h.2.1).mp h
        rw [singleton_success s f π _ hs h.2.1 e hevent.1 hbest hproper hevent.2]
        simp
      · simpa using hnon (output (singletonPolicy n s).compile 1 f () π)
    · intro j _ hj
      have hno : ¬SecretaryEvent (singletonPriority f) s e π j := by
        intro h
        exact hj (π.injective (h.1.trans (π.apply_symm_apply e).symm))
      simp [hno]
    · simp
  have hav := permutationAverage_mono hpath
  have hmul : permutationAverage (fun π =>
      (∑ j : Fin n, if SecretaryEvent (singletonPriority f) s e π j then (1 : ℝ) else 0) * f {e}) =
      greedyBeta n s * f {e} := by
    simp_rw [mul_comm _ (f {e})]
    rw [permutationAverage_mul, secretary_event_sum _ (singletonPriority_injective f) s hs e,
      mul_comm]
  rw [hmul] at hav
  simpa [expectedValue, singletonLaw, permutationAverage] using hav

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.Statements -/
section
namespace SubmodularSecretary.GeneralEveryK
open MeasureTheory

/-- Chosen solely from n; no objective or optimum advice is used. -/
noncomputable def singletonCutoff (n : ℕ) : ℕ := if n = 1 then 0 else greedySigma n

/-- `ek:lem-singleton`: “accepts at most one element ... E[f(A)] ≥ U/e.
If k=1, then E[f(A)] ≥ OPT/e.” The formal algorithm uses a finite-horizon
cutoff max(1,floor(n/e)) (zero for n=1), and continues after improper records.
It is a replacement algorithm with the same uniform guarantee, not an equality
of implementations with the source's fixed-time cutoff. Submodularity is not
needed for this rule. The query count includes the empty-set query. -/
def SingletonRule : Prop :=
  ∀ n, 1 ≤ n →
    (singletonPolicy n (singletonCutoff n)).QueryBound 1 (n+1) ∧
    Admissible singletonLaw (singletonPolicy n (singletonCutoff n)).compile 1 ∧
    (∀ f seed π, (output (singletonPolicy n (singletonCutoff n)).compile 1 f seed π).card ≤ 1) ∧
    ∀ f : Objective n, Nonnegative f →
      Real.exp (-1) * optimum 1 f ≤
        expectedValue singletonLaw (singletonPolicy n (singletonCutoff n)).compile 1 f

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.SingletonTheorem -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset MeasureTheory

theorem optimum_one_le {n : ℕ} (f : Objective n) (c : ℝ)
    (h0 : f ∅ ≤ c) (h1 : ∀ e, f {e} ≤ c) : optimum 1 f ≤ c := by
  classical
  unfold optimum
  apply sup'_le
  intro S hS
  have hc : S.card ≤ 1 := (mem_filter.mp hS).2
  rcases S.eq_empty_or_nonempty with he | ⟨a, ha⟩
  · simpa [he] using h0
  · have he : S = {a} := by
      ext b
      constructor
      · intro hb; exact mem_singleton.mpr ((card_le_one.mp hc) b hb a ha)
      · intro hb; simpa only [mem_singleton.mp hb] using ha
    simpa [he] using h1 a

theorem singleton_expected_baseline {n : ℕ} (s : ℕ) (f : Objective n) :
    f ∅ ≤ expectedValue singletonLaw (singletonPolicy n s).compile 1 f := by
  have h := permutationAverage_mono (fun π : Equiv.Perm (Fin n) =>
    singleton_value_baseline s f ((List.finRange n).map π))
  rw [permutationAverage_const] at h
  simpa [expectedValue, singletonLaw, permutationAverage, output] using h

theorem singleton_one (f : Objective 1) :
    optimum 1 f ≤ expectedValue singletonLaw (singletonPolicy 1 0).compile 1 f := by
  let e : Fin 1 := 0
  have hpath (π : Equiv.Perm (Fin 1)) :
      optimum 1 f ≤ f (output (singletonPolicy 1 0).compile 1 f () π) := by
    have hfull : (List.finRange 1).map π = [e] := by
      have hp : π = Equiv.refl (Fin 1) := Subsingleton.elim _ _
      subst π
      rfl
    unfold output
    rw [hfull]
    have hc := singleton_step_accept 0 f [] e
    simp only [List.nil_append, List.length_nil, Nat.le_refl, List.not_mem_nil,
      false_implies, implies_true, forall_const] at hc
    have hnil : (runList (singletonPolicy 1 0).compile 1 f () []).accepted = ∅ := rfl
    rw [hnil] at hc
    simp only [card_empty, Nat.zero_lt_one, and_true, true_and, insert_empty_eq] at hc
    rw [hc]
    split_ifs with h
    · apply optimum_one_le f (f {e}) h.le
      intro a; rw [Subsingleton.elim a e]
    · apply optimum_one_le f (f ∅) le_rfl
      intro a; rw [Subsingleton.elim a e]; exact not_lt.mp h
  have h := permutationAverage_mono hpath
  rw [permutationAverage_const] at h
  simpa [expectedValue, singletonLaw, permutationAverage] using h

theorem singleton_large {n : ℕ} (hn : 2 ≤ n) (f : Objective n) (hnon : Nonnegative f) :
    Real.exp (-1) * optimum 1 f ≤
      expectedValue singletonLaw (singletonPolicy n (greedySigma n)).compile 1 f := by
  classical
  obtain ⟨e, _, he⟩ := (univ : Finset (Fin n)).exists_max_image (singletonPriority f)
    ⟨⟨0, by omega⟩, mem_univ _⟩
  have hbest : ∀ a, singletonPriority f a ≤ singletonPriority f e := fun a => he a (mem_univ _)
  have hscalar (a : Fin n) : f {a} ≤ f {e} :=
    Prod.Lex.monotone_fst _ _ (hbest a)
  by_cases hp : f ∅ < f {e}
  · have hop := optimum_one_le f (f {e}) hp.le hscalar
    have hval := singleton_expected_lower (greedySigma n)
      (by have := (greedySigma_bounds n hn).1; omega) f hnon e hbest hp
    calc
      Real.exp (-1) * optimum 1 f ≤ Real.exp (-1) * f {e} :=
        mul_le_mul_of_nonneg_left hop (Real.exp_pos _).le
      _ ≤ greedyBeta n (greedySigma n) * f {e} :=
        mul_le_mul_of_nonneg_right (greedyBetaStrict n hn).le (hnon _)
      _ ≤ _ := hval
  · have hop := optimum_one_le f (f ∅) le_rfl (fun a => (hscalar a).trans (not_lt.mp hp))
    calc
      Real.exp (-1) * optimum 1 f ≤ 1 * optimum 1 f :=
        mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by norm_num))
          (optimum_nonnegative _ _ hnon)
      _ ≤ f ∅ := by simpa using hop
      _ ≤ _ := singleton_expected_baseline _ f

/-- Fully checked uniform 1/e singleton guarantee, using the discrete variant
specified in SingletonRule. No submodularity or normalization is needed. -/
theorem singletonRule : SingletonRule := by
  intro n hn
  refine ⟨singleton_queryBound _ _, singleton_admissible _ _,
    fun f seed π => output_cap _ _ _ _ _, ?_⟩
  intro f hnon
  by_cases h : n = 1
  · subst n
    simp only [singletonCutoff, if_true]
    calc
      Real.exp (-1) * optimum 1 f ≤ 1 * optimum 1 f :=
        mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by norm_num))
          (optimum_nonnegative _ _ hnon)
      _ ≤ _ := by simpa using singleton_one f
  · simp only [singletonCutoff, if_neg h]
    exact singleton_large (by omega) f hnon

end SubmodularSecretary.GeneralEveryK
end
