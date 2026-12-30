import Secretary.HistoryPayoff

/-! The clock law at a birth is determined by the strict past. A purchase at that exact time has zero mass. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (b : Fin n → ℝ)

variable {B : ℝ} {φ : Log n → ℝ}

theorem same_past (c : Fin n → ℝ) (v : ℝ) (h : ∀ s ≤ v, visible b s = visible c s)
    (φ : Log n → ℝ) : mean M f b φ v = mean M f c φ v := by
  apply integral_congr_ae
  filter_upwards with m
  apply integral_congr_ae
  filter_upwards with u
  have he : ∀ a ∈ rings (schedule u) v, visible b a = visible c a :=
    fun a ha => h a (of_decide_eq_true (List.mem_filter.mp ha).2)
  simp only [avg,total,run_eq M f _ he]

theorem strict_past (c : Fin n → ℝ) (hn : 0 < n) {s : ℝ} (hs : s ∈ Set.Icc cutoff 1)
    (h : ∀ v < s, visible b v = visible c v) (hφ : Test B φ) :
    mean M f b φ s = mean M f c φ s := by
  rw [equation M f b hn hφ s hs,equation M f c hn hφ s hs]
  congr 1
  apply intervalIntegral.integral_congr_uIoo
  rw [Set.uIoo_of_le hs.1]
  intro v hv
  dsimp only
  rw [same_past M f b c v (fun a ha => h a (ha.trans_lt hv.2))]
  have hd : drift M f b φ v = drift M f c φ v := by
    funext L
    simp only [drift,h v hv.2]
  rw [hd]

def jumpAt (e : Fin n) (X : StateTest n) (s : ℝ) :=
  let c := Function.update b e 2
  mean M f c (move e s X c) s - mean M f c (stay s X c) s

theorem jump_update (e : Fin n) (X : StateTest n) (s r : ℝ) :
    jumpAt M f (Function.update b e r) e X s = jumpAt M f b e X s := by
  simp [jumpAt]

theorem jump_visible (e : Fin n) {X : StateTest n} (hn : 0 < n)
    {s : ℝ} (hs : s ∈ Set.Icc cutoff 1) (he : s ≤ b e) (h : Observes B X) :
    jumpAt M f b e X s = mean M f b (move e s X b) s -
      mean M f b (X (Function.update (stored s b) e 2)) s := by
  let c := Function.update b e 2
  have hv (v : ℝ) (hvs : v < s) : visible c v = visible b v := by
    rw [show c = Function.update b e 2 from rfl,visible_update b e 2 v (hvs.trans_le he)]
    rw [ite_eq_right (by linarith [hs.2] : ¬ (2:ℝ) ≤ v)]
  have hw : stored s c = Function.update (stored s b) e 2 := by
    ext i
    by_cases hi : i = e <;> simp [stored,c,hi,show ¬ (2:ℝ) ≤ s by linarith [hs.2]]
  unfold jumpAt
  dsimp only
  rw [strict_past M f c b hn hs hv ((move_obs e s h).test c),
    strict_past M f c b hn hs hv ((stay_obs s h).test c)]
  simp only [move,stay,hw,Function.update_idem]

end
end Secretary.Master.History
