import Secretary.HistoryView

/-! Bounded test functions for the birth, purchase and refresh operations. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (b : Fin n → ℝ)

variable (e : Fin n) (t : ℝ) {B : ℝ} {X : StateTest n}

def stay (X : StateTest n) : StateTest n := fun c => X (stored t c)

def move (X : StateTest n) : StateTest n := fun c => X (Function.update (stored t c) e t)

def buy (X : StateTest n) : StateTest n :=
  fun c L => X (stored t c) (L ++ [(t,e)])

def offered (X : StateTest n) (β : ℝ) (L : Log n) :=
  X (Function.update (stored t b) e β) (L ++ [(t,e)])

def change (Y Z : StateTest n) : StateTest n := fun c L =>
  if e ∈ roster M f (bought L) (visible c t) then Y c L - Z c L else 0

theorem stay_obs (h : Observes B X) : Observes B (stay t X) :=
  ⟨fun hc hl => h.1 (stored_meas measurable_const hc) hl,fun _ _ => h.2 _ _⟩

theorem move_obs (h : Observes B X) : Observes B (move e t X) :=
  ⟨fun hc hl => h.1 (update_meas (stored_meas measurable_const hc) _ measurable_const) hl,
    fun _ _ => h.2 _ _⟩

theorem buy_obs (h : Observes B X) : Observes B (buy e t X) :=
  ⟨fun hc hl => h.1 (stored_meas measurable_const hc) (hl.append _ measurable_const),
    fun _ _ => h.2 _ _⟩

theorem offered_family (h : Observes B X) : Family B (offered b e t X) :=
  ⟨fun hu hl => h.1 (update_meas measurable_const _ hu) (hl.append _ measurable_const),
    fun _ _ => h.2 _ _⟩

theorem change_obs {Y Z : StateTest n} (hy : Observes B Y) (hz : Observes B Z) :
    Observes (B+B) (change M f e t Y Z) := by
  constructor
  · intro Ω inst c L hc hl
    obtain ⟨A,hA⟩ := hl.fixed
    simp only [change,hA]
    exact Measurable.ite (hit_meas M f hc measurable_const A e)
      ((hy.1 hc hl).sub (hz.1 hc hl)) measurable_const
  · intro c L
    unfold change
    split
    · exact (norm_sub_le _ _).trans (add_le_add (hy.2 _ _) (hz.2 _ _))
    · have hb := (norm_nonneg _).trans (hy.2 c L)
      simpa using add_nonneg hb hb

def correction (X : StateTest n) := change M f e t (buy e t X) (move e t X)

theorem correction_obs (h : Observes B X) : Observes (B+B) (correction M f e t X) :=
  change_obs M f e t (buy_obs e t h) (move_obs e t h)

theorem correction_insert (X : StateTest n) (he : t < b e) (β : ℝ) (hb : β ≤ t) :
    correction M f e t X (Function.update b e β) =
      nominee M f b e t (delta (offered b e t X) (move e t X b) β) := by
  funext L
  simp only [correction,change,buy,move,nominee,delta,offered,stored_update b t e β hb,
    Function.update_idem,visible_update b e β t he,ite_eq_left hb,roster,currentNominee]
  split <;> simp_all

theorem correction_zero (X : StateTest n) (he : t < b e) :
    mean M f b (correction M f e t X b) t = 0 := by
  have hz : mean M f b (correction M f e t X b) t = mean M f b (fun _ => 0) t := by
    apply mean_congr
    intro L _ ha hi
    have hx := nominee_basis M univ (bought L) (visible b t)
      (fun i => f (insert i (bought L))) ha (subset_univ _) hi
    have hn : e ∉ roster M f (bought L) (visible b t) := fun h =>
      he.not_ge ((mem_visible _ _ _).mp (mem_sdiff.mp (hx.1 h)).1)
    simp [correction,change,hn]
  rw [hz]
  simp [mean,given,avg,total]

end
end Secretary.Master.History
