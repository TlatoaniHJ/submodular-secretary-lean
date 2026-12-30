import Secretary.RingGapForward

/-! Interpret all three refresh rows at a fixed state of the counted
program. Keep the actual oracle scans in the integrand. -/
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

open Residual (birthLaw)
variable (m : Data n) (S out : Items n) (e : Fin n) (t : ℝ)

def useRow (d : Arrival.Tape n) (x : RaceRow n) : Arrival.Tape n :=
  fun a => if a.1 = e then Sum.elim x (fun _ => d a) a.2 else d a

def freshRows (x u v : RaceRow n) : Data n :=
  {m with coins := (useRow e m.coins.1 x,useRow e m.coins.2.1 u,useRow e m.coins.2.2 v)}

def freshBirths (x u v : RaceRow n) :=
  beforeTests M (freshRows m e x u v) S e t (reply f m S out e)

def countedAverage (X : RaceRow n → ℝ) :=
  rowAverage fun u v => ∫ x, readBirths S X (freshBirths M f m S out e t x u v) ∂birthLaw n

variable {M f m S out t}

theorem fresh_sound (h : Sound M f m S out) (x u v : RaceRow n) :
    Sound M f (freshRows m e x u v) S out :=
  ⟨h.subset,h.positive,h.output,h.independent,h.first,h.empty,h.value,h.dominates⟩

theorem fresh_early (h : Sound M f m S out) (hs : m.previous < freeze) (ht : t ≤ freeze)
    (x u v : RaceRow n) :
    freshBirths M f m S out e t x u v = Master.History.batch m.birth
      (choices M (zeroed f) S (m.purchases,m.positive)) m.previous t x := by
  have he : earlyRow (freshRows m e x u v) e = x := by ext; simp [earlyRow,freshRows,useRow]
  have hh := beforeTests_early t (fresh_sound e h x u v) e hs ht
  rw [he] at hh
  exact hh

theorem retain_congr {V : Items n} {a b : RaceRow n} (h : ∀ i ∈ V, a i = b i) :
    retainBirths V a = retainBirths V b := by
  ext i
  by_cases hi : i ∈ V
  · simp [retainBirths,hi,h i hi]
  · simp [retainBirths,hi]

theorem fresh_late (h : Sound M f m S out) (ht : freeze < t)
    (hv : m.purchases ⊆ General.visible S m.birth freeze) (x u v : RaceRow n) :
    let q : State n := (m.purchases,m.positive)
    let c := frozenRow M (zeroed f) S q m.birth m.previous x
    let V := raceLoop M (zeroed f) q e u v t (List.finRange n) (max m.previous freeze)
      (General.visible S c freeze)
    projectBirths S (freshBirths M f m S out e t x u v) = retainBirths V c := by
  have he : earlyRow (freshRows m e x u v) e = x := by ext; simp [earlyRow,freshRows,useRow]
  have hu : waitRow e (freshRows m e x u v) = u := by ext; simp [waitRow,freshRows,useRow]
  have hw : winnerRow e (freshRows m e x u v) = v := by ext; simp [winnerRow,freshRows,useRow]
  have hh := beforeTests_late e t (fresh_sound e h x u v) ht hv
  dsimp only [toFreeze] at hh
  rw [he,hu,hw] at hh
  dsimp only
  have ha : reply f m S out e = reply f (freshRows m e x u v) S out e := rfl
  rw [projectBirths,freshBirths,ha,hh.1]
  exact retain_congr hh.2

theorem countedAverage_eq (h : Sound M f m S out) (hs : start ≤ m.previous)
    (ht : m.previous < t) (hv : m.purchases ⊆ General.visible S m.birth freeze)
    (hb : m.previous < freeze → ∀ i ∈ S, m.birth i ≤ m.previous) (X : RaceRow n → ℝ) :
    countedAverage M f m S out e t X =
      gapAverage M (zeroed f) S (m.purchases,m.positive) m.birth m.previous e t X := by
  rcases le_or_gt t freeze with h₁ | h₁
  · have hp := ht.trans_le h₁
    rw [gap_early _ _ _ _ _ e hs hp (hb hp) h₁]
    simp only [countedAverage,rowAverage,fresh_early e h hp h₁,
      integral_const,probReal_univ,one_smul,earlyAverage]
  rw [gapAverage,ite_eq_right h₁.not_gt]
  unfold countedAverage lateAverage
  congr 1
  funext u v
  apply integral_congr_ae
  filter_upwards [row_visible M (zeroed f) S (m.purchases,m.positive) m.birth hs hb] with x hx
  rw [readBirths,fresh_late e h h₁ hv,hx]

/-- Refresh over the whole arrival-free interval, evaluated by the
same oracle program as the subsequent insertion step. -/
theorem counted_refresh (h : Sound M f m S out) (hs : start ≤ m.previous)
    (ht : m.previous < t) (hv : m.purchases ⊆ General.visible S m.birth freeze)
    (hb : m.previous < freeze → ∀ i ∈ S, m.birth i ≤ m.previous)
    {X : RaceRow n → ℝ} {B : ℝ} (hm : Measurable X) (hB : ∀ c, ‖X c‖ ≤ B) :
    let D := refreshDrift M (zeroed f) S (m.purchases,m.positive) (readBirths S X)
    IntervalIntegrable (fun s => countedAverage M f m S out e s (D s)) volume m.previous t ∧
      countedAverage M f m S out e t X - readBirths S X m.birth =
        ∫ s in m.previous..t, countedAverage M f m S out e s (D s) := by
  let q : State n := (m.purchases,m.positive)
  let D := refreshDrift M (zeroed f) S q (readBirths S X)
  obtain ⟨hi,he⟩ := gap_forward M (zeroed f) S q m.birth e hs ht.le hb hv hm hB
  have heq : gapDrift M (zeroed f) S q m.birth m.previous e X =ᵐ[volume.restrict
      (Set.uIoc m.previous t)] fun s => countedAverage M f m S out e s (D s) := by
    rw [Set.uIoc_of_le ht.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h₁
    exact (countedAverage_eq e h hs h₁.1 hv hb (D s)).symm
  dsimp only
  rw [countedAverage_eq e h hs ht hv hb X]
  exact ⟨hi.congr_ae heq,he.trans (intervalIntegral.integral_congr_ae_restrict heq)⟩

end
end Secretary.General.Forecast.Rings
