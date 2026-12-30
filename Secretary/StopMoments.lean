import Secretary.StopDrift

/-! Propagate survival and reward together. The opening map can be
either the generic update or the stronger profile-dependent update. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n : ℕ} (f : Objective n)
open Residual (birthLaw unitBirth)
open Calendar (visible visible_mono)

abbrev Opening := Stop → ℕ → ℝ × ℝ
variable (k : ℕ) (A : Opening) (c : ℝ → ℕ)

def stepPair (e : Stop) (m : ℕ) (s : ℝ × ℝ) :=
  (remaining e s.1, update e m s.1 s.2 ((m:ℝ)/k))

def proceed : List Stop → ℝ × ℝ → ℝ × ℝ
  | [], s => s
  | e :: l, s => proceed l (stepPair k e (c e.time) s)

def positions : List Stop → ℝ × ℝ
  | [] => (1,0)
  | e :: l => proceed k c l (A e (c e.time))

def plain : Opening := fun e m => stepPair k e m (1,0)

def special (u a v : ℕ) : Opening :=
  fun e m => (startD e k a m v,startX e k m u a v)

theorem proceed_reward (l : List Stop) (s : ℝ × ℝ) :
    (proceed k c l s).2 =
      trajectory c (fun t => (c t : ℝ) / k) l s.1 s.2 := by
  induction l generalizing s with
  | nil => rfl
  | cons e l ih => rw [proceed,ih]; rfl

theorem positions_plain (l : List Stop) :
    (positions k (plain k) c l).2 = scalar k c l := by
  cases l with
  | nil => rfl
  | cons e l => exact proceed_reward k c (e :: l) (1,0)

theorem positions_special (l : List Stop) (u a v : ℕ) :
    (positions k (special k u a v) c l).2 = refined k c l u a v := by
  cases l with
  | nil => rfl
  | cons e l => exact proceed_reward k c l (special k u a v e (c e.time))

theorem proceed_snoc (l : List Stop) (e : Stop) (s : ℝ × ℝ) :
    proceed k c (l ++ [e]) s = stepPair k e (c e.time) (proceed k c l s) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => exact ih _

theorem positions_snoc (l : List Stop) (e : Stop) (hl : l ≠ []) :
    positions k A c (l ++ [e]) = stepPair k e (c e.time) (positions k A c l) := by
  cases l with
  | nil => contradiction
  | cons a l => exact proceed_snoc k c l e _

theorem proceed_congr (d : ℝ → ℕ) (l : List Stop)
    (h : ∀ e ∈ l, c e.time = d e.time) (s : ℝ × ℝ) :
    proceed k c l s = proceed k d l s := by
  induction l generalizing s with
  | nil => rfl
  | cons e l ih =>
    rw [proceed,proceed,h e (List.mem_cons_self ..)]
    exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) _

theorem positions_congr (d : ℝ → ℕ) (l : List Stop)
    (h : ∀ e ∈ l, c e.time = d e.time) :
    positions k A c l = positions k A d l := by
  cases l with
  | nil => rfl
  | cons e l =>
    rw [positions,positions,h e (List.mem_cons_self ..)]
    exact proceed_congr k c d l (fun a ha => h a (List.mem_cons_of_mem _ ha)) _

def moments (l : List Stop) (t : ℝ) (m : ℕ) : ℝ × ℝ :=
  (curve (fun c => (positions k A c l).1) t m,
    curve (fun c => (positions k A c l).2) t m)

theorem position_depends (l : List Stop) (F : ℝ × ℝ → ℝ) :
    depends l (fun c => F (positions k A c l)) :=
  fun c d h => congrArg F (positions_congr k A c d l h)

end
end Secretary.RankStop
