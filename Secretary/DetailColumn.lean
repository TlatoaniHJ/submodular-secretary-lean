import FineArithmetic
import Secretary.RefinedWitness

/-! State coordinates for the first-stop refinement. At each stop count
we retain the probability mass and both conditional moments at every
possible core count. In particular we retain the reward at count zero. -/
open MeasureTheory Set
open scoped NNReal
namespace Secretary.RankStop
noncomputable section
variable {k : ℕ}
open Residual (unitBirth)

deriving instance Fintype for Entry

theorem Entry.count_le (z : Entry k) : z.count ≤ k := by
  cases z <;> simp only [Entry.count] <;> omega

variable (d : Detail k)

def Detail.start := special k d.u d.a d.v

def detailColumn (l : List Stop) (t : ℝ) : Entry k → ℝ
  | .mass => 1
  | .safe c => (moments k d.start l t c.val).1
  | .gain c => (moments k d.start l t c.val).2

def detailRow (l : List Stop) (t : ℝ) (i : Address k) :=
  if i.1.val = l.length then detailColumn d l t i.2 else 0

def detailDrift (x : Address k → ℝ) (i : Address k) :=
  (i.2.count : ℝ) * (x (i.1,i.2.previous) - x i)

theorem detail_bounds (l : List Stop) (t : ℝ) (i : Address k) :
    detailRow d l t i ∈ Icc (0:ℝ) 1 := by
  unfold detailRow
  split
  · have h := special_controlled d.bound d.positive d.v
    cases i.2 with
    | mass => exact ⟨zero_le_one,le_rfl⟩
    | safe c => exact (moments_bounds h l t (c := c.val) (by omega)).1
    | gain c => exact (moments_bounds h l t (c := c.val) (by omega)).2
  exact ⟨le_rfl,zero_le_one⟩

theorem detail_meas {Ω : Type} [MeasurableSpace Ω] {l : Ω → List Stop} {t : Ω → ℝ}
    (hl : Measurable l) (ht : Measurable t) (i : Address k) :
    Measurable (fun w => detailRow d (l w) (t w) i) := by
  apply Measurable.ite (measurableSet_eq_fun measurable_const (length_meas hl)) _
    measurable_const
  cases i.2 with
  | mass => exact measurable_const
  | safe c => exact (special_moments_meas k d.u d.a d.v c.val hl ht).fst
  | gain c => exact (special_moments_meas k d.u d.a d.v c.val hl ht).snd

theorem detail_cont (l : List Stop) (i : Address k) {a b : ℝ}
    (ha : 0 < a) (hl : ∀ e ∈ l, e.time ≤ a) :
    ContinuousOn (fun t => detailRow d l t i) (Icc a b) := by
  unfold detailRow
  split
  · cases i.2 with
    | mass => exact continuousOn_const
    | safe c => exact curve_continuous _ _ (position_depends k d.start l Prod.fst) _ ha hl
    | gain c => exact curve_continuous _ _ (position_depends k d.start l Prod.snd) _ ha hl
  exact continuousOn_const

theorem detail_deriv (l : List Stop) (i : Address k) {t : ℝ}
    (ht : 0 < t) (hl : ∀ e ∈ l, e.time < t) :
    HasDerivAt (fun s => detailRow d l s i) (detailDrift (detailRow d l t) i / t) t := by
  rcases i with ⟨j,z⟩
  by_cases hj : j.val = l.length
  · simp only [detailRow,detailDrift,hj,ite_true,← div_mul_eq_mul_div]
    cases z with
    | mass => simpa [Entry.count,detailColumn,Entry.previous] using hasDerivAt_const t (1:ℝ)
    | safe c => exact curve_deriv _ _ (position_depends k d.start l Prod.fst) c.val ht hl
    | gain c => exact curve_deriv _ _ (position_depends k d.start l Prod.snd) c.val ht hl
  simpa [detailRow,detailDrift,hj] using hasDerivAt_const t (0:ℝ)

theorem detail_ftc (l : List Stop) (i : Address k) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hl : ∀ e ∈ l, e.time ≤ a) :
    (∫ t in a..b, detailDrift (detailRow d l t) i / t) =
      detailRow d l b i - detailRow d l a i := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (detail_cont d l i ha hl) (fun t h =>
      detail_deriv d l i (ha.trans h.1) (fun e he => (hl e he).trans_lt h.1)) ?_
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  refine ContinuousOn.div ?_ continuousOn_id (fun t h => (ha.trans_le h.1).ne')
  exact continuousOn_const.mul ((detail_cont d l (i.1,i.2.previous) ha hl).sub
    (detail_cont d l i ha hl))

def detailObservation (i : Address k) : Observation k where
  read l t := detailRow d l t i
  rate l t := detailDrift (detailRow d l t) i
  bounded l t := detail_bounds d l t i
  rate_bound l t := by
    obtain ⟨ha,hb⟩ := detail_bounds d l t (i.1,i.2.previous)
    obtain ⟨hc,hd⟩ := detail_bounds d l t i
    rw [detailDrift,norm_mul,Real.norm_natCast]
    refine (mul_le_of_le_one_right (Nat.cast_nonneg _) ?_).trans
      (Nat.cast_le.mpr i.2.count_le)
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith
  measured hl ht := detail_meas d hl ht i
  rate_measured hl ht := ((detail_meas d hl ht (i.1,i.2.previous)).sub
    (detail_meas d hl ht i)).const_mul _
  integral l _ _ ha hab hl := detail_ftc d l i ha hab hl


end
end Secretary.RankStop
