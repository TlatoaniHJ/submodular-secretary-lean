import Secretary.DetailColumn

/-! Incoming coefficients for refined rows. At the first stop only
the mass column is used. Subsequent stops mix the survival and reward
at the same core count, independently of the profile. -/
open MeasureTheory Set
open scoped NNReal
namespace Secretary.RankStop
noncomputable section
variable {k : ℕ}
open Residual (unitBirth)

open Finset (sum_congr mul_sum)
variable (d : Detail k)

def protect (L c : ℕ) (t : ℝ) :=
  hyp k d.a c (fun h => if d.v = 0 ∧ L ≤ h then (L:ℝ) else L - t)

def fill (L c : ℕ) (t : ℝ) :=
  hyp k d.a c (fun h => binomial t d.v (fun b => (min L (h+b) : ℕ))) / (d.u:ℝ)

def openingRate (L : ℕ) (a b : ℝ) : Entry k → ℝ
  | .mass => L
  | .safe c => protect d L c.val b
  | .gain c => fill d L c.val a

theorem hyp_scale (k a c : ℕ) (g : ℕ → ℝ) (r : ℝ) :
    r * hyp k a c g = hyp k a c (fun h => r * g h) := by
  unfold hyp
  rw [← mul_div_assoc,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem binomial_scale (t : ℝ) (v : ℕ) (g : ℕ → ℝ) (r : ℝ) :
    r * binomial t v g = binomial t v (fun b => r * g b) := by
  unfold binomial
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem protect_eq (e : Stop) (c : ℕ) :
    e.rank * (d.start e c).1 = protect d e.rank c e.time := by
  change (e.rank:ℝ) * hyp k d.a c (guardAt e d.v) = _
  rw [hyp_scale,protect]
  apply congrArg (hyp k d.a c)
  funext h
  unfold guardAt
  split
  · rw [mul_one]
  unfold remaining surv
  have hp := e.pos
  field_simp
  ring

theorem fill_eq (e : Stop) (c : ℕ) :
    e.rank * (d.start e c).2 = fill d e.rank c e.time := by
  change (e.rank:ℝ) * startX e k c d.u d.a d.v = _
  rw [startX,← mul_div_assoc,hyp_scale,fill]
  simp only [binomial_scale,taken,mul_div_cancel₀ _ (by exact_mod_cast e.pos.ne' : (e.rank:ℝ) ≠ 0)]

theorem opening_eq (e : Stop) (he : 0 < e.time) (z : Entry k) :
    e.rank * detailColumn d [e] e.time z = openingRate d e.rank e.time e.time z := by
  cases z with
  | mass => simp [detailColumn,openingRate]
  | safe c => rw [detailColumn,moments_first _ _ e he,protect_eq,openingRate]
  | gain c => rw [detailColumn,moments_first _ _ e he,fill_eq,openingRate]

def massPart (j : Row k) (L : ℕ) (a b : ℝ) (z : Entry k) :=
  if L = 0 then 0 else if j.val = 0 then openingRate d L a b z else
    match z with
    | .mass => (L:ℝ)
    | .safe _ => 1 - b
    | .gain _ => 0

def survivalPart (j : Row k) (L : ℕ) (z : Entry k) : ℝ :=
  if j.val = 0 then 0 else
    match z with
    | .mass => 0
    | .safe _ => (L-1:ℕ)
    | .gain c => (L*c.val:ℕ) / ((k * max c.val L:ℕ):ℝ)

def rewardPart (j : Row k) (L : ℕ) (z : Entry k) : ℝ :=
  if j.val = 0 then 0 else
    match z with
    | .gain c => if c.val = 0 then L else
        (L * (max c.val L-1):ℕ) / ((max c.val L:ℕ):ℝ)
    | _ => 0

def feed (j : Row k) (L : ℕ) (a b : ℝ) (x : Entry k → ℝ) (z : Entry k) :=
  massPart d j L a b z * x .mass + survivalPart j L z * x (.safe ⟨z.count,
    Nat.lt_succ_of_le z.count_le⟩) + rewardPart j L z * x z

theorem feed_zero (j : Row k) (L : ℕ) (a b : ℝ) (z : Entry k) :
    feed d j L a b 0 z = 0 := by simp [feed]

theorem feed_idle (j : Row k) (a b : ℝ) (x : Entry k → ℝ) (z : Entry k) :
    feed d j 0 a b x z = 0 := by
  cases z <;> simp [feed,massPart,survivalPart,rewardPart]

theorem feed_eq (j : Row k) (l : List Stop) (hj : j.val = l.length)
    (e : Stop) (he : 0 < e.time) (z : Entry k) :
    feed d j e.rank e.time e.time (detailColumn d l e.time) z =
      e.rank * detailColumn d (l ++ [e]) e.time z := by
  have hp := e.pos
  by_cases hl : l = []
  · subst l
    rw [List.nil_append,opening_eq _ _ he]
    simp [feed,massPart,survivalPart,rewardPart,hj,hp.ne',detailColumn]
  have hj' : j.val ≠ 0 := by simp [hj,hl]
  cases z with
  | mass => simp [feed,massPart,survivalPart,rewardPart,hj',hp.ne',detailColumn]
  | safe c =>
    simp only [feed,massPart,survivalPart,rewardPart,hj',hp.ne',ite_false,
      Entry.count,detailColumn,moments_next _ _ _ e hl he,stepPair,remaining,surv,
      Nat.cast_sub hp,Nat.cast_one]
    field_simp
    ring
  | gain c =>
    simp only [feed,massPart,survivalPart,rewardPart,hj',hp.ne',ite_false,
      Entry.count,detailColumn,moments_next _ _ _ e hl he,stepPair,update]
    by_cases hc : c.val = 0
    · simp [hc]
    have hm : 1 ≤ max c.val e.rank := hp.trans_le (le_max_right _ _)
    rw [ite_eq_right hc,ite_eq_right hc,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hm,Nat.cast_one]
    have hk : 0 < k := by omega
    field_simp
    ring


end
end Secretary.RankStop
