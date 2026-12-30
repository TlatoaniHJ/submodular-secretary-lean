import Secretary.RingPrefixFubini

/-! Forward equation across an arrival-free gap for a projected
observation, first at a single memory and then averaged over the tape. -/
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

open Master.History (StateTest Observes constant_path)
variable (S : Items n) (b : RaceRow n) (l : Calendar.Log n)
    {s t B : ℝ} {X : FullTest n}

theorem finish_forward (hs : start ≤ s) (hst : s ≤ t)
    (hb : s < freeze → ∀ i ∈ S, b i ≤ s)
    (hq : (closeLog f (∅,∅) l).1 ⊆ General.visible S b freeze) (h : Reads B X) :
    finish M f S s t (X S) (projectBirths S b) l - X S (projectBirths S b) l =
      ∫ v in s..t, finish M f S s v (refreshRate M f v X S) (projectBirths S b) l := by
  rcases hst.eq_or_lt with rfl|hlt
  · simp [finish]
  by_cases hn : 0 < n
  · let Y : RaceRow n → ℝ := fun c => X S c l
    have hm : Measurable Y := (h S).1 measurable_id (constant_path l)
    have he := (gap_forward M f S _ b ⟨0,hn⟩ hs hst hb hq hm
      (B:=B) (fun _ => (h S).2 _ l)).2
    rw [finish,dite_eq_left hn,ite_eq_left hlt,waitTest,gapAverage_project]
    refine he.trans ?_
    apply intervalIntegral.integral_congr_uIoo
    rw [Set.uIoo_of_le hst]
    intro v hv
    dsimp only
    rw [finish,dite_eq_left hn,ite_eq_left hv.1,waitTest,gapAverage_project]
    rfl
  simp only [finish,dite_eq_right hn,sub_self]
  symm
  refine Eq.trans (intervalIntegral.integral_congr (g:=fun _ => (0:ℝ)) ?_) (by simp)
  intro v _
  have hzero : choices M f (General.visible S (projectBirths S b) v)
      (closeLog f (∅,∅) l) = ∅ :=
    Finset.eq_empty_of_forall_notMem (fun i _ => hn (Nat.zero_lt_of_lt i.isLt))
  simp only [refreshRate,refreshDrift,hzero,Finset.sum_empty]

variable {M f} {xs : List (Fin n)} {c : RaceRow n}

theorem prefix_finish (hn : Nonnegative f) (hf : Submodular f)
    {d : Draws n} (hd : TapeBounded d) (hx : xs.Nodup)
    (hp : (cacheAfter M f d xs).previous = s) (ht : s ≤ t) (h : Reads B X) :
    atPrefix M f xs (finish M (zeroed f) xs.toFinset s t (X xs.toFinset)) d -
      atPrefix M f xs (X xs.toFinset) d =
      ∫ v in s..t, atPrefix M f xs
        (finish M (zeroed f) xs.toFinset s v (refreshRate M (zeroed f) v X xs.toFinset)) d := by
  have hc := execution_cacheTime M hn hf hd hx
  have hl := execution_stores M f hn hf d xs hx
  have hq : (closeLog (zeroed f) (∅,∅) (programLog M f d xs)).1 ⊆
      General.visible xs.toFinset (cacheAfter M f d xs).birth freeze := by
    rw [hl.state]
    exact execution_frozen_visible M hn hf hd hx
  subst s
  exact finish_forward M (zeroed f) _ _ _ hc.started ht hc.births hq h

theorem fixed_finish (hn : Nonnegative f) (hf : Submodular f)
    (hc : ∀ i, c i ∈ Icc (0:ℝ) 1) (hx : xs.Nodup)
    (hp : previousTime c xs = s) (hs : start ≤ s) (ht : s ≤ t) (h : Reads B X) :
    fixedMean M f c xs (finish M (zeroed f) xs.toFinset s t (X xs.toFinset)) -
      fixedMean M f c xs (X xs.toFinset) =
      ∫ v in s..t, fixedMean M f c xs
        (finish M (zeroed f) xs.toFinset s v (refreshRate M (zeroed f) v X xs.toFinset)) := by
  let S := xs.toFinset
  let Y := fun v => refreshRate M (zeroed f) v X S
  let Z := fun v => finish M (zeroed f) S s v (Y v)
  have hm : TestFamily Z :=
    TestFamily.finishing M (zeroed f) S (X:=Y) measurable_const measurable_id
      (refreshRate_family M (zeroed f) S measurable_id h)
  have hb (v) (hv : v ∈ Ioc s t) : Observes (n * ((B+B)*start⁻¹)) (Z v) :=
    finish_obs M (zeroed f) v S s (refreshRate_obs M (zeroed f) S (hs.trans hv.1.le) h)
  rw [← fixedMean_swap M f c xs ht hm hb,fixedMean,fixedMean,← integral_sub
    (atPrefix_int M f c xs (finish_obs M (zeroed f) t S s (h S)))
    (atPrefix_int M f c xs (h S))]
  apply integral_congr_ae
  filter_upwards [tapeBounded_ae n] with d hd
  exact prefix_finish hn hf (retime_bounded c d hc hd) hx
    ((retime_previous hn hf c d hx).trans hp) ht h

end
end Secretary.General.Forecast.Rings
