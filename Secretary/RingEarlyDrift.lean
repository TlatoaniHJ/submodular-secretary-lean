import Secretary.RingAfterSwitch

/-! Time dependence of the thinning law on the interval before a
switch. The derivative is supported on the visible labels. -/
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

variable {u s r : ℝ}

theorem ac_exp {g : ℝ → ℝ} {a b : ℝ} (h : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun x => Real.exp (g x)) a b := by
  have hc := isCompact_uIcc.image_of_continuousOn h.continuousOn
  obtain ⟨x,hx⟩ := hc.bddBelow
  obtain ⟨y,hy⟩ := hc.bddAbove
  obtain ⟨K,hK⟩ := (Real.contDiff_exp (n:=1)).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_Icc x y) isCompact_Icc
  exact hK.comp_absolutelyContinuousOnInterval
    (fun z hz => ⟨hx ⟨z,hz,rfl⟩,hy ⟨z,hz,rfl⟩⟩) h

theorem thinProb_ac (hu : u ∈ Icc start 1) (r : ℝ) (z : Seed) :
    AbsolutelyContinuousOnInterval (fun y => thinProb y u r z) start u := by
  have hi := ((intensity_int z.1).mono_set (subregion le_rfl hu.2 hu.1)
    ).absolutelyContinuousOnInterval_intervalIntegral Set.right_mem_uIcc
  have hc (k : ℝ) : AbsolutelyContinuousOnInterval (fun _ => k) start u :=
    (LipschitzWith.const k).lipschitzOnWith.absolutelyContinuousOnInterval
  refine ((hc 1).sub ((hc (1-r)).mul (ac_exp hi))).congr ?_
  rw [Set.uIcc_of_le hu.1]
  intro y hy
  simp only [Pi.sub_apply,Pi.mul_apply,thinProb,min_eq_left hy.2,survival,
    intervalIntegral.integral_symm (a:=u) (b:=y),neg_neg]

def cooling (u r s : ℝ) (z : Seed) := (1-r) * survival s u z.1 * intensity z.1 s

theorem thinProb_deriv (hu : u ∈ Icc start 1) (r : ℝ) (z : Seed) :
    ∀ᵐ s ∂volume.restrict (Ioo start u), HasDerivAt (fun y => thinProb y u r z)
      (-cooling u r s z) s := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae (intensity_int z.1).ae_hasDerivAt_integral] with s hs h
  have hh : s ∈ Set.uIcc start 1 := by
    rw [Set.uIcc_of_le span]
    exact ⟨hs.1.le,hs.2.le.trans hu.2⟩
  have hd := (((h hh u (by rwa [Set.uIcc_of_le span])).exp).const_mul (1-r)).const_sub 1
  rw [cooling,mul_assoc,survival,← intervalIntegral.integral_symm]
  apply hd.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hs.2] with y hy
  rw [thinProb,min_eq_left (le_of_lt hy),survival,intervalIntegral.integral_symm]
  simp

variable (O : Items n) (d : Fin n → ℝ) (u r : ℝ) (z : Seeds n)
  (q : State n) (T U : Items n)

def earlyWorth (s : ℝ) :=
  worth M q.1 (O ∩ T) (thinWeight f O d U q.2 (thinProb s u r ∘ z))

def earlyPair (s : ℝ) (c : Fin n) :=
  (1-r) * survival s u (z c).1 *
    ∑ i ∈ packing M q.1 (O ∩ T) (thinWeight f O d U q.2 (thinProb s u r ∘ z)),
      thinSlope f O d U q.2 (thinProb s u r ∘ z) i c

def earlyDrift (s : ℝ) :=
  speed s * ∑ c ∈ O ∩ shown z s, earlyPair M f O d u r z q T U s c

variable {f O d u r q}

theorem earlyWorth_ac (hf : Submodular f) (hd : Caps f O d) (hq : Valid M q)
    (hu : u ∈ Icc start 1) (hr : r ∈ Icc (0:ℝ) 1) :
    AbsolutelyContinuousOnInterval (earlyWorth M f O d u r z q T U) start u := by
  apply worth_ac M (O ∩ T) (W:=fun s => thinWeight f O d U q.2 (thinProb s u r ∘ z)) hq.2
  · rw [Set.uIcc_of_le hu.1]
    exact fun _ hs i => (thin_range hf hd _ _ (fun j => thinProb_range hs.1 hu.1 hr (z j)) i).1
  exact thinWeight_ac U q.2 f O d (P:=fun s => thinProb s u r ∘ z)
    (fun i => thinProb_ac hu r (z i))

theorem earlyWorth_deriv (hf : Submodular f) (hd : Caps f O d) (hq : Valid M q)
    (hu : u ∈ Icc start 1) (hr : r ∈ Icc (0:ℝ) 1) :
    ∀ᵐ s ∂volume.restrict (Ioo start u),
      deriv (earlyWorth M f O d u r z q T U) s = earlyDrift M f O d u r z q T U s := by
  let P := fun s => thinProb s u r ∘ z
  let W := fun s => thinWeight f O d U q.2 (P s)
  let V := fun s i => -(∑ c ∈ O, -cooling u r s (z c) * thinSlope f O d U q.2 (P s) i c)
  have h : ∀ᵐ s ∂volume.restrict (Ioo start u), ∀ i, HasDerivAt (fun y => W y i) (V s i) s := by
    filter_upwards [ae_all_iff.mpr (fun i => thinProb_deriv hu r (z i))] with s hs
    exact thinWeight_deriv U q.2 f O d (P:=P) (v:=fun i => -cooling u r s (z i)) hs
  have he := worth_deriv_ae M (O ∩ T) (W:=W) (V:=V) hq.2
    (fun s hs i => (thin_range hf hd U q.2 (fun j => thinProb_range hs.1 hu.1 hr (z j)) i).1)
    (thinWeight_ac U q.2 f O d (P:=P) (fun i => thinProb_ac hu r (z i))) hu.1 h
  filter_upwards [he] with s hs
  change deriv (fun s => worth M q.1 (O ∩ T) (W s)) s = _
  rw [hs,earlyDrift,Finset.mul_sum,← Finset.sum_ite_mem]
  simp only [V,neg_mul,Finset.sum_neg_distrib,neg_neg]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [shown_mem,← Finset.mul_sum,cooling,intensity]
  split
  · unfold earlyPair W P
    ring
  simp

end
end Secretary.General.Forecast.Rings
