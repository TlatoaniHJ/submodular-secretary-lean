import Secretary.OpeningProfile
import Secretary.Observe

/-! Count visible elements under independent continuous uniform births. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n : ℕ} (f : Objective n)
open Residual (birthLaw unitBirth)
open Calendar (visible visible_mono)

variable (t : ℝ) (V U : Items n)

def matchBit (i : Fin n) (x : ℝ) : ℝ :=
  if i ∈ U then (if x ≤ t then 1 else 0) else (if x ≤ t then 0 else 1)

theorem bit_mean (ht : t ∈ Set.Icc (0:ℝ) 1) (i : Fin n) :
    (∫ x, matchBit t U i x ∂unitBirth) = if i ∈ U then t else 1-t := by
  by_cases h : i ∈ U
  · simpa only [matchBit,h,ite_true] using Residual.born_time t ht
  have he : matchBit t U i = fun x => 1 - (if x ≤ t then (1:ℝ) else 0) := by
    ext x
    simp [matchBit,h]
    split <;> simp
  have hi : Integrable (fun x => if x ≤ t then (1:ℝ) else 0) unitBirth :=
    (integrable_const _).indicator measurableSet_Iic
  rw [he,integral_sub (integrable_const _) hi,Residual.born_time t ht]
  simp [h]

theorem match_visible (hu : U ⊆ V) (b : Fin n → ℝ) :
    (if V ∩ visible b t = U then (1:ℝ) else 0) = ∏ i ∈ V, matchBit t U i (b i) := by
  split
  next he =>
    symm
    apply prod_eq_one
    intro i hi
    by_cases h : b i ≤ t <;> simp [matchBit,← he,hi,h]
  next he =>
    symm
    by_contra h
    apply he
    ext i
    by_cases hi : i ∈ V
    · have hne := (Finset.prod_ne_zero_iff.mp h) i hi
      by_cases hm : i ∈ U <;> by_cases ht : b i ≤ t <;> simp [matchBit,hm,ht,hi] at *
    · simp [hi,show i ∉ U from fun a => hi (hu a)]

theorem subset_probability (hu : U ⊆ V) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (∫ b, if V ∩ visible b t = U then (1:ℝ) else 0 ∂birthLaw n) =
      t ^ U.card * (1-t) ^ (V.card-U.card) := by
  let F := fun (i : Fin n) (x : ℝ) => if i ∈ V then matchBit t U i x else 1
  have he (b : Fin n → ℝ) :
      (if V ∩ visible b t = U then (1:ℝ) else 0) = ∏ i, F i (b i) := by
    rw [match_visible t V U hu]
    simp only [F,prod_ite_mem,univ_inter]
  have hi (i : Fin n) : (∫ x, F i x ∂unitBirth) =
      if i ∈ V then (if i ∈ U then t else 1-t) else 1 := by
    by_cases h : i ∈ V <;> simp [F,h,bit_mean t U ht i]
  simp only [he,birthLaw]
  rw [integral_fintype_prod_eq_prod F]
  simp only [hi,prod_ite_mem,univ_inter]
  have h1 : V.filter (fun i => i ∈ U) = U := by
    ext i
    exact mem_filter.trans (and_iff_right_of_imp fun a => hu a)
  have h2 : V.filter (fun i => i ∉ U) = V \ U := by ext; simp
  rw [prod_ite,h1,h2,prod_const,prod_const,card_sdiff_of_subset hu]

theorem visible_binomial (ht : t ∈ Set.Icc (0:ℝ) 1) (g : ℕ → ℝ) :
    (∫ b, g (V ∩ visible b t).card ∂birthLaw n) = binomial t V.card g := by
  let F := fun U b => (if V ∩ visible b t = U then (1:ℝ) else 0) * g U.card
  have he (b : Fin n → ℝ) : g (V ∩ visible b t).card = ∑ U ∈ V.powerset, F U b := by
    have h : V ∩ visible b t ∈ V.powerset := mem_powerset.mpr inter_subset_left
    simp [F,ite_mul,h]
  have hi (U : Items n) (_ : U ∈ V.powerset) : Integrable (F U) (birthLaw n) := by
    apply Residual.observable t []
    intro b c h _
    simp only [F,h]
  simp_rw [he]
  rw [integral_finsetSum _ hi,sum_powerset,binomial]
  refine sum_congr rfl fun j _ => ?_
  have hu (U : Items n) (h : U ∈ powersetCard j V) :
      (∫ b, F U b ∂birthLaw n) = t^j * (1-t)^(V.card-j) * g j := by
    obtain ⟨h1,h2⟩ := mem_powersetCard.mp h
    unfold F
    rw [integral_mul_const,subset_probability t V U h1 ht,h2]
  rw [sum_congr rfl hu,sum_const,card_powersetCard,nsmul_eq_mul]
  ring

end
end Secretary.RankStop
