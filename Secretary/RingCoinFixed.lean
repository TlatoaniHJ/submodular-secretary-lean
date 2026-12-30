import Secretary.RingSlopeRate

/-! Sampling on a fixed set of owners. Pinned coordinates can be kept
in the product law because the envelope no longer depends on them. -/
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

variable {F K : Objective n} {i c : Fin n} {l l' : List (Fin n)}

theorem coinMean_perm (h : l.Perm l') (p : Fin n → ℝ) (F : Objective n) (J : Items n) :
    coinMean l p F J = coinMean l' p F J := by
  induction h generalizing J with
  | nil => rfl
  | cons _ _ ih => simp only [coinMean,ih]
  | swap a b l =>
    simp only [coinMean,Finset.insert_comm a b,mix]
    ring
  | trans _ _ ih ih' => exact (ih J).trans (ih' J)

theorem coinMean_force (hl : l.Nodup) (hc : c ∈ l) (p : Fin n → ℝ) (F : Objective n) :
    coinMean l p (fun J => F (insert c J)) ∅ - coinMean l p F ∅ =
      (1 - p c) * coinMean l p (coinDiff F c) ∅ := by
  have he := List.perm_cons_erase hc
  have hn := (List.nodup_cons.mp (he.nodup_iff.mp hl)).1
  have h (k : List (Fin n)) (J : Items n) :
      coinMean k p (fun J => F (insert c J)) J = coinMean k p F (insert c J) := by
    induction k generalizing J with
    | nil => rfl
    | cons i k ih => simp only [coinMean,ih,Finset.insert_comm i c]
  rw [h,coinMean_perm he,coinMean_perm he p F,coinMean_perm he p (coinDiff F c),
    coinMean_head hn p F (by simp)]
  simp only [coinMean,Finset.insert_idem,mix]
  ring

theorem coinMean_fixed (O A : Items n) (p : Fin n → ℝ) (h : ∀ i ∈ A, ∀ J, F (insert i J) = F J)
    (J : Items n) : coinMean (O \ A).toList p F J = coinMean O.toList p F J := by
  have e : (O \ A).toList.Perm (O.toList.filter (fun i => decide (i ∉ A))) := by
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.Nodup.filter _ O.nodup_toList)).mpr
    simp
  rw [coinMean_perm e]
  generalize O.toList = k
  induction k generalizing J with
  | nil => rfl
  | cons i k ih =>
    by_cases hi : i ∈ A
    · simp only [List.filter,hi,not_true_eq_false,decide_false,
        ih,coinMean,coinMean_free (h i hi),mix]
      ring
    simp only [List.filter,decide_eq_true hi,coinMean,ih]

theorem coinDiff_ignore (h : ∀ J, F (insert c J) = F J) (i : Fin n) (J : Items n) :
    coinDiff F i (insert c J) = coinDiff F i J := by
  rcases eq_or_ne c i with rfl|hne
  · exact coinDiff_free ..
  simp only [coinDiff,Finset.erase_insert_of_ne hne,Finset.insert_comm i c,h]

theorem coinDiff_zero (h : ∀ J, F (insert c J) = F J) :
    coinDiff F c = fun _ => 0 := by
  funext J
  have he := h (J.erase c)
  rw [Finset.insert_erase_eq_insert] at he
  exact sub_eq_zero.mpr he

variable (O : Items n) (d : Fin n → ℝ) (U A : Items n) (p : Fin n → ℝ)

theorem cap_ignore (hc : c ∈ A) (J : Items n) :
    Forecast.capped f d U A (insert c J) = Forecast.capped f d U A J := by
  rw [ignore_pinned f d U A (insert c J), ignore_pinned f d U A J]
  congr 1
  ext
  simp
  grind

theorem thinWeight_fixed (hi : i ∈ O) :
    thinWeight f O d U A p i =
      coinMean O.toList p (coinDiff (Forecast.capped f d (O ∪ U) A) i) ∅ := by
  by_cases h : i ∈ A
  · simp [thinWeight,h,coinDiff_zero (cap_ignore f d (O ∪ U) A h),coinMean_const]
  rw [thinWeight,ite_eq_left (Finset.mem_sdiff.mpr ⟨hi,h⟩)]
  exact coinMean_fixed O A p (fun c hc => coinDiff_ignore (cap_ignore f d _ A hc) i) _

theorem thinSlope_fixed (hi : i ∈ O) (hc : c ∈ O) :
    thinSlope f O d U A p i c = -coinMean O.toList p
      (coinDiff (coinDiff (Forecast.capped f d (O ∪ U) A) i) c) ∅ := by
  by_cases h : c ∈ A
  · simp [thinSlope,h,coinDiff_zero (coinDiff_ignore (cap_ignore f d (O ∪ U) A h) i),
      coinMean_const]
  by_cases he : i ∈ A
  · have hz : coinDiff (fun _ : Items n => (0:ℝ)) c = fun _ => 0 := by
      funext; simp [coinDiff]
    simp [thinSlope,he,coinDiff_zero (cap_ignore f d (O ∪ U) A he),hz,coinMean_const]
  rw [thinSlope,ite_eq_left ⟨Finset.mem_sdiff.mpr ⟨hi,he⟩,Finset.mem_sdiff.mpr ⟨hc,h⟩⟩]
  exact congrArg Neg.neg (coinMean_fixed O A p (fun j hj =>
    coinDiff_ignore (coinDiff_ignore (cap_ignore f d _ A hj) i) c) _)

end
end Secretary.General.Forecast.Rings
