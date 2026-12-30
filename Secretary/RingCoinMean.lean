import Secretary.RingSwitchIntervals

/-! Multilinear expectations for the thinned sample. A coordinate
increment is evaluated with its own sampling decision removed. -/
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

def coinMean : List (Fin n) → (Fin n → ℝ) → Objective n → Objective n
  | [], _, F => F
  | j :: l, p, F => fun A => mix (p j) (coinMean l p F A) (coinMean l p F (insert j A))

def coinDiff (F : Objective n) (i : Fin n) (A : Items n) := F (insert i A) - F (A.erase i)

variable {l : List (Fin n)} {p q : Fin n → ℝ} {F K : Objective n} {i : Fin n}

theorem coinMean_const (l : List (Fin n)) (p : Fin n → ℝ) (c : ℝ) (A : Items n) :
    coinMean l p (fun _ => c) A = c := by
  induction l generalizing A with
  | nil => rfl
  | cons j l ih =>
    simp only [coinMean,ih,mix]
    ring

theorem coinMean_mono (hp : ∀ i ∈ l, p i ∈ Icc (0:ℝ) 1)
    (h : ∀ A, F A ≤ K A) (A : Items n) : coinMean l p F A ≤ coinMean l p K A := by
  induction l generalizing A with
  | nil => exact h A
  | cons j l ih =>
    have he := ih (fun i hi => hp i (List.mem_cons_of_mem _ hi))
    exact mix_le (hp j (by simp)) (he A) (he (insert j A))

theorem coinMean_sub (l : List (Fin n)) (p : Fin n → ℝ) (F K : Objective n) (A : Items n) :
    coinMean l p (fun B => F B - K B) A = coinMean l p F A - coinMean l p K A := by
  induction l generalizing A with
  | nil => rfl
  | cons j l ih => simp only [coinMean,ih,mix]; ring

theorem coinMean_full (l : List (Fin n)) (F : Objective n) (A : Items n) :
    coinMean l (fun _ => 1) F A = F (l.toFinset ∪ A) := by
  induction l generalizing A with
  | nil => simp [coinMean]
  | cons j l ih => simp [coinMean,mix,ih,Finset.insert_union,Finset.union_insert]

theorem coinMean_uniform (l : List (Fin n)) (r : ℝ) (F : Objective n) (A : Items n) :
    coinMean l (fun _ => r) F A = select l r F A := by
  induction l generalizing A with
  | nil => rfl
  | cons j l ih => simp only [coinMean,ih,select]

theorem coinMean_free (hF : ∀ A, F (insert i A) = F A)
    (l : List (Fin n)) (p : Fin n → ℝ) (A : Items n) :
    coinMean l p F (insert i A) = coinMean l p F A := by
  induction l generalizing A with
  | nil => exact hF A
  | cons j l ih =>
    simp only [coinMean,Finset.insert_comm j i,ih]

theorem coinMean_update (hF : ∀ A, F (insert i A) = F A)
    (h : ∀ j, j ≠ i → p j = q j) (l : List (Fin n)) (A : Items n) :
    coinMean l p F A = coinMean l q F A := by
  induction l generalizing A with
  | nil => rfl
  | cons j l ih =>
    simp only [coinMean,ih]
    rcases eq_or_ne j i with rfl|hne
    · rw [coinMean_free hF,mix,mix]
      ring
    rw [h j hne]

theorem coinDiff_free (F : Objective n) (i : Fin n) (A : Items n) :
    coinDiff F i (insert i A) = coinDiff F i A := by
  simp [coinDiff,Finset.erase_insert_eq_erase]

theorem coinMean_diff (hi : i ∉ l) (p : Fin n → ℝ) (F : Objective n)
    {A : Items n} (ha : i ∉ A) :
    coinMean l p (coinDiff F i) A = coinMean l p F (insert i A) - coinMean l p F A := by
  induction l generalizing A with
  | nil => simp [coinMean,coinDiff,Finset.erase_eq_of_notMem ha]
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at hi
    simp only [coinMean,ih hi.2 ha,ih hi.2 (show i ∉ insert j A by simp [hi.1,ha]),
      Finset.insert_comm j i,mix]
    ring

theorem coinMean_head (hi : i ∉ l) (p : Fin n → ℝ) (F : Objective n)
    {A : Items n} (ha : i ∉ A) :
    coinMean (i :: l) p (coinDiff F i) A =
      coinMean l p F (insert i A) - coinMean l p F A := by
  simp only [coinMean,coinMean_free (coinDiff_free F i),coinMean_diff hi p F ha,mix]
  ring

theorem coinMean_deriv {p : ℝ → Fin n → ℝ} {v : Fin n → ℝ} {x : ℝ}
    (hp : ∀ i, HasDerivAt (fun y => p y i) (v i) x) (hl : l.Nodup) (F : Objective n)
    {A : Items n} (ha : ∀ i ∈ l, i ∉ A) :
    HasDerivAt (fun y => coinMean l (p y) F A)
      (∑ i ∈ l.toFinset, v i * coinMean l (p x) (coinDiff F i) A) x := by
  induction l generalizing A with
  | nil => simpa [coinMean] using hasDerivAt_const x (F A)
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp hl
    have ha' : ∀ i ∈ l, i ∉ A := fun i hi => ha i (List.mem_cons_of_mem _ hi)
    have hb : ∀ i ∈ l, i ∉ insert j A := fun i hi h =>
      (Finset.mem_insert.mp h).elim (fun he => hj (he ▸ hi)) (ha' i hi)
    have h := (((hp j).const_sub 1).mul (ih hl ha')).add ((hp j).mul (ih hl hb))
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using hj),coinMean_head hj _ _ (ha j (by simp))]
    convert h using 1
    · funext y; rfl
    simp only [coinMean,mix,mul_add,Finset.sum_add_distrib,mul_left_comm (v _) (1 - p x j),
      mul_left_comm (v _) (p x j),← Finset.mul_sum]
    ring

end
end Secretary.General.Forecast.Rings
