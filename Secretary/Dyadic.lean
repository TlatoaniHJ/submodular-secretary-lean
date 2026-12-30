import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A directed hierarchy of layers and a finite partition of arrival time.
Only targets in strictly earlier intervals count as damage. Each internal node
connects all layers in its left subtree to all layers in its right subtree.
The loss in replacing sibling profiles by their mean is charged to their
squared difference. These charges telescope over the levels of the tree. -/
open Finset
namespace Secretary.Partition.Dyadic
noncomputable section
variable {n : ℕ}

def total (x : Fin n → ℝ) := ∑ i, x i
def energy (x : Fin n → ℝ) := ∑ i, (x i)^2
def mid (x y : Fin n → ℝ) := fun i => (x i + y i) / 2

def damage (x y : Fin n → ℝ) :=
  ∑ i, ∑ j, if j < i then x i * y j else 0

theorem mid_total (x y : Fin n → ℝ) :
    total (mid x y) = (total x + total y) / 2 := by
  simp only [total,mid,div_eq_mul_inv,← sum_mul,sum_add_distrib]

theorem gap_identity (x y : Fin n → ℝ) :
    energy (x - y) = 4 * ((energy x + energy y)/2 - energy (mid x y)) := by
  have h : ∀ i, ((x-y) i)^2 = 2 * ((x i)^2 + (y i)^2) - 4 * (mid x y i)^2 := by
    intro i
    simp only [Pi.sub_apply,mid]
    ring
  unfold energy
  simp only [h,sum_sub_distrib,← mul_sum,sum_add_distrib]
  ring

theorem energy_nonneg (x : Fin n → ℝ) : 0 ≤ energy x :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem half_damage (x : Fin n → ℝ) :
    total x ^ 2 = 2 * damage x x + energy x := by
  have h (i j : Fin n) : x i * x j =
      (if j < i then x i * x j else 0) + (if i < j then x j * x i else 0) +
      (if i = j then (x i)^2 else 0) := by
    rcases lt_trichotomy i j with hl|rfl|hl
    · simp [hl,hl.not_gt,hl.ne,mul_comm]
    · simp [sq]
    · simp [hl,hl.not_gt,hl.ne']
  have he := sum_congr (s₁ := univ) rfl fun i _ => sum_congr (s₁ := univ) rfl fun j _ => h i j
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true,← mul_sum,← sum_mul] at he
  rw [sum_comm (f := fun i j => if i < j then x j * x i else 0)] at he
  unfold total damage energy
  rw [sq,two_mul]
  exact he

theorem change_target (x y : Fin n → ℝ) :
    damage x x - damage x y = damage x (x-y) := by
  simp only [damage,← sum_sub_distrib,Pi.sub_apply]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  split <;> ring

theorem young (hn : 0 < n) (x y : Fin n → ℝ) :
    2 * damage x y ≤ energy x + (n:ℝ)^2 * energy y := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h (i j : Fin n) : (n:ℝ) * (2 * (if j < i then x i * y j else 0)) ≤
      (x i)^2 + (n:ℝ)^2 * (y j)^2 := by
    split
    · nlinarith [sq_nonneg (x i - n * y j)]
    · simp only [mul_zero]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have he := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => h i j
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  apply le_of_mul_le_mul_left _ hn'
  unfold damage energy
  linarith only [he]

def tangent (p a : ℝ) := (1-p) * a + p^2 / 2

theorem tangent_shift (hn : 0 < n) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (x y : Fin n → ℝ) :
    (1-p) * (total x - total y) ≤ (n:ℝ)^2 * energy (x-y) + 1/(n:ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h (i : Fin n) : (n:ℝ)^2 * ((1-p) * (x i - y i)) ≤
      (n:ℝ)^2 * ((n:ℝ)^2 * ((x-y) i)^2) + 1 := by
    simp only [Pi.sub_apply]
    nlinarith [sq_nonneg ((n:ℝ)^2 * (x i - y i) - (1-p) / 2)]
  have he := sum_le_sum (s := univ) fun i _ => h i
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,sum_sub_distrib] at he
  apply le_of_mul_le_mul_left _ (pow_pos hn' 2)
  rw [mul_add,show (n:ℝ)^2 * (1/n) = n by
    rw [one_div,sq,mul_assoc,mul_inv_cancel₀ hn'.ne',mul_one]]
  exact he

/-- Per-split estimate with a telescoping difference of squared masses. -/
theorem split_bound (hn : 0 < n) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (x y : Fin n → ℝ) :
    total x - damage x y ≤ tangent p (total (mid x y)) + 1/(n:ℝ) +
      2 * ((energy x + energy y)/2) +
      4 * (n:ℝ)^2 * ((energy x + energy y)/2 - energy (mid x y)) := by
  have ht := tangent_shift hn hp hp' x y
  have hy := young hn x (x-y)
  rw [← change_target,gap_identity] at hy
  rw [gap_identity] at ht
  rw [mid_total,tangent]
  linarith only [ht,hy,half_damage x,sq_nonneg (total x - p),energy_nonneg y,
    one_div_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n)]

variable {m : ℕ}
def average (f : Fin m → ℝ) := (m:ℝ)⁻¹ * ∑ i, f i
def profile (x : Fin m → Fin n → ℝ) := fun i => average fun j => x j i
def gain (x y : Fin n → ℝ) := total x - damage x y

theorem average_sum {α : Type} [Fintype α] (f : Fin m → α → ℝ) :
    average (fun i => ∑ a, f i a) = ∑ a, average fun i => f i a := by
  unfold average
  rw [sum_comm,← mul_sum]

theorem average_sub (f g : Fin m → ℝ) :
    average (fun i => f i - g i) = average f - average g := by
  simp [average,sum_sub_distrib,mul_sub]

theorem average_const (hm : 0 < m) (a : ℝ) : average (fun _ : Fin m => a) = a := by
  have hh : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp [average,hh]

theorem profile_total (x : Fin m → Fin n → ℝ) :
    total (profile x) = average fun i => total (x i) := by
  simp only [total,profile,average_sum]

theorem cross_gain (hm : 0 < m) (x y : Fin m → Fin n → ℝ) :
    average (fun i => average fun j => gain (x i) (y j)) = gain (profile x) (profile y) := by
  simp only [gain,damage,average_sub,average_const hm,average_sum,profile_total]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : j < i
  · simp only [h,ite_true,profile,average,← mul_sum,← sum_mul]
    ring
  · simp [h,average]

def firstHalf {α : Type} (x : Fin (m+m) → α) := fun i : Fin m => x (Fin.castAdd m i)
def lastHalf {α : Type} (x : Fin (m+m) → α) := fun i : Fin m => x (Fin.natAdd m i)

theorem average_split (f : Fin (m+m) → ℝ) :
    average f = (average (firstHalf f) + average (lastHalf f)) / 2 := by
  unfold average firstHalf lastHalf
  rw [Fin.sum_univ_add,Nat.cast_add,← two_mul,mul_inv_rev]
  ring

theorem profile_split (x : Fin (m+m) → Fin n → ℝ) :
    profile x = mid (profile (firstHalf x)) (profile (lastHalf x)) :=
  funext fun i => average_split (fun j => x j i)

abbrev Kernel (m : ℕ) := Fin m → Fin m → ℝ

def join (A : Kernel m) : Kernel (m+m) :=
  Fin.addCases
    (fun i => Fin.addCases (fun j => A i j / 2) (fun _ => (m:ℝ)⁻¹ * (m:ℝ)⁻¹))
    (fun i => Fin.addCases (fun _ => 0) (fun j => A i j / 2))

def forward (A : Kernel m) := ∀ i j, 0 ≤ A i j ∧ (j ≤ i → A i j = 0)

theorem join_forward {A : Kernel m} (h : forward A) : forward (join A) := by
  intro i j
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [join,Fin.addCases_left,Fin.addCases_right,Fin.le_def,
      Fin.val_castAdd,Fin.val_natAdd]
  · rename_i i j
    exact ⟨div_nonneg (h i j).1 (by norm_num),fun hji => by rw [(h i j).2 (by omega),zero_div]⟩
  · exact ⟨mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (inv_nonneg.mpr (Nat.cast_nonneg _)),fun h => by omega⟩
  · exact ⟨le_rfl,fun _ => trivial⟩
  · rename_i i j
    exact ⟨div_nonneg (h i j).1 (by norm_num),fun hji => by rw [(h i j).2 (by omega),zero_div]⟩

def bill (A : Kernel m) (f : Fin m → Fin m → ℝ) :=
  ∑ i, ∑ j, A i j * f i j

theorem bill_join (A : Kernel m) (f : Fin (m+m) → Fin (m+m) → ℝ) :
    bill (join A) f =
      (bill A (fun i j => f (Fin.castAdd m i) (Fin.castAdd m j)) +
       bill A (fun i j => f (Fin.natAdd m i) (Fin.natAdd m j))) / 2 +
       average (fun i => average fun j => f (Fin.castAdd m i) (Fin.natAdd m j)) := by
  unfold bill average
  simp only [Fin.sum_univ_add,join,Fin.addCases_left,Fin.addCases_right,zero_mul,sum_const_zero,
    sum_add_distrib,div_eq_mul_inv,mul_right_comm _ (2:ℝ)⁻¹,← sum_mul,← mul_sum]
  ring

theorem bill_const (hm : 0 < m) (A : Kernel m) :
    bill (join A) (fun _ _ => 1) = bill A (fun _ _ => 1) + 1 := by
  rw [bill_join,average_const hm,average_const hm]
  ring

def revenue (A : Kernel m) (x : Fin m → Fin n → ℝ) :=
  bill A fun i j => gain (x i) (x j)

theorem revenue_join (hm : 0 < m) (A : Kernel m) (x : Fin (m+m) → Fin n → ℝ) :
    revenue (join A) x =
      (revenue A (firstHalf x) + revenue A (lastHalf x)) / 2 +
        gain (profile (firstHalf x)) (profile (lastHalf x)) := by
  unfold revenue
  rw [bill_join,← cross_gain hm]
  rfl

def intensity (x : Fin m → Fin n → ℝ) := average fun i => energy (x i)

theorem intensity_split (x : Fin (m+m) → Fin n → ℝ) :
    intensity x = (intensity (firstHalf x) + intensity (lastHalf x)) / 2 :=
  average_split (fun j => energy (x j))

def Controls (d : ℕ) (A : Kernel m) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ x : Fin m → Fin n → ℝ,
    energy (profile x) ≤ intensity x ∧
    revenue A x ≤ d * (tangent p (total (profile x)) + 1/(n:ℝ) + 2 * intensity x) +
      4 * (n:ℝ)^2 * (intensity x - energy (profile x))

theorem base_control : Controls 0 (0 : Kernel 1) := by
  intro n hn p hp hp' x
  have he : profile x = x 0 := by
    ext i
    simp [profile,average]
  simp [he,intensity,average,revenue,bill]

theorem join_control {d : ℕ} {A : Kernel m} (hm : 0 < m) (h : Controls d A) :
    Controls (d+1) (join A) := by
  intro n hn p hp hp' x
  obtain ⟨hl,ha⟩ := h n hn p hp hp' (firstHalf x)
  obtain ⟨hr,hb⟩ := h n hn p hp hp' (lastHalf x)
  have hc := split_bound hn hp hp' (profile (firstHalf x)) (profile (lastHalf x))
  have hg := gap_identity (profile (firstHalf x)) (profile (lastHalf x))
  have hx := energy_nonneg (profile (firstHalf x) - profile (lastHalf x))
  rw [revenue_join hm,profile_split,intensity_split,Nat.cast_succ]
  refine ⟨by linarith only [hl,hr,hg,hx],?_⟩
  unfold gain
  rw [mid_total] at hc ⊢
  unfold tangent at ha hb hc ⊢
  linarith only [ha,hb,hc,hl,hr]

theorem exists_kernel (d : ℕ) :
    ∃ (m : ℕ) (A : Kernel m), 0 < m ∧ forward A ∧
      bill A (fun _ _ => 1) = d ∧ Controls d A := by
  induction d with
  | zero => exact ⟨1,0,by decide,fun _ _ => ⟨le_rfl,fun _ => rfl⟩,by simp [bill],base_control⟩
  | succ d ih =>
    obtain ⟨m,A,hm,hf,ht,h⟩ := ih
    exact ⟨m+m,join A,by omega,join_forward hf,by rw [bill_const hm,ht,Nat.cast_succ],
      join_control hm h⟩

theorem bill_div (A : Kernel m) (f : Fin m → Fin m → ℝ) (r : ℝ) :
    bill (fun i j => A i j / r) f = bill A f / r := by
  simp only [bill,div_eq_mul_inv,mul_right_comm _ r⁻¹,← sum_mul]

/-- The entries of this upper triangular kernel are the proportions of
total edge weight assigned to ordered pairs of layers. -/
theorem normalized_kernel (n : ℕ) (hn : 0 < n) :
    ∃ (m : ℕ) (A : Kernel m), 0 < m ∧ forward A ∧ bill A (fun _ _ => 1) = 1 ∧
      ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ x : Fin m → Fin n → ℝ,
        revenue A x ≤ tangent p (average fun i => total (x i)) + 1/(n:ℝ) + 3 * intensity x := by
  let d := 4 * n^2
  have hd : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by unfold d; exact Nat.mul_pos (by decide) (pow_pos hn _))
  obtain ⟨m,A,hm,hf,hb,hc⟩ := exists_kernel d
  refine ⟨m,fun i j => A i j / d,hm,?_,?_,?_⟩
  · intro i j
    exact ⟨div_nonneg (hf i j).1 hd.le,fun h => by simp only [(hf i j).2 h,zero_div]⟩
  · rw [bill_div,hb,div_self hd.ne']
  · intro p hp hp' x
    rw [← profile_total,revenue,bill_div,div_le_iff₀ hd]
    have he : (d:ℝ) = 4 * (n:ℝ)^2 := by simp [d]
    have h := (hc n hn p hp hp' x).2
    rw [← he] at h
    unfold revenue at h
    linarith only [h,mul_nonneg hd.le (energy_nonneg (profile x))]

end
end Secretary.Partition.Dyadic
