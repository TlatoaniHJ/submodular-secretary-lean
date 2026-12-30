import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite priors for the row instances and the target tables. The resampling
identity permits arbitrary data-dependent observations of the other coordinates. -/
open Finset
namespace Secretary.Partition
noncomputable section

structure Prior (α : Type) [Fintype α] where
  mass : α → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

namespace Prior
variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]

def mean (P : Prior α) (f : α → ℝ) := ∑ i, P.mass i * f i

theorem mono (P : Prior α) {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : P.mean f ≤ P.mean g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (P.nonneg i)

theorem const (P : Prior α) (x : ℝ) : P.mean (fun _ => x) = x := by
  rw [mean,← sum_mul,P.total,one_mul]

theorem upper (P : Prior α) {f : α → ℝ} {c : ℝ} (h : ∀ a, f a ≤ c) :
    P.mean f ≤ c := (P.mono h).trans_eq (P.const c)

theorem add (P : Prior α) (f g : α → ℝ) :
    P.mean (fun a => f a + g a) = P.mean f + P.mean g := by
  simp only [mean,mul_add,sum_add_distrib]

theorem sub (P : Prior α) (f g : α → ℝ) :
    P.mean (fun a => f a - g a) = P.mean f - P.mean g := by
  simp only [mean,mul_sub,sum_sub_distrib]

theorem scale (P : Prior α) (r : ℝ) (f : α → ℝ) :
    P.mean (fun a => r * f a) = r * P.mean f := by
  simp only [mean,mul_left_comm _ r,← mul_sum]

theorem exchange (P : Prior α) (f : α → ι → ℝ) :
    P.mean (fun a => ∑ i, f a i) = ∑ i, P.mean (fun a => f a i) := by
  simp only [mean,mul_sum]
  rw [sum_comm]

theorem commute (P : Prior α) (Q : Prior β) (f : α → β → ℝ) :
    P.mean (fun a => Q.mean (f a)) = Q.mean (fun b => P.mean (fun a => f a b)) := by
  simp only [mean,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => mul_left_comm _ _ _

def uniform (α : Type) [Fintype α] [Nonempty α] : Prior α where
  mass _ := (Fintype.card α : ℝ)⁻¹
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  total := by
    have h : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [h]

variable [DecidableEq ι] {γ : ι → Type} [∀ i, Fintype (γ i)] (P : ∀ i, Prior (γ i))

def product : Prior (∀ i, γ i) where
  mass x := ∏ i, (P i).mass (x i)
  nonneg _ := prod_nonneg fun i _ => (P i).nonneg _
  total := by rw [← Fintype.prod_sum (fun i => (P i).mass)]; simp [Prior.total]

def swapDraw (i : ι) : Equiv.Perm ((∀ i, γ i) × γ i) :=
  let f := fun p : (∀ i, γ i) × γ i => (Function.update p.1 i p.2,p.1 i)
  have h : Function.Involutive f := by
    rintro ⟨x,y⟩
    simp [f]
  ⟨f,f,h,h⟩

theorem preserve (i : ι) (x : ∀ i, γ i) (y : γ i) :
    (product P).mass (Function.update x i y) * (P i).mass (x i) =
      (product P).mass x * (P i).mass y := by
  change (∏ j, (P j).mass (Function.update x i y j)) * _ =
    (∏ j, (P j).mass (x j)) * _
  rw [← mul_prod_erase univ _ (mem_univ i),← mul_prod_erase univ (fun j => (P j).mass (x j)) (mem_univ i)]
  have he : (∏ j ∈ univ.erase i, (P j).mass (Function.update x i y j)) =
      ∏ j ∈ univ.erase i, (P j).mass (x j) :=
    prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [he,Function.update_self]
  ring

theorem resample (i : ι) (f : (∀ i, γ i) → ℝ) :
    (product P).mean f =
      (product P).mean (fun x => (P i).mean fun y => f (Function.update x i y)) := by
  let g := fun z : (∀ i, γ i) × γ i => (product P).mass z.1 * ((P i).mass z.2 * f z.1)
  have h := Equiv.sum_comp (swapDraw (γ := γ) i) g
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  have he (x : ∀ i, γ i) (y : γ i) : g (swapDraw i (x,y)) =
      (product P).mass x * ((P i).mass y * f (Function.update x i y)) := by
    change (product P).mass (Function.update x i y) * ((P i).mass (x i) * _) = _
    rw [← mul_assoc,preserve,mul_assoc]
    rfl
  simp only [he] at h
  unfold mean
  simp only [mul_sum]
  rw [h]
  simp only [g,← mul_sum,← sum_mul,Prior.total,one_mul]

section Sampling
variable {α : Type} [Fintype α] (P : Prior α) {m : ℕ}

def iid (P : Prior α) (m : ℕ) := product (fun _ : Fin m => P)

def empirical (f : α → ℝ) (x : Fin m → α) := (m:ℝ)⁻¹ * ∑ i, f (x i)

theorem coordinate (i : Fin m) (f : α → ℝ) :
    (P.iid m).mean (fun x => f (x i)) = P.mean f := by
  unfold iid
  rw [resample _ i]
  simp only [Function.update_self,Prior.const]

theorem empirical_mean (hm : 0 < m) (f : α → ℝ) :
    (P.iid m).mean (empirical f) = P.mean f := by
  have hh : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold empirical
  rw [scale,exchange]
  simp only [coordinate,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,inv_mul_cancel_left₀ hh]

theorem cross_zero {f : α → ℝ} (hf : P.mean f = 0) {i j : Fin m} (h : i ≠ j) :
    (P.iid m).mean (fun x => f (x i) * f (x j)) = 0 := by
  unfold iid
  rw [resample _ j]
  simp only [Function.update_self,Function.update_of_ne h,scale,hf,mul_zero,Prior.const]

theorem centered_square {f : α → ℝ} (hf : P.mean f = 0) (m : ℕ) :
    (P.iid m).mean (fun x => (∑ i, f (x i))^2) = m * P.mean (fun a => (f a)^2) := by
  have hi (i j : Fin m) : (P.iid m).mean (fun x => f (x i) * f (x j)) =
      if i = j then P.mean (fun a => (f a)^2) else 0 := by
    split
    · subst j
      simp only [← sq]
      exact coordinate P i (fun a => f a ^ 2)
    · exact cross_zero P hf ‹_›
  simp only [sq,sum_mul,mul_sum,exchange,hi,sum_ite_eq',mem_univ,ite_true,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem fluctuation (hm : 0 < m) {f : α → ℝ} {M : ℝ}
    (hb : ∀ a, 0 ≤ f a ∧ f a ≤ M) :
    (P.iid m).mean (fun x => (empirical f x - P.mean f)^2) ≤ M^2 / m := by
  have hh : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  let g := fun a => f a - P.mean f
  have hg : P.mean g = 0 := by
    unfold g
    rw [sub,Prior.const,sub_self]
  have hl : 0 ≤ P.mean f := (P.const 0).symm.le.trans (P.mono (fun a => (hb a).1))
  have hu := P.upper (fun a => (hb a).2)
  have hs : P.mean (fun a => (g a)^2) ≤ M^2 := by
    apply P.upper
    intro i
    obtain ⟨h₁,h₂⟩ := hb i
    exact sq_le_sq' (by unfold g; linarith) (by unfold g; linarith)
  have he (x : Fin m → α) : (empirical f x - P.mean f)^2 =
      ((m:ℝ)⁻¹)^2 * (∑ i, g (x i))^2 := by
    simp only [g,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← mul_pow,mul_sub,inv_mul_cancel_left₀ hh,empirical]
  simp only [he,scale,centered_square P hg]
  rw [sq,mul_assoc,inv_mul_cancel_left₀ hh,mul_comm,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)

theorem absolute_error (hm : 0 < m) {f : α → ℝ} {M ε : ℝ}
    (hb : ∀ a, 0 ≤ f a ∧ f a ≤ M) (he : 0 < ε) (ht : M^2 / m ≤ ε^2) :
    (P.iid m).mean (fun x => |empirical f x - P.mean f|) ≤ ε := by
  let g := fun x : Fin m → α => empirical f x - P.mean f
  have h (x : Fin m → α) : 2 * ε * |g x| ≤ (g x)^2 + ε^2 := by
    nlinarith only [sq_nonneg (|g x| - ε),sq_abs (g x)]
  have hi := (P.iid m).mono h
  rw [scale,add,Prior.const] at hi
  have hs : (P.iid m).mean (fun x => (g x)^2) ≤ ε^2 := (fluctuation P hm hb).trans ht
  apply le_of_mul_le_mul_left _ he
  change ε * (P.iid m).mean (fun x => |g x|) ≤ ε * ε
  linarith only [hi,hs]

end Sampling
end Prior
end
end Secretary.Partition
