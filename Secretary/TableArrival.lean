import SubmodularSecretary.FanConstruction
import Secretary.FreshTable

/-! Compare the value retained by an arbitrary timed policy on a sampled target table with the population of targets not bought strictly before its source arrived. -/
open Finset
namespace Secretary.Partition
noncomputable section


open SubmodularSecretary

variable {n m : ℕ} {Ω ι : Type} [Fintype ι] [DecidableEq ι]
  {γ : ι → Type} [∀ i, Fintype (γ i)]

theorem earlier_decision (P : TimedPolicy Ω n) (s : Ω) (t : Fin n → ℝ) (ht : Function.Injective t)
    {f g : Objective n} {e b : Fin n} (h : ∀ U, e ∉ U → f U = g U) (hb : t b < t e) :
    b ∈ timedOutput P n f s t ↔ b ∈ timedOutput P n g s t := by
  let S := univ.filter (fun i => t i ≤ t b)
  have hf (U : Items n) (hu : U ⊆ S) : f U = g U :=
    h _ fun he => hb.not_ge (mem_filter.mp (hu he)).2
  rw [FanGlue.timedOutput_prefix_membership _ _ _ _ _ ht,
    FanGlue.timedOutput_prefix_membership _ _ _ _ _ ht,
    FanGlue.timedRun_local P n f g s t t S (fun _ _ => rfl) hf]

namespace Table

abbrev Draw (γ : ι → Type) (m : ℕ) := ∀ j, Fin m → γ j

variable (P : ∀ i, Prior (γ i)) (i : ι) (e : Fin n)
  (F : Draw γ m → Objective n)
  (b : γ i → Fin n) (W : γ i → ℝ)
  (A : TimedPolicy Ω n) (s : Ω) (t : Fin n → ℝ)

/-- The actual edge only pays if its target is absent at the end. -/
def retained (x : Draw γ m) (a : γ i) :=
  if b a ∈ timedOutput A n (F x) s t then 0 else W a

/-- This upper bound on the edge value ignores decisions made at or after the source. -/
def surviving (x : Draw γ m) (a : γ i) :=
  if t (b a) < t e ∧ b a ∈ timedOutput A n (F x) s t then 0 else W a

omit [Fintype ι] [∀ i, Fintype (γ i)] in
theorem fresh (hf : ∀ x y U, e ∉ U → F (Function.update x i y) U = F x U)
    (ht : Function.Injective t) (x : Draw γ m) (y : Fin m → γ i) :
    surviving i e F b W A s t (Function.update x i y) = surviving i e F b W A s t x := by
  funext a
  unfold surviving
  by_cases ha : t (b a) < t e
  · simp only [earlier_decision A s t ht (hf x y) ha]
  · simp [ha]

theorem revenue_bound (hf : ∀ x y U, e ∉ U → F (Function.update x i y) U = F x U)
    (ht : Function.Injective t) {M ε : ℝ} (hw : ∀ a, 0 ≤ W a ∧ W a ≤ M)
    (hm : 0 < m) (he : 0 < ε) (hs : M^2 / m ≤ ε^2)
    (Y : Draw γ m → ℝ) {C : ℝ} (hc : 0 ≤ C) (hy : ∀ x, 0 ≤ Y x ∧ Y x ≤ C) :
    (Prior.tables P m).mean (fun x =>
      Y x * Prior.empirical (retained i F b W A s t x) (x i)) ≤
    (Prior.tables P m).mean (fun x =>
      Y x * (P i).mean (surviving i e F b W A s t x)) + C * ε := by
  have hb : ∀ x a, 0 ≤ surviving i e F b W A s t x a ∧ surviving i e F b W A s t x a ≤ M := by
    intro x a
    unfold surviving
    split
    · exact ⟨le_rfl,(hw a).1.trans (hw a).2⟩
    · exact hw a
  refine le_trans ?_ (Prior.adaptive_table P m i _ (fresh i e F b W A s t hf ht)
    hb hm he hs Y hc hy)
  apply Prior.mono
  intro x
  apply mul_le_mul_of_nonneg_left _ (hy x).1
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg m))
  apply sum_le_sum
  intro j _
  by_cases hj : b (x i j) ∈ timedOutput A n (F x) s t
  · rw [retained,ite_eq_left hj]
    exact (hb x _).1
  · simp [retained,surviving,hj]

end Table

end
end Secretary.Partition
