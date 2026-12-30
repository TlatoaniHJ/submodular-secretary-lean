import Secretary.SampleOrder

/-! Bernoulli sampling on a finite population. Marks outside a fixed
pool and its threshold can be integrated out one at a time. -/
open Finset SubmodularSecretary
namespace Secretary.RankStop
noncomputable section
variable {n : ℕ} {Ω : Type} [Fintype Ω] {T G : Items n}

variable (p : ℝ)

def sampleMass (S U : Items n) := p ^ U.card * (1-p) ^ (S.card - U.card)

def markMean (S : Items n) (F : Items n → ℝ) :=
  ∑ U ∈ S.powerset, sampleMass p S U * F U

theorem markMean_insert {x : Fin n} (hx : x ∉ T) (F : Items n → ℝ) :
    markMean p (insert x T) F =
      (1-p) * markMean p T F + p * markMean p T (fun U => F (insert x U)) := by
  unfold markMean
  rw [sum_powerset_insert hx,mul_sum,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro U hU
    have h := card_le_card (mem_powerset.mp hU)
    unfold sampleMass
    rw [card_insert_of_notMem hx,show T.card+1-U.card = T.card-U.card+1 by omega,pow_succ]
    ring
  · apply sum_congr rfl
    intro U hU
    have hx' : x ∉ U := fun h => hx (mem_powerset.mp hU h)
    unfold sampleMass
    rw [card_insert_of_notMem hx,card_insert_of_notMem hx',Nat.add_sub_add_right,pow_succ]
    ring

theorem markMean_const (S : Items n) (b : ℝ) : markMean p S (fun _ => b) = b := by
  induction S using Finset.induction_on with
  | empty => simp [markMean,sampleMass]
  | @insert x S hx ih => rw [markMean_insert p hx,ih]; ring

theorem markMean_restrict (T : Items n) (F : Items n → ℝ) :
    markMean p univ (fun U => F (T ∩ U)) = markMean p T F := by
  suffices h : ∀ R : Items n, markMean p (T ∪ R) (fun U => F (T ∩ U)) = markMean p T F by
    have hu : T ∪ univ = univ := by ext; simp
    simpa only [hu] using h univ
  intro R
  induction R using Finset.induction_on with
  | empty =>
    rw [union_empty]
    apply sum_congr rfl
    intro U hU
    dsimp only
    rw [inter_eq_right.mpr (mem_powerset.mp hU)]
  | @insert x R hx ih =>
    rw [union_insert]
    by_cases h : x ∈ T
    · rw [insert_eq_of_mem (mem_union_left R h),ih]
    have hx' : x ∉ T ∪ R := by simp [h,hx]
    have he (U : Items n) : T ∩ insert x U = T ∩ U := by ext; simp; grind
    rw [markMean_insert p hx']
    simp only [he,ih]
    ring

def thresholdEvent (T : Items n) (x : Fin n) (b : ℕ) (U : Items n) : Prop :=
  x ∈ U ∧ (T ∩ U).card = b

instance (T : Items n) (x : Fin n) (b : ℕ) (U : Items n) :
    Decidable (thresholdEvent T x b U) := by
  unfold thresholdEvent
  infer_instance

def thresholdProb (N b : ℕ) := p * (N.choose b * (p^b * (1-p)^(N-b)))

theorem threshold_mass {x : Fin n} (hx : x ∉ T) (b : ℕ) :
    markMean p univ (fun U => if thresholdEvent T x b U then 1 else 0) =
      thresholdProb p T.card b := by
  let F (U : Items n) : ℝ := if thresholdEvent T x b U then 1 else 0
  have he (U : Items n) : F (insert x T ∩ U) = F U := by
    simp [F,thresholdEvent,← inter_assoc,inter_eq_left.mpr (subset_insert x T)]
  have h0 : markMean p T F = 0 := by
    apply sum_eq_zero
    intro U hU
    have hx' : x ∉ U := fun h => hx (mem_powerset.mp hU h)
    simp [F,thresholdEvent,hx']
  have h1 : markMean p T (fun U => F (insert x U)) =
      T.card.choose b * (p^b * (1-p)^(T.card-b)) := by
    unfold markMean
    have hi (U : Items n) : T ∩ insert x U = T ∩ U := by ext; simp; grind
    calc
      _ = ∑ U ∈ powersetCard b T, sampleMass p T U := by
        rw [powersetCard_eq_filter,sum_filter]
        apply sum_congr rfl
        intro U hU
        simp [F,thresholdEvent,hi,inter_eq_right.mpr (mem_powerset.mp hU),mul_ite]
      _ = _ := by
        unfold sampleMass
        rw [sum_powersetCard _ _ (fun j => p^j * (1-p)^(T.card-j)),nsmul_eq_mul]
  have h := markMean_restrict p (insert x T) F
  simp only [he,markMean_insert p hx,h0,h1,mul_zero,zero_add] at h
  exact h


end
end Secretary.RankStop
