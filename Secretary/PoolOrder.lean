import Secretary.PoolSwap

/-! Obtain a uniform law on ordered prefixes by invariance of the
weighted list under swapping any two pool labels. -/
open Finset SubmodularSecretary
namespace Secretary.RankStop
noncomputable section
variable {n : ℕ} {Ω : Type} [Fintype Ω] {T G : Items n}

variable (w : Ω → ℝ) (d : Ω → List (Fin n))

theorem pool_exchange_draw (he : exchangeable T w d)
    (hd : ∀ ω, (d ω).Nodup) (ht : ∀ ω, (d ω).toFinset = T)
    {j : ℕ} (hj : j < T.card) (F : List (Fin n) → ℝ) :
    ↑(T.card-j) * (∑ ω, w ω * F ((d ω).take (j+1))) =
      ∑ ω, w ω * ∑ i ∈ T \ ((d ω).take j).toFinset, F ((d ω).take j ++ [i]) := by
  have hs (i r : Fin n) (hi : i ∈ T) (hr : r ∈ T) :
      (∑ ω, w ω * eventPay j i r (fun p => F (p ++ [i])) (d ω)) =
        ∑ ω, w ω * eventPay j r i (fun p => F (p ++ [i])) (d ω) := by
    rw [← he i hi r hr (eventPay j i r (fun p => F (p ++ [i])))]
    simp only [eventPay_swap]
  have hv (ω : Ω) : ↑(T.card-j) * (w ω * F ((d ω).take (j+1))) =
      ∑ r ∈ T, ∑ i ∈ T, w ω * eventPay j i r (fun p => F (p ++ [i])) (d ω) := by
    simp only [← mul_sum,pool_sum_current (hd ω) (ht ω) hj F]
    rw [mul_left_comm]
  have hu (ω : Ω) : w ω * (∑ i ∈ T \ ((d ω).take j).toFinset, F ((d ω).take j ++ [i])) =
      ∑ i ∈ T, ∑ r ∈ T, w ω * eventPay j r i (fun p => F (p ++ [i])) (d ω) := by
    simp only [← mul_sum,pool_sum_candidates (hd ω) (ht ω) hj F]
  rw [mul_sum]
  simp only [hu,hv]
  rw [sum_comm,sum_comm (s := univ)]
  conv_rhs =>
    arg 2
    ext i
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro r hr
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  exact hs i r hi hr

def orderedLaw (hw : ∀ ω, 0 ≤ w ω) (he : exchangeable T w d)
    (hd : ∀ ω, (d ω).Nodup) (ht : ∀ ω, (d ω).toFinset = T) : PoolLaw T Ω where
  w := w
  nonneg := hw
  path j ω := (d ω).take j
  start _ _ := rfl
  support _ hj ω _ := pool_prefix (hd ω) (ht ω) hj
  draw _ hj := pool_exchange_draw w d he hd ht hj


theorem ordered_pool_bound (hw : ∀ ω, 0 ≤ w ω) (he : exchangeable T w d)
    (hd : ∀ ω, (d ω).Nodup) (ht : ∀ ω, (d ω).toFinset = T)
    (f : Objective n) (hn : Nonnegative f) (hf : Submodular f) (hG : G ⊆ T)
    {j : ℕ} (hj : j ≤ T.card) :
    poolValue T G f (poolNumerator G.card (T \ G).card j) * (∑ ω, w ω) ≤
      poolScale (T \ G).card * (T.card.descFactorial j : ℝ) *
        (∑ ω, w ω * f (poolBuy f ((d ω).take j))) :=
  pool_bound (orderedLaw w d hw he hd ht) G f hn hf hG hj


end
end Secretary.RankStop
