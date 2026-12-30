import Secretary.PoolSymmetry

/-! The last draw is either a core element or an outsider. Splitting
on these two possibilities gives a recurrence for the total mass
and any payoff on the ordered prefix. -/
open Finset SubmodularSecretary
namespace Secretary.RankStop
noncomputable section
variable {n : ℕ} {Ω : Type} [Fintype Ω] {T G : Items n}

variable (L : PoolLaw T Ω) (G : Items n)

theorem owned_append (l : List (Fin n)) (i : Fin n) (hi : i ∉ l.toFinset) :
    owned G (l ++ [i]) = owned G l + if i ∈ G then 1 else 0 := by
  have hs : (l ++ [i]).toFinset = insert i l.toFinset := by ext; simp
  rw [owned,owned,hs]
  by_cases h : i ∈ G
  · have he : G ∩ insert i l.toFinset = insert i (G ∩ l.toFinset) := by
      ext a
      simp
      grind
    rw [he,card_insert_of_notMem (by simp_all),ite_eq_left h]
  · have he : G ∩ insert i l.toFinset = G ∩ l.toFinset := by
      ext a
      simp
      grind
    rw [he,ite_eq_right h,add_zero]

def sliceBranch (j x : ℕ) (S : Items n) (F : List (Fin n) → ℝ) :=
  ∑ ω, slice L G j x ω * ∑ i ∈ S \ (L.path j ω).toFinset, F (L.path j ω ++ [i])

theorem split_pool (hG : G ⊆ T) (l : List (Fin n)) (x : ℕ) (F : List (Fin n) → ℝ) :
    (∑ i ∈ T \ l.toFinset, if owned G (l ++ [i]) = x then F (l ++ [i]) else 0) =
      (if owned G l + 1 = x then ∑ i ∈ G \ l.toFinset, F (l ++ [i]) else 0) +
      (if owned G l = x then ∑ i ∈ (T \ G) \ l.toFinset, F (l ++ [i]) else 0) := by
  have he : T \ l.toFinset = (G \ l.toFinset) ∪ ((T \ G) \ l.toFinset) := by
    ext i
    simp only [mem_sdiff,mem_union]
    grind
  have hd : Disjoint (G \ l.toFinset) ((T \ G) \ l.toFinset) := by
    rw [Finset.disjoint_left]
    simp only [mem_sdiff]
    tauto
  rw [he,sum_union hd]
  congr 1
  · rw [ite_sum_zero]
    apply sum_congr rfl
    intro i hi
    rw [owned_append G _ _ (mem_sdiff.mp hi).2,ite_eq_left (mem_sdiff.mp hi).1]
  · rw [ite_sum_zero]
    apply sum_congr rfl
    intro i hi
    rw [owned_append G _ _ (mem_sdiff.mp hi).2,ite_eq_right (mem_sdiff.mp (mem_sdiff.mp hi).1).2,
      add_zero]

theorem slice_draw (hG : G ⊆ T) {j : ℕ} (hj : j < T.card) (x : ℕ)
    (F : List (Fin n) → ℝ) :
    ↑(T.card-j) * (∑ ω, slice L G (j+1) x ω * F (L.path (j+1) ω)) =
      (if x = 0 then 0 else sliceBranch L G j (x-1) G F) +
        sliceBranch L G j x (T \ G) F := by
  have he := L.draw j hj (fun l => if owned G l = x then F l else 0)
  simp only [split_pool G hG, mul_add, sum_add_distrib,mul_ite,mul_zero] at he
  unfold sliceBranch slice
  simp only [ite_mul,zero_mul]
  rw [he]
  congr 1
  cases x with
  | zero => simp
  | succ x => simp

def sliceMass (j x : ℕ) := ∑ ω, slice L G j x ω

theorem branch_mass {j x : ℕ} (S : Items n) {c : ℕ}
    (hc : ∀ ω, slice L G j x ω ≠ 0 → (S \ (L.path j ω).toFinset).card = c) :
    sliceBranch L G j x S (fun _ => 1) = c * sliceMass L G j x := by
  unfold sliceBranch sliceMass
  rw [mul_sum]
  apply sum_congr rfl
  intro ω _
  by_cases h : slice L G j x ω = 0
  · simp [h]
  simp [hc ω h,mul_comm]

theorem sliceMass_draw (hG : G ⊆ T) {j : ℕ} (hj : j < T.card) (x : ℕ) :
    ↑(T.card-j) * sliceMass L G (j+1) x =
      (if x = 0 then 0 else ↑(G.card-(x-1)) * sliceMass L G j (x-1)) +
        ↑((T \ G).card-(j-x)) * sliceMass L G j x := by
  have h := slice_draw L G hG hj x (fun _ => 1)
  rw [branch_mass L G _ (fun _ => slice_left L G),
    branch_mass L G _ (fun _ => slice_right L G hj.le)] at h
  simpa only [mul_one,sliceMass] using h


end
end Secretary.RankStop
