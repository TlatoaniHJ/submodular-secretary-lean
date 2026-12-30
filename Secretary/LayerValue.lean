import Secretary.LayerCatch

/-! Reindex the sampled graph by ordered layer pairs. The normalized kernel
turns estimates uniform on those pairs into estimates for the entire graph. -/
open Finset SubmodularSecretary
namespace Secretary.Partition.Grid
open _root_.Secretary.Partition.Dyadic
noncomputable section
variable {m k n T : ℕ} {ρ B : ℝ} (G : Grid m k n) (D : Row.Hard k ρ B)

theorem index_sum (f : G.Index → ℝ) :
    ∑ z, f z = ∑ i, ∑ j, ∑ u, ∑ a, f ⟨i,j,u,a⟩ := by
  simp only [Fintype.sum_sigma,Fintype.sum_prod_type]

theorem weighted_sum (A : Kernel m) (f : G.Index → ℝ) :
    (∑ z : G.Index, A z.1 z.2.1 * (G.r z.1 : ℝ)⁻¹ * f z) =
    bill A (fun i j => average fun u => ∑ a, f ⟨i,j,u,a⟩) := by
  rw [G.index_sum]
  simp only [bill,average,← mul_sum,mul_assoc]

def peaks (x : G.Samples D) (i : Fin m) := average (fun u => D.peak (x i u))

theorem draw_mean (x : G.Samples D) (z : G.Index) :
    (G.draw z).mean (G.weight D x z) = G.peaks D x z.2.1 := by
  unfold Prior.mean draw Prior.uniform
  simp only [Target,Fintype.card_fin,← mul_sum]
  rfl

theorem full_value (A : Kernel m) (x : G.Samples D) :
    (∑ z, if G.source z ∈ G.plan (G.winner D x) (fun _ => ∅) then
      G.price D A x z * (G.draw z).mean (G.weight D x z) else 0) =
      bill A (fun i j => G.peaks D x i * G.peaks D x j) := by
  rw [G.index_sum]
  simp only [source,mem_plan,notMem_empty,not_false_eq_true,true_and,price,draw_mean,
    sum_ite_eq',mem_univ,ite_true]
  simp only [winner,bill,peaks,average,Row.Hard.peak,← sum_mul,← mul_sum,mul_assoc]

theorem bill_le {A : Kernel m} (ha : forward A) {f g : Fin m → Fin m → ℝ}
    (h : ∀ i j, i < j → f i j ≤ g i j) : bill A f ≤ bill A g := by
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases hij : i < j
  · exact mul_le_mul_of_nonneg_left (h i j hij) (ha i j).1
  · simp [(ha i j).2 (le_of_not_gt hij)]

theorem bill_fixed {A : Kernel m} (hb : bill A (fun _ _ => 1) = 1) (c : ℝ) :
    bill A (fun _ _ => c) = c := by
  simp only [bill,mul_one] at hb
  simp only [bill,← sum_mul,hb,one_mul]

theorem bill_upper {A : Kernel m} (ha : forward A) (hb : bill A (fun _ _ => 1) = 1)
    {f : Fin m → Fin m → ℝ} {c : ℝ} (h : ∀ i j, i < j → f i j ≤ c) : bill A f ≤ c :=
  (bill_le ha (g := fun _ _ => c) h).trans_eq (bill_fixed hb c)

theorem bill_mean {ι : Type} [Fintype ι] (R : Prior ι) (A : Kernel m)
    (f : ι → Fin m → Fin m → ℝ) :
    R.mean (fun x => bill A (f x)) = bill A (fun i j => R.mean (fun x => f x i j)) := by
  simp only [bill,Prior.exchange,Prior.scale]

theorem lost_value {A : Kernel m} (ha : forward A) (hb : bill A (fun _ _ => 1) = 1)
    {M τ : ℝ} (hM : 0 ≤ M) (hm : ∀ a, D.peak a ≤ M) (x : G.Samples D) (y : G.Tables T)
    (he : ∀ i, ((G.exposed y i).card : ℝ) ≤ G.r i * τ) :
    (∑ z, if G.source z ∈ G.plan (G.winner D x) (fun _ => ∅) \ G.bench D x y then
      G.price D A x z else 0) ≤ τ * M := by
  let f := fun i => average fun u : Fin (G.r i) =>
    if u ∈ G.exposed y i then D.peak (x i u) else 0
  have hh (i : Fin m) : f i ≤ τ * M := by
    have hi : (0:ℝ) < G.r i := by exact_mod_cast G.pos i
    unfold f average
    rw [inv_mul_le_iff₀ hi,← sum_filter,filter_mem_eq_inter,univ_inter,← mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right (he i) hM)
    simpa using sum_le_sum (s := G.exposed y i) (fun u _ => hm (x i u))
  refine le_trans ?_ (bill_upper ha hb (f := fun i _ => f i) (fun i _ _ => hh i))
  rw [G.index_sum]
  unfold bill
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  unfold f average
  rw [← mul_assoc,mul_sum]
  apply sum_le_sum
  intro u _
  by_cases hu : u ∈ G.exposed y i
  · simp [source,bench,hu,price,winner,Row.Hard.peak]
  · simp [source,bench,hu]

theorem mean_peaks (i : Fin m) : (G.rows D).mean (fun x => G.peaks D x i) = 1 := by
  have h := G.row_mean D i (Prior.empirical D.peak)
  exact h.trans ((D.law.empirical_mean (G.pos i) D.peak).trans D.expectation)

theorem peaks_cross (i j : Fin m) (h : i < j) :
    (G.rows D).mean (fun x => G.peaks D x i * G.peaks D x j) = 1 := by
  have e := D.law.empirical_mean (G.pos j) D.peak
  rw [D.expectation] at e
  have he : (D.law.iid (G.r j)).mean (fun z => average fun u => D.peak (z u)) = 1 := e
  refine Eq.trans ?_ (G.mean_peaks D i)
  unfold rows
  conv_lhs => rw [Prior.resample _ j]
  congr 1
  funext x
  simp only [peaks,Function.update_self,Function.update_of_ne h.ne,Prior.scale,he,mul_one]

theorem offline {A : Kernel m} (ha : forward A) (hb : bill A (fun _ _ => 1) = 1)
    (ht : 0 < T) {M τ : ℝ} (hM : 0 ≤ M) (hm : ∀ a, D.peak a ≤ M)
    (he : ∀ (y : G.Tables T) i, ((G.exposed y i).card : ℝ) ≤ G.r i * τ) :
    1 - τ * M * M ≤ (G.rows D).mean (fun x => (Prior.tables G.draw T).mean
      fun y => G.objective D A x y (G.bench D x y)) := by
  have h (x : G.Samples D) := Table.graph_offline G.draw G.source (G.target D x)
    (G.price D A x) (G.weight D x) ht (G.price_nn D ha x)
    (fun z v => ⟨(D.positive _).le,hm _⟩) hM (G.plan (G.winner D x) (fun _ => ∅))
    (G.bench D x) (fun y => G.plan_sub _ _) (G.bench_avoids D ha x)
    (fun y => G.lost_value D ha hb hM hm x y (he y))
  apply le_trans _ ((G.rows D).mono h)
  simp only [full_value,Prior.sub,Prior.const]
  exact sub_le_sub (hb.symm.le.trans ((bill_le ha (fun i j hij => (G.peaks_cross D i j hij).symm.le)).trans_eq
    (bill_mean (G.rows D) A (fun x i j => G.peaks D x i * G.peaks D x j)).symm)) le_rfl

end
end Secretary.Partition.Grid
