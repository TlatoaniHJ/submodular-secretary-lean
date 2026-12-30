import Secretary.LayerComparison

/-! Expected revenue bound, conditioned on the clock vector and seed. -/
open Finset SubmodularSecretary
namespace Secretary.Partition.Grid
open _root_.Secretary.Partition.Dyadic
noncomputable section
variable {m k n T : ℕ} {ρ B : ℝ} (G : Grid m k n) (D : Row.Hard k ρ B)

theorem close_peaks {M τ : ℝ} (hm : ∀ a, D.peak a ≤ M) (ht : 0 < τ) (i : Fin m)
    (hs : M^2 / G.r i ≤ τ^2) :
    (G.rows D).mean (fun x => |G.peaks D x i - 1|) ≤ τ := by
  have hh := D.law.absolute_error (G.pos i) (f := D.peak)
    (fun a => ⟨(D.positive _).le,hm a⟩) ht hs
  rw [D.expectation] at hh
  exact (G.row_mean D i (fun z => |Prior.empirical D.peak z - 1|)).le.trans hh

variable {Ω : Type} (A : Kernel m) (P : TimedPolicy Ω n) (s : Ω) (t : Fin n → ℝ)

def charges (x : G.Samples D) (y : G.Tables T) :=
  bill A (fun i j => average (G.sales D t x (G.out D A P s t x y) i j))

def hist (l : ℕ) (x : G.Samples D) (y : G.Tables T) :=
  G.profile D l t x (G.out D A P s t x y)

theorem bill_plus (f g : Fin m → Fin m → ℝ) :
    bill A f + bill A g = bill A (fun i j => f i j + g i j) := by
  simp only [bill,mul_add,sum_add_distrib]

theorem charge_bound {l : ℕ} (hl : 0 < l) (ht : ∀ a, 0 ≤ t a ∧ t a < 1)
    (hp : Legal G.part P) (hB : 0 ≤ 1/B) (ha : forward A) (hb : bill A (fun _ _ => 1) = 1)
    {M τ : ℝ} (hM : 0 ≤ M) (hm : ∀ a, D.peak a ≤ M) (he : 0 < τ)
    (hs : ∀ i, M^2 / G.r i ≤ τ^2) (y : G.Tables T) :
    (G.rows D).mean (fun x => G.charges D A P s t x y) ≤
      (G.rows D).mean (fun x => revenue A (G.hist D A P s t l x y)) + (M*τ + 1/B) := by
  unfold charges revenue
  rw [bill_mean,bill_mean,← bill_fixed hb (M*τ + 1/B)]
  rw [bill_plus]
  apply bill_le ha
  intro i j hij
  have h (x : G.Samples D) := G.sales_average D t x (G.out D A P s t x y) hl ht
    (hp _ s t) hB hm i j
  apply le_trans ((G.rows D).mono h)
  rw [Prior.add,Prior.add,Prior.scale,Prior.scale,G.peaks_cross D i j hij,mul_one,add_assoc]
  exact add_le_add_right (add_le_add_left (mul_le_mul_of_nonneg_left
    (G.close_peaks D hm he j (hs j)) hM) _) _

theorem price_sum (ha : forward A) (hb : bill A (fun _ _ => 1) = 1) {M : ℝ}
    (hm : ∀ a j, D.pay a j ≤ M) (x : G.Samples D) : (∑ z, G.price D A x z) ≤ k * M := by
  unfold price
  rw [G.weighted_sum A (fun z => D.pay (x z.1 z.2.2.1) z.2.2.2)]
  apply bill_upper ha hb
  intro i j _
  apply le_trans _ (average_const (G.pos i) ((k:ℝ)*M)).le
  apply average_le
  intro u
  simpa using sum_le_sum (s := univ) (fun a _ => hm (x i u) a)

theorem charge_eq (x : G.Samples D) (y : G.Tables T) :
    (∑ z, Table.selected G.source (G.target D x) (G.price D A x) (G.weight D x) P s t y z *
      (G.draw z).mean (Table.surviving z (G.source z) (G.objective D A x) (G.target D x z)
        (G.weight D x z) P s t y)) = G.charges D A P s t x y := by
  let S := G.out D A P s t x y
  let f := fun z : G.Index => if G.source z ∈ S then
    D.pay (x z.1 z.2.2.1) z.2.2.2 * G.leftOver D t x S z.2.1 (t (G.source z)) else 0
  refine Eq.trans ?_ (G.weighted_sum A f)
  apply sum_congr rfl
  intro z _
  have h : (G.draw z).mean (Table.surviving z (G.source z) (G.objective D A x)
      (G.target D x z) (G.weight D x z) P s t y) =
      G.leftOver D t x S z.2.1 (t (G.source z)) := by
    unfold Prior.mean draw Prior.uniform
    simp only [Target,Fintype.card_fin,← mul_sum]
    rfl
  rw [h]
  change (if G.source z ∈ S then G.price D A x z else 0) * _ = _
  unfold f price
  split <;> simp [mul_assoc]

theorem table_payoff (ht : Function.Injective t) (ha : forward A)
    (hb : bill A (fun _ _ => 1) = 1) (hT : 0 < T)
    {M τ : ℝ} (hm : ∀ a j, D.pay a j ≤ M) (he : 0 < τ) (hs : M^2 / T ≤ τ^2)
    (x : G.Samples D) :
    (Prior.tables G.draw T).mean (fun y =>
      G.objective D A x y (G.out D A P s t x y)) ≤
    (Prior.tables G.draw T).mean (fun y => G.charges D A P s t x y) + k*M*τ := by
  have hh := Table.graph_online G.draw G.source (G.target D x) (G.price D A x)
    (G.weight D x) P s t ht (G.price_nn D ha x)
    (fun z v => ⟨(D.positive _).le,hm _ _⟩) hT he hs
  refine le_trans hh (add_le_add ?_ (mul_le_mul_of_nonneg_right (G.price_sum D A ha hb hm x) he.le))
  exact Prior.mono _ fun y => (G.charge_eq D A P s t x y).le

theorem online {l : ℕ} (hl : 0 < l) (ht : ∀ a, 0 ≤ t a ∧ t a < 1)
    (hit : Function.Injective t) (hp : Legal G.part P) (hB : 0 ≤ 1/B)
    (ha : forward A) (hb : bill A (fun _ _ => 1) = 1)
    {M τ : ℝ} (hM : 0 ≤ M) (hm : ∀ a j, D.pay a j ≤ M) (he : 0 < τ)
    (hs : ∀ i, M^2 / G.r i ≤ τ^2) (hT : 0 < T) (hsize : M^2 / T ≤ τ^2) :
    (G.rows D).mean (fun x => (Prior.tables G.draw T).mean fun y =>
      G.objective D A x y (G.out D A P s t x y)) ≤
    (G.rows D).mean (fun x => (Prior.tables G.draw T).mean fun y =>
      revenue A (G.hist D A P s t l x y)) + (M*τ + 1/B + k*M*τ) := by
  apply le_trans ((G.rows D).mono (G.table_payoff D A P s t hit ha hb hT hm he hsize))
  rw [Prior.add,Prior.const,← add_assoc]
  apply add_le_add_left
  rw [Prior.commute _ _ (G.charges D A P s t),
    Prior.commute _ _ (fun x y => revenue A (G.hist D A P s t l x y))]
  have hh := (Prior.tables G.draw T).mono
    (G.charge_bound D A P s t hl ht hp hB ha hb hM (fun a => hm a (D.best a)) he hs)
  rwa [Prior.add,Prior.const] at hh

end
end Secretary.Partition.Grid
/-! The objective family and weights precede every choice of policy, private
seed and arrival times. The latter enter only in the verification of the bound. -/
open Finset SubmodularSecretary
namespace Secretary.Partition.Grid
open _root_.Secretary.Partition.Dyadic
noncomputable section
variable {m k n T : ℕ} {ρ B : ℝ} (G : Grid m k n) (D : Row.Hard k ρ B)

def joint (T : ℕ) (z : G.Samples D × G.Tables T) :=
  (G.rows D).mass z.1 * (Prior.tables G.draw T).mass z.2

theorem joint_sum (f : G.Samples D → G.Tables T → ℝ) :
    (∑ z, G.joint D T z * f z.1 z.2) =
    (G.rows D).mean (fun x => (Prior.tables G.draw T).mean (f x)) := by
  rw [Fintype.sum_prod_type]
  simp only [joint,Prior.mean,mul_sum,mul_assoc]

theorem joint_mass (T : ℕ) : ∑ z, G.joint D T z = 1 := by
  simpa only [mul_one,Prior.const] using G.joint_sum D (T := T) (fun _ _ => 1)

theorem mean_score {l : ℕ} (A : Kernel m) (hl : 0 < l) (hpos : 0 < m) (ha : forward A)
    {τ : ℝ} (he : ∀ (y : G.Tables T) i, ((G.exposed y i).card : ℝ) ≤ G.r i * τ)
    (hr : 0 ≤ ρ) {Ω : Type} (P : TimedPolicy Ω n) (hp : Legal G.part P)
    (s : Ω) (t : Fin n → ℝ) (ht : Function.Injective t) (hu : ∀ a, 0 ≤ t a ∧ t a < 1) :
    (∑ z, G.joint D T z * average (fun i => total (G.hist D A P s t l z.1 z.2 i))) ≤ ρ + τ := by
  rw [G.joint_sum D (fun x y => average (fun i => total (G.hist D A P s t l x y i)))]
  rw [Prior.commute]
  apply Prior.upper
  intro y
  simp only [hist,profile_total _ _ _ _ _ hl hu]
  unfold average
  rw [Prior.scale,Prior.exchange]
  exact (average_le (g := fun _ => ρ + τ) (fun i =>
    G.layer_score D A P s t ha hp ht y i hr (he y i))).trans_eq (average_const hpos _)

theorem assemble {l : ℕ} (A : Kernel m) (hl : 0 < l) (hpos : 0 < m) (ha : forward A)
    (hb : bill A (fun _ _ => 1) = 1) (hr : 0 ≤ ρ) (hB : 0 ≤ 1/B)
    {δ M τ : ℝ} (hM : 0 ≤ M) (hm : ∀ a j, D.pay a j ≤ M) (he : 0 < τ)
    (hT : 0 < T) (hsize : M^2 / T ≤ τ^2)
    (hs : ∀ i, M^2 / G.r i ≤ τ^2)
    (hx : ∀ (y : G.Tables T) i, ((G.exposed y i).card : ℝ) ≤ G.r i * τ)
    (hc : ∀ i, k * M^2 / G.r i + (k*M)^2/l ≤ δ)
    (h₁ : τ * M * M ≤ δ) (h₂ : ρ + τ ≤ 1 / Real.exp 1 + δ)
    (h₃ : M*τ + 1/B + k*M*τ ≤ δ) :
    Nonempty (Layers δ l m A) := by
  have htop : ∀ a, D.peak a ≤ M := fun a => hm a _
  refine ⟨{ n := n, c := G.part, Ticket := G.Samples D × G.Tables T, finite := inferInstance
            w := G.joint D T, nonneg := fun z => mul_nonneg ((G.rows D).nonneg _)
              ((Prior.tables G.draw T).nonneg _)
            mass := G.joint_mass D T
            f := fun z => G.objective D A z.1 z.2
            cut := fun z => G.objective_cut D ha _ _
            S := fun z => G.bench D z.1 z.2
            legal := fun z => G.bench_legal D _ _
            offline := ?_, W := G.cap M, small := ?_, online := ?_ }⟩
  · rw [G.joint_sum D (fun x y => G.objective D A x y (G.bench D x y))]
    exact (sub_le_sub_left h₁ 1).trans (G.offline D ha hb hT hM htop hx)
  · intro i
    rw [cap_energy,cap_total]
    exact hc i
  intro Ω P hp s t ht hu
  refine ⟨fun z => G.hist D A P s t l z.1 z.2,fun z i j =>
    G.profile_bounds D t _ _ i j hM htop,
    (G.mean_score D A hl hpos ha hx hr P hp s t ht hu).trans h₂,?_⟩
  change (∑ z, G.joint D T z * G.objective D A z.1 z.2 (G.out D A P s t z.1 z.2)) ≤
    (∑ z, G.joint D T z * revenue A (G.hist D A P s t l z.1 z.2)) + δ
  rw [G.joint_sum D (fun x y => G.objective D A x y (G.out D A P s t x y)),
    G.joint_sum D (fun x y => revenue A (G.hist D A P s t l x y))]
  exact (G.online D A P s t hl hu ht hp hB ha hb hM hm he hs hT hsize).trans
    (add_le_add_right h₃ _)

end
end Secretary.Partition.Grid
