import Secretary.Greedy

/-! A single rank-calendar stop. Rankings use the existing fixed tie
order. At the first stop a singleton ranking induces the same order
on strictly positive gains as the marginal ranking. -/
open Finset SubmodularSecretary
namespace Secretary.RankStop
open Arrival
noncomputable section
variable {n : ℕ} (f : Objective n) (A C : Items n) (ℓ : ℕ)

def profit (x : Fin n) := max (f (insert x A) - f A) 0

def buy (x : Fin n) := if f A < f (insert x A) then insert x A else A

theorem buy_gain (x : Fin n) : f (buy f A x) - f A = profit f A x := by
  unfold buy profit
  split
  next h => exact (max_eq_left (sub_nonneg.mpr h.le)).symm
  next h => rw [max_eq_right (sub_nonpos.mpr (not_lt.mp h)),sub_self]

theorem profit_sum (hs : Submodular f) :
    f (C ∪ A) - f A ≤ ∑ i ∈ C, profit f A i := by
  induction C using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [insert_union,sum_insert hi]
    by_cases ha : i ∈ A
    · rw [insert_eq_of_mem (mem_union_right S ha)]
      exact ih.trans (le_add_of_nonneg_left (le_max_right _ _))
    have h1 : insert i A ∪ (S ∪ A) = insert i (S ∪ A) := by ext; simp; grind
    have h2 : insert i A ∩ (S ∪ A) = A := by ext; simp; grind
    have h := hs (insert i A) (S ∪ A)
    rw [h1,h2] at h
    have h3 : f (insert i A) - f A ≤ profit f A i := le_max_left _ _
    linarith

def winners (S : Items n) (g : Fin n → ℝ) : Items n :=
  ((ordered S g).take ℓ).toFinset

theorem ranked (S : Items n) (g : Fin n → ℝ) (i : Fin n) (hi : i ∈ S)
    (hout : i ∉ winners ℓ S g) :
    (winners ℓ S g).card = ℓ ∧ ∀ j ∈ winners ℓ S g, g i ≤ g j := by
  let l := ordered S g
  have hn : i ∉ l.take ℓ := fun h => hout (List.mem_toFinset.mpr h)
  have hm : i ∈ l := (ordered_mem S g _).mpr hi
  have hd : i ∈ l.drop ℓ := by
    rw [← List.take_append_drop ℓ l,List.mem_append] at hm
    exact hm.resolve_left hn
  have hl : ℓ ≤ l.length := by
    by_contra! he
    exact hn (by rw [List.take_of_length_le he.le]; exact hm)
  refine ⟨?_,?_⟩
  · rw [winners,List.toFinset_card_of_nodup ((ordered_nodup S g).take),
      List.length_take,min_eq_left hl]
  · have hp : l.Pairwise (before g) := ordered_pairwise S g
    rw [← List.take_append_drop ℓ l,List.pairwise_append] at hp
    intro j hj
    rcases hp.2.2 j (List.mem_toFinset.mp hj) i hd with h|h
    · exact h.le
    · exact h.1.ge

/-- The score at the best omitted core element controls the deficit,
including when some positions are empty. -/
theorem top_sum (g : Fin n → ℝ) (hg : ∀ i, 0 ≤ g i) (G : Items n)
    (hr : ∀ i ∈ C, i ∉ G → 0 < g i → G.card = ℓ ∧ ∀ j ∈ G, g i ≤ g j) :
    (ℓ : ℝ) * (∑ i ∈ C, g i) ≤ (max C.card ℓ : ℕ) * (∑ i ∈ G, g i) := by
  have hn : 0 ≤ ∑ i ∈ G, g i := sum_nonneg fun i _ => hg i
  have hm : (ℓ : ℝ) ≤ ↑(max C.card ℓ) := Nat.cast_le.mpr (le_max_right _ _)
  by_cases h : ∃ i ∈ C \ G, 0 < g i
  · obtain ⟨i,hi,hi'⟩ := h
    obtain ⟨x,hx,hmax⟩ := exists_max_image (C \ G) g ⟨i,hi⟩
    have hx' := hi'.trans_le (hmax i hi)
    obtain ⟨he,hg'⟩ := hr x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2 hx'
    have h₁ : ∑ j ∈ C \ G, g j ≤ ((C \ G).card : ℝ) * g x := by
      simpa using sum_le_sum (s := C \ G) hmax
    have h₂ : ((G \ C).card : ℝ) * g x ≤ ∑ j ∈ G \ C, g j := by
      simpa using sum_le_sum (s := G \ C) (fun j hj => hg' j (mem_sdiff.mp hj).1)
    have h₃ : (ℓ : ℝ) * g x ≤ ∑ i ∈ G, g i := by
      simpa [he] using sum_le_sum (s := G) hg'
    have hc : ((C \ G).card : ℝ) + (C ∩ G).card = C.card := by
      exact_mod_cast card_sdiff_add_card_inter C G
    have hd : ((G \ C).card : ℝ) + (C ∩ G).card = ℓ := by
      rw [← he,inter_comm]; exact_mod_cast card_sdiff_add_card_inter G C
    have ha : (∑ i ∈ C, g i) ≤ (∑ i ∈ G, g i) + (↑(max C.card ℓ) - (ℓ:ℝ)) * g x := by
      rw [← sum_inter_add_sum_sdiff C G,← sum_inter_add_sum_sdiff G C,inter_comm G C]
      have hle : ((C \ G).card : ℝ) - (G \ C).card ≤ ↑(max C.card ℓ) - (ℓ:ℝ) := by
        linarith [show (C.card : ℝ) ≤ ↑(max C.card ℓ) from Nat.cast_le.mpr (le_max_left _ _)]
      linarith [mul_le_mul_of_nonneg_right hle hx'.le]
    linarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) ℓ),
      mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hm)]
  · push Not at h
    have hle : (∑ i ∈ C, g i) ≤ ∑ i ∈ G, g i := by
      rw [← sum_inter_add_sum_sdiff C G]
      exact (add_le_of_nonpos_right (sum_nonpos h)).trans
        (sum_le_sum_of_subset_of_nonneg inter_subset_right fun i _ _ => hg i)
    exact (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hm hn)


theorem winners_card (S : Items n) (g : Fin n → ℝ) : (winners ℓ S g).card ≤ ℓ := by
  rw [winners,List.toFinset_card_of_nodup (ordered_nodup S g).take,List.length_take]
  exact min_le_left _ _

theorem winners_subset (S : Items n) (g : Fin n → ℝ) : winners ℓ S g ⊆ S := by
  intro i hi
  exact (ordered_mem S g i).mp (List.mem_of_mem_take (List.mem_toFinset.mp hi))

def score (first : Bool) (i : Fin n) :=
  if first then f {i} else profit f A i

/-- Each occupied position contributes the value after its purchase
test. Each remaining position contributes the original value. -/
def mean (G : Items n) :=
  ((∑ i ∈ G, f (buy f A i)) + ((ℓ - G.card : ℕ) : ℝ) * f A) / ℓ

theorem mean_eq (hl : 0 < ℓ) {G : Items n} (hc : G.card ≤ ℓ) :
    mean f A ℓ G = f A + (∑ i ∈ G, profit f A i) / ℓ := by
  have he : (∑ i ∈ G, profit f A i) = (∑ i ∈ G, f (buy f A i)) - (G.card : ℝ) * f A := by
    simp only [← buy_gain,sum_sub_distrib,sum_const,nsmul_eq_mul]
  rw [he,mean,Nat.cast_sub hc]
  have hp : 0 < (ℓ : ℝ) := by positivity
  field_simp
  ring

theorem mean_mono (hl : 0 < ℓ) (S : Items n) (v : Fin n → ℝ) :
    f A ≤ mean f A ℓ (winners ℓ S v) := by
  rw [mean_eq f A ℓ hl (winners_card _ _ _)]
  exact le_add_of_nonneg_right (div_nonneg
    (sum_nonneg fun i _ => le_max_right _ _) (Nat.cast_nonneg _))

/-- The pool S need only contain the elements of C of positive
marginal. A prior proposal can be omitted as soon as its gain is zero. -/
theorem mean_bound (hs : Submodular f) (hl : 0 < ℓ)
    (S : Items n) (first : Bool) (hfirst : first = true → A = ∅)
    (hpool : ∀ i ∈ C, 0 < profit f A i → i ∈ S) :
    (1-1/(max C.card ℓ : ℕ)) * f A + f (C ∪ A) / (max C.card ℓ : ℕ) ≤
      mean f A ℓ (winners ℓ S (score f A first)) := by
  have htop := top_sum C ℓ (profit f A) (fun _ => le_max_right _ _)
    (winners ℓ S (score f A first)) (by
      intro i hi hout hp
      obtain ⟨hc,hv⟩ := ranked ℓ S _ i (hpool i hi hp) hout
      refine ⟨hc,fun j hj => ?_⟩
      have h := hv j hj
      cases first
      · exact h
      · rw [hfirst rfl]
        exact max_le_max (sub_le_sub (show f {i} ≤ f {j} from h) le_rfl) le_rfl)
  rw [mean_eq f A ℓ hl (winners_card _ _ _)]
  have hp : 0 < (ℓ : ℝ) := by positivity
  have hm : 0 < (↑(max C.card ℓ) : ℝ) := by positivity
  have hgain := (mul_le_mul_of_nonneg_left (profit_sum f A C hs) hp.le).trans htop
  field_simp
  linarith

end
end Secretary.RankStop
