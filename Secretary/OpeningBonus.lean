import Secretary.OpeningSample

/-! At each positive share height, average the protection at the first
stop against the later share count. Nested birth sets allow the full
hypergeometric tail in this estimate. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n : ℕ} (f : Objective n)

variable (O : Items n) (q : Fin n → ℝ) (z : ℝ)

def marked : Finset O := univ.filter fun i : O => 0 < z ∧ z ≤ q i

theorem marked_card : (marked O q z).card = (above O q z).card := by
  have he : (marked O q z).map (Function.Embedding.subtype (· ∈ O)) = above O q z := by
    ext i
    simp [marked,above,and_comm,and_left_comm]
  rw [← he,card_map]

theorem marked_hits (T : Finset O) (p : Equiv.Perm O) :
    hits T (marked O q z) p = (above (labels O T p) q z).card := by
  simp [above,labels,filter_map,hits,marked,Function.comp_def]
  rfl

theorem marked_subset (hq : Shares f O q) : marked O q z ⊆ marked O (singles f) z := by
  intro i hi
  obtain ⟨_,hz,h⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_univ _,hz,h.trans (hq.upper _ i.property)⟩

variable (e : Stop) (cap : ℕ)

def guardAt (v h : ℕ) := if v = 0 ∧ e.rank ≤ h then 1 else remaining e 1

theorem guardAt_mono (v : ℕ) : Monotone (guardAt e v) := by
  intro i j hij
  have h := (remain_bounds e (d := 1) ⟨zero_le_one,le_rfl⟩).2
  unfold guardAt
  split_ifs <;> first | exact le_rfl | exact h | omega

theorem guardAt_le (hc : 0 < cap) (S : Finset O) (p : Equiv.Perm O) :
    guardAt e (outsiders f O cap z) (hits S (marked O (singles f) z) p) ≤
      openingSurvival f O (labels O S p) e := by
  rw [marked_hits]
  unfold guardAt
  have h := (remain_bounds e (d := 1) ⟨zero_le_one,le_rfl⟩).2
  split
  next ho =>
    have he : above (univ \ O) (singles f) z = ∅ := by
      apply card_eq_zero.mp
      have hv := ho.1
      unfold outsiders at hv
      unfold singles
      omega
    rw [openingSurvival,ite_eq_left (show protectedCore f O (labels O S p) e from ⟨z,ho.2,he⟩)]
  next =>
    unfold openingSurvival
    split <;> first | exact le_rfl | exact h

def startD (k a c v : ℕ) := hyp k a c (guardAt e v)

theorem later_bonus (hq : Shares f O q) (hn : O.Nonempty) (hc : 0 < cap)
    (S T : Finset O) (hst : S ⊆ T) :
    startD e O.card (coreCount f O z) S.card (outsiders f O cap z) *
      ((T.card : ℝ) / O.card * height O q z) ≤
      ∑ p : Equiv.Perm O, uniform p *
        (openingSurvival f O (labels O S p) e * height (labels O T p) q z) := by
  have h := correlated S T (marked O (singles f) z) (marked O q z) hst
    (marked_subset f O q z hq) _ (guardAt_mono e (outsiders f O cap z))
    (nonempty_coe_sort.mpr hn)
  rw [sample_hits,marked_card,marked_card,Fintype.card_coe] at h
  refine h.trans (sum_le_sum ?_)
  intro p _
  rw [marked_hits O q z T p]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (guardAt_le f O z e cap hc S p) (Nat.cast_nonneg _))
    (by unfold uniform; positivity)

theorem later_base (hn : O.Nonempty) (T : Finset O) :
    (T.card : ℝ) / O.card * height O q z ≤
      ∑ p : Equiv.Perm O, uniform p * height (labels O T p) q z := by
  have h := correlated T T (marked O q z) (marked O q z) Subset.rfl Subset.rfl
    (fun _ => 1) monotone_const (nonempty_coe_sort.mpr hn)
  simpa only [mul_one,one_mul,uniform_mass,Fintype.card_coe,marked_card,marked_hits,height]
    using h

end
end Secretary.RankStop
