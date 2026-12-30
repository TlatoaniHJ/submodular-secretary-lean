import Secretary.TrackRank
import Secretary.InitialRank

/-! Change of the two virtual ranks at a purchase (ms:lem:erasure).
The transfer gain is recorded before either set undergoes removals. -/
open SubmodularSecretary Finset
namespace Secretary.Payments.Track
open Arrival Residual Calendar Coupling
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (V z : ℝ) (O : List (Fin n))
variable (d : Track n) (S : Items n) (x : Fin n)

def q : ℝ := (M.rank (whole d S) : ℝ) - M.rank (middle d S)
def j : ℝ := (M.rank (middle d S) : ℝ) - (base d S).card

def transfer : ℝ := if x ∈ d.Z ∧ ¬spanned M (middle d S) x then 1 else 0

theorem initial (hi : M.indep O.toFinset = true) :
    let d₀ := start M f (f O.toFinset) z O
    q M d₀ S = (extra M f O z S : ℝ) ∧ j M d₀ S = 0 := by
  let T := ownerSet f (f O.toFinset) z O ∅ ∩ S
  have hs : T ⊆ O.toFinset := inter_subset_left.trans (owner_subset f _ _ _ _)
  have he := independent_rank M T (M.hereditary hs hi)
  have hh : T.card ≤ M.rank (T ∪ (exterior f (f O.toFinset) z M O ∩ S)) :=
    M.rank_lower _ _ (M.hereditary hs hi) subset_union_left
  simp only [q,j,whole,middle,base,start,union_empty,extra]
  rw [he,Nat.cast_sub hh,sub_self]
  exact ⟨rfl,rfl⟩

theorem transfer_eq (h : Valid M f V z O d) (hx : x ∉ d.A)
    (hi : M.indep (insert x d.A) = true) :
    (M.rank (base d S ∪ (move M f V z O d x).B) : ℝ) =
      M.rank (middle d S) + transfer M d S x := by
  simp only [move,← (h.live x hx hi).2,transfer]
  by_cases hz : x ∈ d.Z
  · rw [ite_eq_left hz,union_insert]
    change (M.rank (insert x (middle d S)) : ℝ) = _
    have h1 := M.rank_insert_le (middle d S) x
    have h2 := M.rank_mono (subset_insert x (middle d S))
    by_cases he : spanned M (middle d S) x
    · simp [he,show M.rank (insert x (middle d S)) = M.rank (middle d S) from he]
    · rw [ite_eq_left ⟨hz,he⟩]
      unfold spanned at he
      exact_mod_cast (show M.rank (insert x (middle d S)) = M.rank (middle d S) + 1 by omega)
  · simp [hz,middle]

theorem base_drop (h : Valid M f V z O d) :
    (base (move M f V z O d x) S).card + (lost M f V z O d.A x ∩ S).card =
      (base d S).card := by
  have he : base (move M f V z O d x) S = base d S \ (lost M f V z O d.A x ∩ S) := by
    ext i
    simp only [move,base,mem_inter,mem_sdiff]
    tauto
  rw [he]
  exact card_sdiff_add_card_eq_card (inter_subset_inter (lost_subset M f V z O d x h) Subset.rfl)

theorem middle_bound :
    M.rank (base d S ∪ (move M f V z O d x).B) ≤
      M.rank (middle (move M f V z O d x) S) + (lost M f V z O d.A x ∩ S).card := by
  apply rank_loss_bound M ∅ _ _ _ M.empty (empty_subset _)
  intro i hi hn _
  simp only [middle,base,move,mem_union,mem_inter,mem_sdiff] at hi hn ⊢
  tauto

theorem erasure (hm : MonotoneObjective f) (hf : Submodular f)
    (h : Valid M f V z O d) (hx : x ∉ d.A) (hi : M.indep (insert x d.A) = true)
    (hs : x ∈ S) :
    let e := move M f V z O d x
    let ι := transfer M d S x
    let δq := q M e S - q M d S + ι
    let δj := j M e S - j M d S - ι
    0 ≤ δj ∧ δq + δj ≤ ((lost M f V z O d.A x ∩ S).card : ℝ) -
      secondLoss M f V z d.A S (ownerSet f V z O ∅ ∪ exterior f V z M O) x := by
  have hl := Nat.cast_le (α := ℝ) |>.mpr (loss_bound M f V z O d S x hm hf h hx hi hs)
  have hu := Nat.cast_le (α := ℝ) |>.mpr (middle_bound M f V z O d S x)
  have hd := congrArg (Nat.cast : ℕ → ℝ) (base_drop M f V z O d S x h)
  push_cast at hl hu hd
  rw [transfer_eq M f V z O d S x h hx hi] at hu
  simp only [q,j]
  constructor
  · linarith only [hu,hd]
  · linarith only [hl,hd]

end
end Secretary.Payments.Track
