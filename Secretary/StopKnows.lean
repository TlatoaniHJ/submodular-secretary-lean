import Secretary.StopRefill

/-! The column covers previous accepted sets at the new label.
The row covers all labels at a new accepted set. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)


variable (p : Plan k) (f : Objective n) (S : Items n) (r : Purchases n) (x : Fin n)
open GeneralEveryK


variable {g : Objective n}

theorem filled_preserve {T : Items n} (h : f T = g T) (l : List (Items n)) :
    f T = filled f g l T := by
  unfold filled
  split <;> simp [h]

theorem knows_column (h : Knows f g S r) :
    Knows f (filled f g (columnQueries r x)) (insert x S) r := by
  intro v hv
  refine ⟨filled_preserve f (h v hv).1 _,?_⟩
  intro i hi
  rcases mem_insert.mp hi with rfl|hi
  · have he : insert i v.toFinset ∈ columnQueries r i :=
      List.mem_map.mpr ⟨v,(List.mem_tails _ _).mpr hv,rfl⟩
    simp [filled,he]
  exact filled_preserve f ((h v hv).2 i hi) _

theorem knows_row (hx : x ∈ S) (h : Knows f g S r) :
    Knows f (filled f g (rowQueries (x :: r) S)) S (x :: r) := by
  intro v hv
  rcases List.suffix_cons_iff.mp hv with rfl|hv
  · refine ⟨filled_preserve f (by rw [List.toFinset_cons];exact (h r (by simp)).2 x hx) _,?_⟩
    intro i hi
    have he : insert i (x :: r).toFinset ∈ rowQueries (x :: r) S :=
      List.mem_map.mpr ⟨i,mem_toList.mpr hi,rfl⟩
    simp only [filled,he,ite_true]
  exact ⟨filled_preserve f (h v hv).1 _,fun i hi => filled_preserve f ((h v hv).2 i hi) _⟩

theorem knows_initial (f : Objective n) : Knows f (fun _ => f ∅) ∅ [] := by
  intro v hv
  simp only [List.suffix_nil] at hv
  simp [hv]

end
end Secretary.RankStop
