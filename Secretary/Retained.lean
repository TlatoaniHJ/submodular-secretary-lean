import Secretary.FixedScan
import Secretary.TrackLog

/-! When the deleted run retains x, any purchase that first separates
the ordinary run must be high. A low nonloop would already have left Z. -/
open SubmodularSecretary Finset
namespace Secretary.Payments.Track
open Arrival Residual Calendar Coupling
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (V z : ℝ) (O : List (Fin n))
variable (L D : Log n) (x : Fin n)

theorem retained : (record M f V z O (L ++ D)).Z ⊆ (record M f V z O L).Z := by
  induction D using List.reverseRecOn with
  | nil => simp
  | append_singleton D p ih =>
    obtain ⟨t,i⟩ := p
    rw [← List.append_assoc,last]
    exact ((filter_subset _ _).trans (erase_subset _ _)).trans ih

theorem unbought (hx : x ∈ (record M f V z O L).Z) : x ∉ bought L := by
  induction L using List.reverseRecOn with
  | nil => simp [bought]
  | append_singleton L p ih =>
    obtain ⟨t,i⟩ := p
    rw [last] at hx
    obtain ⟨hne,hz⟩ := mem_erase.mp (mem_filter.mp hx).1
    have he : bought (L ++ [(t,i)]) = insert i (bought L) := by ext; simp [bought]
    rw [he]
    exact fun h => ih hz ((mem_insert.mp h).resolve_left hne)

theorem divergence (hm : MonotoneObjective f) (hf : Submodular f)
    (hi : M.indep (bought L) = true) (h : sync x L D)
    (hx : x ∈ (record M f V z O D).Z) :
    L = D ∨ x ∈ (record M f V z O L).B := by
  classical
  rcases h with he|⟨w,t,ys,zs,rfl,rfl⟩
  · exact Or.inl he
  right
  have hs : insert x (bought w) ⊆ bought (w ++ (t,x)::ys) := by
    simp [bought,insert_subset_iff]
    exact subset_union_left.trans (subset_insert _ _)
  have hi' := M.hereditary hs hi
  have hw := M.hereditary (subset_insert x (bought w)) hi'
  have hz := retained M f V z O w zs hx
  have ha := unbought M f V z O w x hz
  have hv := valid_record M f V z O w hm hf hw
  rw [← selected M f V z O w] at ha hi'
  obtain ⟨he,hg⟩ := (hv.live x ha hi').2.mp hz
  rw [selected] at hg
  rw [buyers_eq]
  exact mem_filter.mpr ⟨he,w,t,ys,rfl,hg⟩

end
end Secretary.Payments.Track
