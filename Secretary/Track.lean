import Secretary.SampleRank

/-! The tracking sets retain owners and exteriors which become loops.
Only high exterior buyers transfer to the buyer set B. No sample
horizon or visibility information is used when updating the record. -/
open SubmodularSecretary Finset
namespace Secretary.Payments

structure Track (n : ℕ) where
  A : Items n
  P : Items n
  Z : Items n
  B : Items n

namespace Track
open Arrival Residual Calendar Coupling
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (V z : ℝ) (O : List (Fin n))

instance : Finite (Track n) :=
  Finite.of_injective (fun d => (d.A,d.P,d.Z,d.B)) (by
    rintro ⟨a,p,u,b⟩ ⟨c,q,v,d⟩ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    rfl)

def start : Track n := ⟨∅,ownerSet f V z O ∅,exterior f V z M O,∅⟩

variable (d : Track n) (x : Fin n)

def move : Track n where
  A := insert x d.A
  P := d.P \ lost M f V z O d.A x
  Z := (d.Z.erase x).filter fun i =>
    i ∉ insert x d.A → M.indep (insert i (insert x d.A)) = true →
      z ≤ gain f V (insert x d.A) i
  B := if x ∈ exterior f V z M O ∧ z ≤ gain f V d.A x then insert x d.B else d.B

structure Valid : Prop where
  indep : M.indep d.A = true
  owners : d.P ⊆ ownerSet f V z O ∅
  exteriorSet : d.Z ⊆ exterior f V z M O
  buyers : d.B ⊆ d.A ∩ exterior f V z M O
  live : ∀ i, i ∉ d.A → M.indep (insert i d.A) = true →
    (i ∈ d.P ↔ i ∈ active f V z O d.A) ∧
    (i ∈ d.Z ↔ i ∈ exterior f V z M O ∧ z ≤ gain f V d.A i)

theorem valid_start (hm : MonotoneObjective f) (hf : Submodular f) :
    Valid M f V z O (start M f V z O) := by
  refine ⟨M.empty,Subset.rfl,Subset.rfl,empty_subset _,?_⟩
  intro i _ _
  constructor
  · exact ⟨fun h => mem_filter.mpr ⟨h,owner_high f V z O ∅ hm hf i h⟩,
      fun h => (mem_filter.mp h).1⟩
  · exact ⟨fun h => ⟨h,(mem_filter.mp h).2.2.1⟩,fun h => h.1⟩

theorem valid_move (hm : MonotoneObjective f) (hf : Submodular f)
    (h : Valid M f V z O d) (hx : M.indep (insert x d.A) = true) :
    Valid M f V z O (move M f V z O d x) := by
  refine ⟨hx,sdiff_subset.trans h.owners,
    (filter_subset _ _).trans ((erase_subset _ _).trans h.exteriorSet),?_,?_⟩
  · have hb : d.B ⊆ insert x d.A ∩ exterior f V z M O :=
      h.buyers.trans (inter_subset_inter (subset_insert _ _) Subset.rfl)
    simp only [move]
    split
    next he => exact insert_subset (mem_inter.mpr ⟨mem_insert_self ..,he.1⟩) hb
    exact hb
  · intro i hn hi
    change i ∉ insert x d.A at hn
    change M.indep (insert i (insert x d.A)) = true at hi
    obtain ⟨hne,ha⟩ := not_or.mp (mt mem_insert.mpr hn)
    obtain ⟨hp,hz⟩ := h.live i ha
      (M.hereditary (insert_subset_insert _ (subset_insert _ _)) hi)
    constructor
    · have he : i ∈ active f V z O (insert x d.A) → i ∈ active f V z O d.A :=
        fun h' => active_anti f V z O d.A hm hf (subset_insert x d.A) h'
      simp only [move,mem_sdiff,lost,mem_filter,hp,hn,hi,and_true]
      tauto
    · simp only [move,mem_filter,mem_erase,hn,hi,hz,true_implies]
      have hg := diminishing f V hm hf (subset_insert x d.A) i
      grind

theorem lost_subset (h : Valid M f V z O d) :
    lost M f V z O d.A x ⊆ d.P := by
  intro i hi
  obtain ⟨hp,hn,hI⟩ := mem_filter.mp hi
  exact (h.live i (fun ha => hn (mem_insert_of_mem ha))
    (M.hereditary (insert_subset_insert _ (subset_insert _ _)) hI)).1.mpr (mem_sdiff.mp hp).1

end
end Track
end Secretary.Payments
