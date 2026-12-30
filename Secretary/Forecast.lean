import Mathlib.Data.Finset.Interval
import Secretary.MatroidModel

/-! A common minimization for the envelopes in mg:lem:envelope. Require A,
allow elements up to B, and charge for each missing member of J. -/
open Finset SubmodularSecretary
namespace Secretary.General.Forecast
noncomputable section
variable {n : ℕ} {f : Objective n} {d : Fin n → ℝ} {A B C D J K U : Items n} {i : Fin n}

def loss (d : Fin n → ℝ) (J X : Items n) := ∑ a ∈ J \ X, d a

def value (f : Objective n) (d : Fin n → ℝ) (A B J : Items n) :=
  sInf (Set.range (fun X : ↥(Icc A B) => f X + loss d J X))

theorem realize (f : Objective n) (d : Fin n → ℝ) (h : A ⊆ B) (J : Items n) :
    ∃ X, A ⊆ X ∧ X ⊆ B ∧ value f d A B J = f X + loss d J X := by
  let g := fun X => f X + loss d J X
  obtain ⟨X,hX,hg⟩ := (Icc A B).exists_min_image g ⟨A,mem_Icc.mpr ⟨Subset.rfl,h⟩⟩
  refine ⟨X,(mem_Icc.mp hX).1,(mem_Icc.mp hX).2,?_⟩
  exact le_antisymm (csInf_le (Set.finite_range _).bddBelow ⟨⟨X,hX⟩,rfl⟩)
    (le_csInf ⟨_,⟨X,hX⟩,rfl⟩ (by rintro _ ⟨Z,rfl⟩; exact hg _ Z.2))

theorem test (f : Objective n) (d : Fin n → ℝ) (J : Items n)
    {X : Items n} (ha : A ⊆ X) (hb : X ⊆ B) :
    value f d A B J ≤ f X + loss d J X :=
  csInf_le (Set.finite_range _).bddBelow ⟨⟨X,mem_Icc.mpr ⟨ha,hb⟩⟩,rfl⟩

theorem loss_mono (hd : ∀ a, 0 ≤ d a) (h : J \ A ⊆ K \ B) :
    loss d J A ≤ loss d K B :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => hd _)

theorem loss_lattice (hd : ∀ a, 0 ≤ d a) (J K X Y : Items n) :
    loss d (J ∪ K) (X ∪ Y) + loss d (J ∩ K) (X ∩ Y) ≤ loss d J X + loss d K Y := by
  have he (S T : Items n) : loss d S T = ∑ a, if a ∈ S \ T then d a else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]; rfl
  simp only [he,← sum_add_distrib]
  apply sum_le_sum
  intro a _
  have hn := hd a
  by_cases h₁ : a ∈ J <;> by_cases h₂ : a ∈ K <;> by_cases h₃ : a ∈ X <;>
    by_cases h₄ : a ∈ Y <;> simp [h₁,h₂,h₃,h₄,hn]

theorem lattice (hs : Submodular f) (hd : ∀ a, 0 ≤ d a)
    (ha : A ⊆ B) (hc : C ⊆ D) (J K : Items n) :
    value f d (A ∪ C) (B ∪ D) (J ∪ K) + value f d (A ∩ C) (B ∩ D) (J ∩ K) ≤
      value f d A B J + value f d C D K := by
  obtain ⟨X,hX,hX',hx⟩ := realize f d ha J
  obtain ⟨Y,hY,hY',hy⟩ := realize f d hc K
  have hu := test f d (J ∪ K) (union_subset_union hX hY) (union_subset_union hX' hY')
  have hi := test f d (J ∩ K) (inter_subset_inter hX hY) (inter_subset_inter hX' hY')
  rw [hx,hy]
  linarith only [hu,hi,hs X Y,loss_lattice hd J K X Y]

def capped (f : Objective n) (d : Fin n → ℝ) (U A J : Items n) :=
  value f d A (A ∪ U) J

def free (f : Objective n) (U A : Items n) := capped f 0 U A ∅

def sample (f : Objective n) (d : Fin n → ℝ) (Q : Items n) :=
  value f d ∅ Q Q

theorem sample_submodular (hs : Submodular f) (hd : ∀ a, 0 ≤ d a) :
    Submodular (sample f d) := by
  intro J K
  simpa [sample] using lattice hs hd (empty_subset J) (empty_subset K) J K

theorem capped_lattice (hs : Submodular f) (hd : ∀ a, 0 ≤ d a) (U A C J K : Items n) :
    capped f d U (A ∪ C) (J ∪ K) + capped f d U (A ∩ C) (J ∩ K) ≤
      capped f d U A J + capped f d U C K := by
  have h := lattice hs hd (subset_union_left (s₁ := A) (s₂ := U))
    (subset_union_left (s₁ := C) (s₂ := U)) J K
  have hu : A ∪ U ∪ (C ∪ U) = A ∪ C ∪ U := by ext; simp; tauto
  have hi : (A ∪ U) ∩ (C ∪ U) = A ∩ C ∪ U := by ext; simp; tauto
  rw [hu,hi] at h
  exact h

theorem capped_min (f : Objective n) (d : Fin n → ℝ) (U A J : Items n) :
    ∃ X, A ⊆ X ∧ X ⊆ A ∪ U ∧ capped f d U A J = f X + loss d J X :=
  realize f d subset_union_left J

theorem capped_nonneg (hf : Nonnegative f) (hd : ∀ a, 0 ≤ d a) (U A J : Items n) :
    0 ≤ capped f d U A J := by
  obtain ⟨X,_,_,he⟩ := capped_min f d U A J
  rw [he]
  exact add_nonneg (hf _) (sum_nonneg fun _ _ => hd _)

theorem capped_mono (hd : ∀ a, 0 ≤ d a) (f : Objective n) (U A : Items n) (h : J ⊆ K) :
    capped f d U A J ≤ capped f d U A K := by
  obtain ⟨X,hX,hx,he⟩ := capped_min f d U A K
  rw [he]
  exact (test f d J hX hx).trans
    (add_le_add_right (loss_mono hd (sdiff_subset_sdiff h Subset.rfl)) _)

theorem capped_submodular (hs : Submodular f) (hd : ∀ a, 0 ≤ d a) (U A : Items n) :
    Submodular (capped f d U A) := by
  intro J K
  simpa using capped_lattice hs hd U A A J K

theorem free_submodular (hs : Submodular f) (U : Items n) :
    Submodular (free f U) := by
  intro A C
  simpa [free] using capped_lattice hs (d := 0) (fun _ => le_rfl) U A C ∅ ∅

theorem empty_free (f : Objective n) (d : Fin n → ℝ) (U A : Items n) :
    capped f d U A ∅ = free f U A := by
  simp [free,capped,value,loss]

theorem empty_le (f : Objective n) (d : Fin n → ℝ) (U A : Items n) :
    capped f d U A ∅ ≤ f A := by
  simpa [capped,loss] using test f d ∅ (Subset.rfl : A ⊆ A) (subset_union_left (s₂ := U))

def pin (f : Objective n) (d : Fin n → ℝ) (U A : Items n) (i : Fin n) (J : Items n) :=
  capped f d U (insert i A) J - capped f d U A J

theorem pin_antitone (hs : Submodular f) (hd : ∀ a, 0 ≤ d a) (U A : Items n) (i : Fin n) :
    Antitone (pin f d U A i) := by
  intro J K h
  have hh := capped_lattice hs hd U (insert i A) A J K
  have h' : J ⊆ K := h
  rw [union_eq_left.mpr (subset_insert _ _),inter_eq_right.mpr (subset_insert _ _),
    union_eq_right.mpr h',inter_eq_left.mpr h'] at hh
  unfold pin
  linarith

theorem pin_nonneg (f : Objective n) (d : Fin n → ℝ) (A J : Items n) (hi : i ∈ U) :
    0 ≤ pin f d U A i J := by
  obtain ⟨X,hX,hx,he⟩ := capped_min f d U (insert i A) J
  rw [pin,sub_nonneg,he]
  rw [insert_union,insert_eq_of_mem (mem_union_right A hi)] at hx
  exact test f d J ((subset_insert _ _).trans hX) hx

theorem free_mono (f : Objective n) (A : Items n) (hi : i ∈ U) :
    free f U A ≤ free f U (insert i A) :=
  sub_nonneg.mp (pin_nonneg f 0 A ∅ hi)

def gain (f : Objective n) (A : Items n) (i : Fin n) := max 0 (f (insert i A) - f A)

theorem gain_le (hs : Submodular f) (h : A ⊆ B) (i : Fin n) :
    f (insert i B) - f B ≤ gain f A i := by
  by_cases hi : i ∈ B
  · rw [insert_eq_of_mem hi,sub_self]
    exact le_max_left _ _
  have hh := hs (insert i A) B
  have he : insert i A ∩ B = A := by ext; simp; grind
  rw [insert_union,union_eq_right.mpr h,he] at hh
  exact le_trans (by linarith : f (insert i B) - f B ≤ f (insert i A) - f A) (le_max_right _ _)

theorem pin_le (hs : Submodular f) (hd : ∀ a, 0 ≤ d a) (U A J : Items n) (i : Fin n) :
    pin f d U A i J ≤ gain f A i := by
  obtain ⟨X,hX,hx,he⟩ := capped_min f d U A J
  have hy : insert i X ⊆ insert i A ∪ U := by
    rw [insert_union]
    exact insert_subset_insert i hx
  have ht := test f d J (insert_subset_insert i hX) hy
  have hl : loss d J (insert i X) ≤ loss d J X :=
    loss_mono hd (sdiff_subset_sdiff Subset.rfl (subset_insert _ _))
  unfold pin capped at *
  linarith only [he,ht,hl,gain_le hs hX i]

theorem loss_insert (d : Fin n → ℝ) (X : Items n) (hi : i ∉ J) :
    loss d (insert i J) X = loss d J X + if i ∈ X then 0 else d i := by
  unfold loss
  by_cases hx : i ∈ X
  · rw [show insert i J \ X = J \ X by ext; simp; grind,ite_eq_left hx,add_zero]
  · rw [show insert i J \ X = insert i (J \ X) by ext; simp; grind,
      sum_insert (by simp [hi]),ite_eq_right hx,add_comm]

theorem capped_step (f : Objective n) (hd : ∀ a, 0 ≤ d a)
    (A : Items n) (hu : i ∈ U) (hi : i ∉ J) :
    capped f d U A (insert i J) = capped f d U A J + min (d i) (pin f d U A i J) := by
  rw [pin,← min_add_add_left,add_sub_cancel]
  have e : insert i A ∪ U = A ∪ U := by
    rw [insert_union,insert_eq_of_mem (mem_union_right _ hu)]
  unfold capped
  rw [e]
  apply le_antisymm
  · apply le_min
    · obtain ⟨X,hX,hx,he⟩ := realize f d (show A ⊆ A ∪ U from subset_union_left) J
      apply le_trans (test f d (insert i J) hX hx)
      rw [loss_insert d X hi,he,add_assoc]
      apply add_le_add_right
      apply add_le_add_right
      split
      · exact hd _
      · exact le_rfl
    · have ha : insert i A ⊆ A ∪ U := insert_subset (mem_union_right _ hu) subset_union_left
      obtain ⟨X,hX,hx,he⟩ := realize f d ha J
      apply le_trans (test f d (insert i J) ((subset_insert _ _).trans hX) hx)
      rw [loss_insert d X hi,ite_eq_left (hX (mem_insert_self _ _)),add_zero,he]
  obtain ⟨X,hX,hx,he⟩ := realize f d (show A ⊆ A ∪ U from subset_union_left) (insert i J)
  rw [he,loss_insert d X hi]
  by_cases h : i ∈ X
  · rw [ite_eq_left h,add_zero]
    exact min_le_of_right_le (test f d J (insert_subset h hX) hx)
  · rw [ite_eq_right h,← add_assoc]
    exact min_le_of_left_le (add_le_add_left (test f d J hX hx) _)

theorem capped_marginal (hs : Submodular f) (hd : ∀ a, 0 ≤ d a)
    (A : Items n) (hu : i ∈ U) (hi : i ∉ J) :
    capped f d U A (insert i J) - capped f d U A J ≤ min (d i) (gain f A i) := by
  rw [capped_step f hd A hu hi,add_sub_cancel_left]
  exact min_le_min_left _ (pin_le hs hd _ _ _ _)

end
end Secretary.General.Forecast
