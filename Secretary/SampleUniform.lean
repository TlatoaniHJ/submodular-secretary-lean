import Secretary.SampleExecution

/-! Relabeling a complete list uniformly gives the secretary order.
Moving the marked labels to the front commutes with relabeling. -/
open Finset SubmodularSecretary
namespace Secretary.RankStop
noncomputable section
variable {n : ℕ} {Ω : Type} [Fintype Ω] {T G : Items n}
open GeneralEveryK
open scoped Classical
variable (b k : ℕ) (f : Objective n)

theorem list_as_perm (l : List (Fin n)) (hd : l.Nodup) (hs : l.toFinset = univ) :
    ∃ π : Equiv.Perm (Fin n), l = (List.finRange n).map π := by
  have he : l.length = n := by rw [← List.toFinset_card_of_nodup hd,hs]; simp
  let e : Fin n → Fin n := fun i => l.get (Fin.cast he.symm i)
  have hi : Function.Injective e := by
    intro i j h
    have h' := hd.get_inj_iff.mp h
    exact Fin.ext (congrArg (@Fin.val l.length) h')
  refine ⟨Equiv.ofBijective e (Finite.injective_iff_bijective.mp hi),?_⟩
  apply List.ext_getElem (by simp [he])
  intro i h₁ h₂
  rw [List.getElem_map,List.getElem_finRange]
  rfl

theorem list_uniform (l : List (Fin n)) (hd : l.Nodup) (hs : l.toFinset = univ)
    (F : List (Fin n) → ℝ) :
    (∑ e : Equiv.Perm (Fin n), uniform e * F (l.map e)) =
      ∑ e : Equiv.Perm (Fin n), uniform e * F ((List.finRange n).map e) := by
  obtain ⟨π,rfl⟩ := list_as_perm l hd hs
  apply Fintype.sum_equiv (Equiv.mulRight π)
  intro e
  rw [List.map_map]
  rfl

def markedFirst (ω : SampleSpace n) :=
  poolOrder ω.1 ω.2 ++ poolOrder (univ \ ω.1) ω.2

theorem markedFirst_eq (ω : SampleSpace n) :
    markedFirst ω = sampleOrder univ (univ \ ω.1,ω.2) := by
  have hs : univ \ (univ \ ω.1) = ω.1 := by ext; simp
  simp [markedFirst,sampleOrder,hs]

theorem markedFirst_map (ω : SampleSpace n) (e : Equiv.Perm (Fin n)) :
    markedFirst (sampleRelabel e ω) = (markedFirst ω).map e := by
  unfold markedFirst
  rw [List.map_append]
  change poolOrder (e.finsetCongr ω.1) (e * ω.2) ++
    poolOrder (univ \ e.finsetCongr ω.1) (e * ω.2) = _
  congr 1 <;> apply poolOrder_map <;> simp

theorem weight_relabel (p : ℝ) (ω : SampleSpace n) (e : Equiv.Perm (Fin n)) :
    sampleWeight p (sampleRelabel e ω) = sampleWeight p ω := by
  change sampleWeight p (ω.1.map e.toEmbedding,e * ω.2) = _
  simp only [sampleWeight,sampleMass,uniform,card_map]

theorem sample_uniform (p : ℝ) (F : ℕ → List (Fin n) → ℝ) :
    (∑ ω : SampleSpace n, sampleWeight p ω * F ω.1.card (markedFirst ω)) =
      markMean p (univ : Items n) (fun U => ∑ e : Equiv.Perm (Fin n),
        uniform e * F U.card ((List.finRange n).map e)) := by
  have he (e : Equiv.Perm (Fin n)) :
      (∑ ω : SampleSpace n, sampleWeight p ω * F ω.1.card ((markedFirst ω).map e)) =
        ∑ ω : SampleSpace n, sampleWeight p ω * F ω.1.card (markedFirst ω) := by
    apply Fintype.sum_equiv (sampleRelabel e)
    intro ω
    rw [weight_relabel,markedFirst_map]
    change _ = _ * F (ω.1.map e.toEmbedding).card _
    rw [card_map]
  rw [← sampleWeight_sum p]
  have hu (ω : SampleSpace n) := list_uniform (markedFirst ω)
    (by rw [markedFirst_eq]; exact sampleOrder_nodup _ _)
    (by rw [markedFirst_eq]; exact sampleOrder_set _ _) (F ω.1.card)
  conv_rhs =>
    arg 2
    ext ω
    rw [← hu ω,mul_sum]
  rw [sum_comm (s := univ) (t := univ)]
  simp only [mul_left_comm (sampleWeight p _) (uniform _),← mul_sum,he,← sum_mul,uniform_mass,one_mul]


end
end Secretary.RankStop
