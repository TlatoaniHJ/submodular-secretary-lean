import Secretary.PoolOrder
import Secretary.Label

/-! Under the sample threshold, the relevant pool is ordered with
unsampled labels first. The second block completes an ordering
of the pool even when the policy considers only its first few slots. -/
open Finset SubmodularSecretary
namespace Secretary.RankStop
noncomputable section
variable {n : ℕ} {Ω : Type} [Fintype Ω] {T G : Items n}

abbrev SampleSpace (n : ℕ) := Items n × Equiv.Perm (Fin n)

def poolOrder (T : Items n) (π : Equiv.Perm (Fin n)) :=
  ((List.finRange n).map π).filter fun i => decide (i ∈ T)

def sampleOrder (T : Items n) (ω : SampleSpace n) :=
  poolOrder (T \ ω.1) ω.2 ++ poolOrder (T ∩ ω.1) ω.2

theorem poolOrder_mem (T : Items n) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    i ∈ poolOrder T π ↔ i ∈ T := by
  simp [poolOrder,π.surjective i]

theorem poolOrder_nodup (T : Items n) (π : Equiv.Perm (Fin n)) :
    (poolOrder T π).Nodup :=
  List.Nodup.filter _ ((List.nodup_finRange n).map π.injective)

theorem poolOrder_size (T : Items n) (π : Equiv.Perm (Fin n)) :
    (poolOrder T π).length = T.card := by
  rw [← List.toFinset_card_of_nodup (poolOrder_nodup T π)]
  congr 1
  ext i
  simp [poolOrder_mem]

theorem sampleOrder_nodup (T : Items n) (ω : SampleSpace n) :
    (sampleOrder T ω).Nodup := by
  refine List.nodup_append.mpr ⟨poolOrder_nodup _ _,poolOrder_nodup _ _,?_⟩
  intro a ha b hb he
  subst b
  exact (mem_sdiff.mp ((poolOrder_mem _ _ _).mp ha)).2
    (mem_inter.mp ((poolOrder_mem _ _ _).mp hb)).2

theorem sampleOrder_set (T : Items n) (ω : SampleSpace n) :
    (sampleOrder T ω).toFinset = T := by
  ext i
  simp only [List.mem_toFinset,sampleOrder,List.mem_append,poolOrder_mem,mem_inter,mem_sdiff]
  tauto

theorem poolOrder_map (π e : Equiv.Perm (Fin n)) (S : Items n)
    (he : ∀ i, e i ∈ S ↔ i ∈ T) :
    poolOrder S (e * π) = (poolOrder T π).map e := by
  unfold poolOrder
  rw [show List.map (⇑(e * π)) (List.finRange n) =
      ((List.finRange n).map π).map e by rw [List.map_map]; rfl,List.filter_map]
  simp only [Function.comp_def,he]

def sampleRelabel (e : Equiv.Perm (Fin n)) : Equiv.Perm (SampleSpace n) :=
  Equiv.prodCongr e.finsetCongr (Equiv.mulLeft e)

theorem sampleOrder_map (e : Equiv.Perm (Fin n)) (he : ∀ i, e i ∈ T ↔ i ∈ T)
    (ω : SampleSpace n) :
    sampleOrder T (sampleRelabel e ω) = (sampleOrder T ω).map e := by
  unfold sampleOrder
  rw [List.map_append]
  change poolOrder (T \ e.finsetCongr ω.1) (e * ω.2) ++
    poolOrder (T ∩ e.finsetCongr ω.1) (e * ω.2) = _
  congr 1 <;> apply poolOrder_map <;>
    simp [he,Equiv.finsetCongr_apply]

theorem sampleOrder_take (T : Items n) (ω : SampleSpace n) (k : ℕ) :
    (sampleOrder T ω).take (min k (T \ ω.1).card) =
      (poolOrder (T \ ω.1) ω.2).take k := by
  unfold sampleOrder
  rw [List.take_append_of_le_length (by rw [poolOrder_size]; exact min_le_right _ _)]
  rcases le_total k (T \ ω.1).card with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h, List.take_of_length_le (poolOrder_size _ _).le,
      List.take_of_length_le ((poolOrder_size _ _).le.trans h)]


end
end Secretary.RankStop
