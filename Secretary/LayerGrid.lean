import Secretary.TableAggregate
import Secretary.RowBound
import Secretary.PartitionSchedule

/-! A row is a part of a public partition. Each label has one table for every
target layer. Only tables pointing forward can have positive source weight. -/
open Finset SubmodularSecretary
namespace Secretary.Partition
open _root_.Secretary.Partition.Dyadic
noncomputable section

structure Grid (m k n : ℕ) where
  r : Fin m → ℕ
  pos : ∀ i, 0 < r i
  first : Fin k
  label : (Σ i, Fin (r i) × Fin k) ≃ Fin n

namespace Grid
variable {m k n T : ℕ} (G : Grid m k n)

def item (i : Fin m) (v : Fin (G.r i)) : Fin k ↪ Fin n where
  toFun a := G.label ⟨i,v,a⟩
  inj' := by
    intro a b h
    simpa using G.label.injective h

theorem item_eq (i : Fin m) (v : Fin (G.r i)) (a : Fin k) :
    G.item i v a = G.label ⟨i,v,a⟩ := rfl

def part (a : Fin n) := G.label ⟨(G.label.symm a).1,(G.label.symm a).2.1,G.first⟩

@[simp] theorem part_item (i : Fin m) (v : Fin (G.r i)) (a : Fin k) :
    G.part (G.item i v a) = G.item i v G.first := by
  rw [item_eq,item_eq,part,Equiv.symm_apply_apply]

abbrev Index := Σ i, Fin m × Fin (G.r i) × Fin k
abbrev Target (z : G.Index) := Fin (G.r z.2.1)
abbrev Tables (T : ℕ) := Table.Draw G.Target T

def draw (z : G.Index) : Prior (G.Target z) :=
  haveI : Nonempty (G.Target z) := ⟨⟨0,G.pos _⟩⟩
  Prior.uniform _

def source (z : G.Index) := G.item z.1 z.2.2.1 z.2.2.2

def exposed (y : G.Tables T) (j : Fin m) : Finset (Fin (G.r j)) :=
  (Iio j).biUnion fun i => univ.biUnion fun v : Fin (G.r i) =>
    univ.biUnion fun a : Fin k => univ.image (y ⟨i,j,v,a⟩)

theorem hit (y : G.Tables T) (z : G.Index) (h : z.1 < z.2.1) (q : Fin T) :
    y z q ∈ G.exposed y z.2.1 := by
  exact mem_biUnion.mpr ⟨z.1,mem_Iio.mpr h,mem_biUnion.mpr ⟨z.2.2.1,mem_univ _,
    mem_biUnion.mpr ⟨z.2.2.2,mem_univ _,mem_image_of_mem _ (mem_univ q)⟩⟩⟩

theorem exposed_card (y : G.Tables T) (j : Fin m) :
    (G.exposed y j).card ≤ (∑ i ∈ Iio j, G.r i) * (k*T) := by
  rw [sum_mul]
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro i _
  apply card_biUnion_le.trans
  refine le_trans (b := ∑ _ : Fin (G.r i), k*T) ?_ (by simp)
  apply sum_le_sum
  intro v _
  apply card_biUnion_le.trans
  refine le_trans (b := ∑ _ : Fin k, T) ?_ (by simp)
  apply sum_le_sum
  intro a _
  exact card_image_le.trans_eq (by simp)


/-- Retain the designated label of each row outside the specified omissions. -/
def plan (p : ∀ i, Fin (G.r i) → Fin k) (H : ∀ i, Finset (Fin (G.r i))) : Items n :=
  univ.filter fun a =>
    let z := G.label.symm a
    z.2.1 ∉ H z.1 ∧ z.2.2 = p z.1 z.2.1

@[simp] theorem mem_plan (p : ∀ i, Fin (G.r i) → Fin k) (H : ∀ i, Finset (Fin (G.r i)))
    (i : Fin m) (v : Fin (G.r i)) (a : Fin k) :
    G.item i v a ∈ G.plan p H ↔ v ∉ H i ∧ a = p i v := by
  rw [item_eq,plan,mem_filter]
  simp only [mem_univ,true_and]
  rw [Equiv.symm_apply_apply]

theorem plan_legal (p : ∀ i, Fin (G.r i) → Fin k) (H : ∀ i, Finset (Fin (G.r i))) :
    Feasible G.part (G.plan p H) := by
  have hp (a : Fin n) (h : a ∈ G.plan p H) :
      a = G.label ⟨(G.label.symm (G.part a)).1,(G.label.symm (G.part a)).2.1,
        p (G.label.symm (G.part a)).1 (G.label.symm (G.part a)).2.1⟩ := by
    obtain ⟨⟨i,v,b⟩,rfl⟩ := G.label.surjective a
    have hb := (G.mem_plan p H i v b).mp h
    rw [part,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact congrArg (fun a => G.label ⟨i,v,a⟩) hb.2
  intro a ha b hb he
  exact (hp a ha).trans (by rw [he]; exact (hp b hb).symm)

theorem plan_sub (p : ∀ i, Fin (G.r i) → Fin k) (H : ∀ i, Finset (Fin (G.r i))) :
    G.plan p H ⊆ G.plan p (fun _ => ∅) := by
  intro a ha
  obtain ⟨⟨i,v,b⟩,rfl⟩ := G.label.surjective a
  exact (G.mem_plan _ _ i v b).mpr ⟨notMem_empty _,((G.mem_plan _ _ i v b).mp ha).2⟩

end Grid
end
end Secretary.Partition
