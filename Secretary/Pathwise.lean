import Secretary.OwnerCharge
import Secretary.Charge

/-! The pathwise owner charge in the truncated-horizon proof.
The log may include tied timestamps. Only chronological order, the
time interval and independence of the purchased set are used. -/
open Finset SubmodularSecretary
namespace Secretary.Payments
open Arrival Calendar Coupling
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (V z : ℝ) (O : List (Fin n))

def charges : Log n → Items n → ℝ
  | [], _ => 0
  | (t,x) :: L, A => target M f V z O A x t + charges L (insert x A)

theorem charges_bound (hm : MonotoneObjective f) (hf : Submodular f)
    (hd : O.Nodup) (hz : 0 < z) (L : Log n) (A : Items n) (s : ℝ)
    (hs : s ∈ Set.Icc cutoff 1) (ho : L.Pairwise (fun p q => p.1 ≤ q.1))
    (ht : ∀ p ∈ L, p.1 ∈ Set.Icc s 1) (hi : M.indep (A ∪ bought L) = true) :
    charges M f V z O L A ≤ ledger f V O L A z + gamma s * reserve f V z O A := by
  induction L generalizing A s with
  | nil =>
    simpa only [charges,ledger,zero_add] using
      mul_nonneg (gamma_nonneg s hs) (reserve_nonneg f V z O A hm hf hd hz)
  | cons p L ih =>
    obtain ⟨v,x⟩ := p
    obtain ⟨hl,ho⟩ := List.pairwise_cons.mp ho
    have hv : v ∈ Set.Icc s 1 := ht _ (List.mem_cons_self ..)
    have hv' : v ∈ Set.Icc cutoff 1 := ⟨hs.1.trans hv.1,hv.2⟩
    have hI : M.indep (insert x A ∪ bought L) = true := by
      simpa [bought,insert_union,union_insert] using hi
    have hstep := step_charge M f V z O A x v hm hf hz hv' (M.hereditary subset_union_left hI)
    have htail := ih (insert x A) v hv' ho (fun q hq =>
      ⟨hl q hq,(ht q (List.mem_cons_of_mem _ hq)).2⟩) hI
    have hprice := mul_le_mul_of_nonneg_right (gamma_anti hs hv' hv.1)
      (reserve_nonneg f V z O A hm hf hd hz)
    rw [charges,ledger]
    linarith only [hstep,htail,hprice]

theorem pathwise (hm : MonotoneObjective f) (hf : Submodular f)
    (hd : O.Nodup) (hz : 0 < z) (L : Log n)
    (ho : L.Pairwise (fun p q => p.1 ≤ q.1))
    (ht : ∀ p ∈ L, p.1 ∈ Set.Icc cutoff 1) (hi : M.indep (bought L) = true) :
    charges M f V z O L ∅ ≤ ledger f V O L ∅ z := by
  simpa only [reserve_empty f V z O hm hf hd hz,mul_zero,add_zero] using
    charges_bound M f V z O hm hf hd hz L ∅ cutoff ⟨le_rfl,cutoff_bounds.2⟩ ho ht
      (by rwa [empty_union])

theorem times_sublist (P : ℝ → Items n) (l : List ℝ) (A : Items n) (u : Marks n l) :
    ((run M f P l A u).map Prod.fst).Sublist l := by
  induction l generalizing A with
  | nil => exact List.Sublist.refl _
  | cons t l ih =>
    obtain ⟨i,u⟩ := u
    rw [run]
    cases ring (roster M f A (P t)) i with
    | none => exact (ih A u).cons _
    | some j => exact (ih (insert j A) u).cons_cons _

theorem clock_pathwise (hm : MonotoneObjective f) (hf : Submodular f)
    (hd : O.Nodup) (hz : 0 < z) (l : List ℝ) (ho : l.Pairwise (· ≤ ·))
    (ht : ∀ a ∈ l, a ∈ Set.Icc cutoff 1) (b : Fin n → ℝ) (u : Marks n l) :
    let L := run M f (visible b) l ∅ u
    charges M f V z O L ∅ ≤ ledger f V O L ∅ z := by
  have hs := times_sublist M f (visible b) l ∅ u
  apply pathwise M f V z O hm hf hd hz
  · exact List.pairwise_map.mp (ho.sublist hs)
  · exact fun p hp => ht p.1 (hs.subset (List.mem_map.mpr ⟨p,hp,rfl⟩))
  · simpa only [empty_union] using feasible M f (visible b) l ∅ ho (visible_mono b)
      (fun _ _ => empty_subset _) M.empty u

end
end Secretary.Payments
