import Secretary.MasterScore

/-! The high purchases and residual rank only depend on the sequence
of visible sets, even though the full log stores real timestamps. -/
open Finset SubmodularSecretary
namespace Secretary.Master
open Calendar Payments Coupling Residual
noncomputable section
variable {n m : ℕ} (M : Constraint n) (f : Objective n) (X : Items n) (V z s : ℝ)

theorem high_subset {L D : Log n} (he : L.map Prod.snd = D.map Prod.snd) :
    highBuys X f V z L ⊆ highBuys X f V z D := by
  classical
  intro i hi
  obtain ⟨hx,w,t,ys,rfl,hz⟩ := mem_filter.mp hi
  rw [List.map_append,List.map_cons] at he
  obtain ⟨v,l,rfl,hv,hl⟩ := List.map_eq_append_iff.mp he.symm
  obtain ⟨⟨r,j⟩,q,rfl,hj,_⟩ := List.map_eq_cons_iff.mp hl
  change j = i at hj
  subst j
  exact mem_filter.mpr ⟨hx,v,r,q,rfl,by simpa only [bought,hv] using hz⟩

theorem high_eq {L D : Log n} (he : L.map Prod.snd = D.map Prod.snd) :
    highBuys X f V z L = highBuys X f V z D :=
  Subset.antisymm (high_subset f X V z he) (high_subset f X V z he.symm)

theorem same_labels (a d : Fin m → ℝ) (b c : Fin n → ℝ)
    (h : ∀ i, visible b (a i) = visible c (d i)) (I : List (Fin m)) :
    ∃ e : Marks n (I.map a) ≃ Marks n (I.map d), ∀ u A,
      (run M f (visible b) (I.map a) A u).map Prod.snd =
        (run M f (visible c) (I.map d) A (e u)).map Prod.snd := by
  induction I with
  | nil => exact ⟨Equiv.refl _,fun _ _ => rfl⟩
  | cons i I ih =>
    obtain ⟨e,he⟩ := ih
    refine ⟨Equiv.prodCongr (Equiv.refl (Fin n)) e,?_⟩
    rintro ⟨j,u⟩ A
    change (run M f (visible b) (a i :: I.map a) A (j,u)).map Prod.snd =
      (run M f (visible c) (d i :: I.map d) A (j,e u)).map Prod.snd
    rw [run,run,h i]
    cases ring (roster M f A (visible c (d i))) j <;> simp only [List.map_cons,he]

theorem score_congr (t : ℝ) (a d : Fin m → ℝ) (b c : Fin n → ℝ)
    (hs : visible b s = visible c t)
    (h : ∀ i, visible b (a i) = visible c (d i)) (I : List (Fin m)) :
    score M f X V z s (I.map a) b = score M f X V z t (I.map d) c := by
  obtain ⟨e,he⟩ := same_labels M f a d b c h I
  unfold score
  rw [Fintype.card_congr e,← Equiv.sum_comp e (total M f X V z c t (I.map d))]
  congr 1
  apply sum_congr rfl
  intro u _
  simp only [total,high_eq f X V z (he u ∅),bought,he u ∅,hs]

end
end Secretary.Master
