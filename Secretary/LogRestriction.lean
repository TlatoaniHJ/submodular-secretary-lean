import Secretary.LogEquation

/-! When a birth is inserted, the same log may be tested on both calendars if it remains compatible and has not purchased the inserted label. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (b : Fin n → ℝ)

variable (d : Fin n → ℝ) (e : Fin n)

def Common (φ : Log n → ℝ) : Prop :=
  ∀ L, φ L ≠ 0 → compatible M f d ∅ L ∧ e ∉ bought L

theorem compat_last (L : Log n) (A : Items n) (s : ℝ) (i : Fin n) :
    compatible M f d A (L ++ [(s,i)]) ↔
      compatible M f d A L ∧ i ∈ roster M f (A ∪ bought L) (visible d s) := by
  induction L generalizing A with
  | nil => simp [compatible,bought,roster]
  | cons p L ih =>
    obtain ⟨v,j⟩ := p
    simp only [List.cons_append,compatible,ih,and_assoc]
    simp only [bought,List.map_cons,List.toFinset_cons,union_insert,insert_union]

variable {φ : Log n → ℝ}

theorem common_last (h : Common M f d e φ) {L : Log n} {s : ℝ} {i : Fin n}
    (hl : φ (L ++ [(s,i)]) ≠ 0) :
    (compatible M f d ∅ L ∧ e ∉ bought L) ∧
      i ∈ roster M f (bought L) (visible d s) ∧ i ≠ e := by
  obtain ⟨hc,he⟩ := h _ hl
  rw [compat_last,empty_union] at hc
  simp only [bought,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,
    List.toFinset_cons,List.toFinset_nil,mem_union,mem_insert,notMem_empty,or_false,not_or] at he
  exact ⟨⟨hc.1,he.1⟩,hc.2,Ne.symm he.2⟩

theorem common_drift (h : Common M f d e φ) (s : ℝ) :
    Common M f d e (drift M f d φ s) := by
  intro L hn
  by_contra bad
  have hz : φ L = 0 := by by_contra nh; exact bad (h L nh)
  apply hn
  apply sum_eq_zero
  intro i _
  have hu : φ (L ++ [(s,i)]) = 0 := by
    by_contra nh
    exact bad (common_last M f d e h nh).1
  rw [hu,hz,sub_self]

def gap (M : Constraint n) (b d : Fin n → ℝ) (s : ℝ) : ℝ :=
  (M.rank (visible d s) : ℝ) - (M.rank (visible b s) : ℝ)

theorem drift_restrict (h : Common M f d e φ) (s : ℝ)
    (hub : visible b s ⊆ visible d s) (hdu : visible d s ⊆ insert e (visible b s))
    (L : Log n) (ha : bought L ⊆ visible b s) (hi : M.indep (bought L) = true) :
    drift M f b φ s L = drift M f d φ s L + gap M b d s * φ L := by
  let A := bought L
  let v := fun i => f (insert i A)
  let D := roster M f A (visible d s)
  let U := roster M f A (visible b s)
  have hD := nominee_basis M univ A (visible d s) v (ha.trans hub) (subset_univ _) hi
  have hU := nominee_basis M univ A (visible b s) v ha (subset_univ _) hi
  have both (i : Fin n) (hn : φ (L ++ [(s,i)]) ≠ 0) : i ∈ U ∧ i ∈ D := by
    obtain ⟨_,hd,hne⟩ := common_last M f d e h hn
    have hb := (mem_insert.mp (hdu (mem_sdiff.mp (hD.1 hd)).1)).resolve_left hne
    exact ⟨nominees_restrict M univ A v ha hub (subset_univ _) hi
      (mem_inter.mpr ⟨hd,hb⟩),hd⟩
  have eq : (∑ i ∈ U, φ (L ++ [(s,i)])) = ∑ i ∈ D, φ (L ++ [(s,i)]) := by
    apply sum_congr_of_eq_on_inter
    · intro i _ hn
      by_contra hh
      exact hn (both i hh).2
    · intro i _ hn
      by_contra hh
      exact hn (both i hh).1
    · intros; rfl
  have h₁ : (U.card : ℝ) = (M.rank (visible b s) : ℝ) - A.card := by
    rw [show U.card = _ from hU.2.2,Nat.cast_sub (M.rank_lower _ _ hi ha)]
  have h₂ : (D.card : ℝ) = (M.rank (visible d s) : ℝ) - A.card := by
    rw [show D.card = _ from hD.2.2,Nat.cast_sub (M.rank_lower _ _ hi (ha.trans hub))]
  change (∑ i ∈ U, (φ (L ++ [(s,i)]) - φ L)) =
    (∑ i ∈ D, (φ (L ++ [(s,i)]) - φ L)) + gap M b d s * φ L
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,eq,h₁,h₂,gap]
  ring

end
end Secretary.Master.History
