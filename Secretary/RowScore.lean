import Secretary.RowRank

/-! Against any fractional plan there is a set of levels on which even exact observations of the numerical weights give at most the rank envelope plus a chosen slack. -/
open Finset SubmodularSecretary SubmodularSecretary.MonotoneSettled
namespace Secretary.Partition.Row
noncomputable section
variable {n : ℕ}

abbrev Levels (n : ℕ) := {T : Finset ℕ // T.card = n+1}

def weights (B : ℝ) (T : Levels n) (σ : Equiv.Perm (Fin (n+1))) :=
  partialWeights B T.val (Equiv.refl (Fin (n+1))) σ

def topIndex (σ : Equiv.Perm (Fin (n+1))) := σ.symm (Fin.last n)

def score (B : ℝ) (T : Levels n) (X : Plan (n+1)) : ℝ :=
  finiteAverage fun σ => X (weights B T σ) (topIndex σ)

theorem homogenize {X : Plan n} (hx : X ∈ plans n) (B ε : ℝ) (he : 0 < ε) :
    ∃ (H : Set ℕ) (U : ℕ → Finset ℕ), (∀ t, (↑(U t) : Set ℕ) ⊆ H ∧ (U t).card = t) ∧
      Homogeneous X B ε H U (Equiv.refl _) := by
  let F := fun t T (σ : Equiv.Perm (Fin t)) => partialEntry X B T (Equiv.refl _) σ
  have hF : ∀ t T σ, 0 ≤ F t T σ ∧ F t T σ ≤ 1 := by
    intro t T σ
    unfold F partialEntry
    split
    · exact ⟨hx.1.1 _ _,hx.1.2 _ _⟩
    · exact ⟨le_rfl,zero_le_one⟩
  obtain ⟨H,_,hi,hh⟩ := simultaneous_approximate_ramsey (range (n+1))
    id (fun t => Equiv.Perm (Fin t)) F hF ε he Set.univ Set.infinite_univ
  choose U hu hc using (fun t : ℕ => hi.exists_subset_card_eq t)
  refine ⟨H,U,fun t => ⟨hu t,hc t⟩,?_⟩
  intro t ht T hT hcard σ
  exact hh t (by simp; omega) _ T (hu t) hT (hc t) hcard σ

theorem score_bound {X : Plan (n+1)} (hx : X ∈ plans (n+1)) (B ε : ℝ) (he : 0 < ε) :
    ∃ T : Levels n, score B T X ≤ secretaryEnvelope (n+1) + 2*ε := by
  obtain ⟨H,U,hu,hh⟩ := homogenize hx B ε he
  let π := Equiv.refl (Fin (n+1))
  let q := recordStop X B ε U π
  have hc : ∀ t, t ≤ n+1 → ∀ c, cumulativeStop q t c ≤ 1 := by
    intro t ht c
    exact (cumulative_le hx B ε H U π hh t ht (U t) (hu t).1 (hu t).2 c).trans (cap hx _ _ _)
  have hr : ∀ t, t+1 ≤ n+1 → ∀ c r, r ≠ Fin.last t → q (t+1) (c,r) = 0 :=
    fun _ _ _ _ h => by simp [q,recordStop,h]
  have ha := record_process_bound (n+1) (by omega) q
    (fun t _ c => recordStop_nonneg X B ε U π t c) hc hr
  let T : Levels n := ⟨U (n+1),(hu _).2⟩
  let G := fun σ => X (weights B T σ) (topIndex σ)
  have h (c : RankCode (n+1)) :
      G (codePermutation (n+1) c) ≤ lastRecordPayoff q (n+1) c + 2*ε := by
    exact maximum_bound hx B ε H U π hh (n+1) le_rfl T.val (hu _).1 T.property
      c (topIndex (codePermutation (n+1) c)) (by
        intro i
        rw [topIndex,Equiv.apply_symm_apply]
        exact Fin.le_last _)
  refine ⟨T,?_⟩
  have hb := codeAverage_mono (n+1) h
  rw [codeAverage_eq_permutationAverage _ G,codeAverage_add,codeAverage_const] at hb
  exact hb.trans (by linarith)

end
end Secretary.Partition.Row
