import Secretary.MixCoeff

/-! The minimum follows both possible nesting orders of the score
sets. Use this same table for the statistical guarantee and the
finite mixture check. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}


def scoreRate (s : Scores) : Rate := fun u a v => units mixQ (s.atProfile u a v)

def poolRate (k b t : ℕ) (i : Fin 72) : Rate := fun u a v =>
  units mixQ (poolFloor ((poolTable k b t).get i) i.val u a v)

theorem poolFloor_le (k b t : ℕ) (i : Fin 72) (u a v g m : ℕ)
    (hg : g ≤ k) (he : g+m = i.val) (hf : poolFits 24 a v g m) :
    let xy := poolCoeff k b t i.val g
    poolRate k b t i u a v * u ≤
      units mixQ xy.1 * credited u a g + units mixQ xy.2 * (min v m:ℕ) := by
  let row := (poolTable k b t).get i
  let x : Fin (k+1) := ⟨g,Nat.lt_succ_of_le hg⟩
  have hl : poolFloor row i.val u a v ≤ poolEntry row i.val u a v x :=
    fold_lower _ (List.mem_map.mpr ⟨x,List.mem_finRange x,rfl⟩)
  have he' : i.val-g = m := by omega
  have hc : g ≤ i.val := by omega
  unfold poolFits at hf
  simp only [poolEntry,x,he',ite_eq_left (And.intro hc hf),row,poolTable,Vector.get_ofFn] at hl
  have hh := (Nat.mul_le_mul_right u hl).trans (Nat.div_mul_le_self _ _)
  dsimp only [poolRate,units,credited]
  simp only [poolTable,Vector.get_ofFn]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hh) (Nat.cast_nonneg _)

theorem pool_test (k b t : ℕ) (ht : t ≤ 100) (i : Fin 72) :
    sampleTest 24 (percent t) b k i.val (poolRate k b t i) := by
  intro u a v _ g m hg he hf
  have h := poolCoeff_lower k b t g m i.val ht he
  apply le_trans (mul_le_mul_of_nonneg_left
    (poolFloor_le k b t i u a v g m hg he hf) (by positivity))
  dsimp only at h ⊢
  rw [mul_add,← mul_assoc,← mul_assoc _ (units _ _)]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_right h.1 (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right h.2 (Nat.cast_nonneg _)))
  exact le_of_eq (by ring)

theorem sampleScores_rate (k b t : ℕ) :
    scoreRate (sampleScores k b t) = sampledRate (poolRate k b t) := by
  funext u a v
  simp only [scoreRate,sampleScores,sampledRate,poolRate,units,
    ← List.sum_toFinset _ (List.nodup_finRange 72),List.toFinset_finRange,Nat.cast_sum,sum_div]

theorem sampleScores_guarantee (n k b t : ℕ) (ht : t ≤ 100) :
    Profiles.Guarantee k 24 (sampleLaw (percent t) n) (Budget.traced (sampleTree b k n))
      (scoreRate (sampleScores k b t)) := by
  rw [sampleScores_rate]
  exact sample_guarantee _ _ _ _ _ _ _ (percent_range ht) (pool_test k b t ht)

end
end Secretary.RankStop
