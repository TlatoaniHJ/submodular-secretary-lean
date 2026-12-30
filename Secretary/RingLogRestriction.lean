import Secretary.RingSharedLog

/-! The change of exit rate between two adjacent calendars is the
change of visible rank times the common clock speed. The two purchase
sets in the history need not coincide with each other. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open SubmodularSecretary
open scoped Classical ENNReal
variable {n : ℕ}
open Finset
variable (M : Constraint n) (f : Objective n)

variable (b d : RaceRow n) (e : Fin n) {φ : Calendar.Log n → ℝ}

def ExtendsBirth (b d : RaceRow n) (e : Fin n) (t : ℝ) :=
  ∀ s ≤ t, General.visible Finset.univ b s ⊆ General.visible Finset.univ d s ∧
    General.visible Finset.univ d s ⊆ insert e (General.visible Finset.univ b s)

def extraIntensity (s : ℝ) :=
  rankIntensity M Finset.univ d s - rankIntensity M Finset.univ b s

theorem logDrift_sum (s : ℝ) (l : Calendar.Log n)
    (ha : (closeLog f (∅,∅) l).1 ⊆ General.visible Finset.univ b s)
    (hi : M.indep (closeLog f (∅,∅) l).1 = true) (φ : Calendar.Log n → ℝ) :
    let q := closeLog f (∅,∅) l
    let S := General.visible Finset.univ b s
    let U := ((Arrival.nominees q.1 S (fun j => f (insert j q.2))).run M Finset.univ).1
    logDrift M f b φ s l = speed s * ((∑ i ∈ U, φ (l ++ [(s,i)])) -
      ((M.rank S : ℝ) - q.1.card) * φ l) := by
  let q := closeLog f (∅,∅) l
  let S := General.visible Finset.univ b s
  let v := fun i => f (insert i q.2)
  let U := ((Arrival.nominees q.1 S v).run M Finset.univ).1
  have he : choices M f S q = U := by
    rw [choices,Arrival.nominees_ext M ha Finset.Subset.rfl (v:=v) (fun _ _ => rfl)]
  have hc : (U.card : ℝ) = (M.rank S : ℝ) - q.1.card := by
    have hh : U.card = M.rank S - q.1.card :=
      (Arrival.nominee_basis M Finset.univ q.1 S v ha (Finset.subset_univ _) hi).2.2
    rw [hh,Nat.cast_sub (M.rank_lower _ _ hi ha)]
  have hf : (Finset.univ.filter (fun i => proposes M f Finset.univ b s i l)) = U := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,← he]
    rfl
  dsimp only
  simp only [logDrift,← Finset.mul_sum,logJump,← Finset.sum_filter,hf,
    Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,hc]
  rfl

theorem logDrift_restrict (h : SharedLog M f d e φ) (s : ℝ)
    (hs : General.visible Finset.univ b s ⊆ General.visible Finset.univ d s)
    (ht : General.visible Finset.univ d s ⊆ insert e (General.visible Finset.univ b s))
    (l : Calendar.Log n) (ha : (closeLog f (∅,∅) l).1 ⊆ General.visible Finset.univ b s)
    (hi : M.indep (closeLog f (∅,∅) l).1 = true) :
    logDrift M f b φ s l - extraIntensity M b d s * φ l = logDrift M f d φ s l := by
  let q := closeLog f (∅,∅) l
  let v := fun i => f (insert i q.2)
  let U (c : RaceRow n) :=
    ((Arrival.nominees q.1 (General.visible Finset.univ c s) v).run M Finset.univ).1
  have hd := Arrival.nominee_basis M Finset.univ q.1 (General.visible Finset.univ d s) v
    (ha.trans hs) (Finset.subset_univ _) hi
  have both (i : Fin n) (hn : φ (l ++ [(s,i)]) ≠ 0) : i ∈ U b ∧ i ∈ U d := by
    obtain ⟨_,hc,hne⟩ := shared_last M f d e h hn
    have hb := (Finset.mem_insert.mp (ht (Finset.mem_sdiff.mp (hd.1 hc)).1)).resolve_left hne
    exact ⟨Arrival.nominees_restrict M Finset.univ q.1 v ha hs (Finset.subset_univ _) hi
      (Finset.mem_inter.mpr ⟨hc,hb⟩),hc⟩
  have he : (∑ i ∈ U b, φ (l ++ [(s,i)])) = ∑ i ∈ U d, φ (l ++ [(s,i)]) := by
    apply Finset.sum_congr_of_eq_on_inter
    · intro i _ hn
      by_contra hh
      exact hn (both i hh).2
    · intro i _ hn
      by_contra hh
      exact hn (both i hh).1
    · intros; rfl
  rw [logDrift_sum M f b s l ha hi,logDrift_sum M f d s l (ha.trans hs) hi]
  unfold U v q at he
  rw [he,extraIntensity,rankIntensity,rankIntensity]
  ring

end
end Secretary.General.Forecast.Rings
