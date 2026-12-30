import Secretary.Mixing
import Secretary.BudgetTrace
import Secretary.SampleExtra

/-! Turn threshold coefficients into a guarantee for the counted policy.
The additional m labels ensure that all m threshold ranks exist even
on very short inputs. Their singleton scores are zero. -/
open Finset SubmodularSecretary
namespace Secretary.RankStop
noncomputable section
variable {n : ℕ} {Ω : Type} [Fintype Ω] {T G : Items n}
open Profiles
variable (m : ℕ)

variable (cap b k : ℕ) (p : ℝ) (R : Fin m → Rate)

theorem sample_padded (f : Objective n) (O : Items n) (q : Fin n → ℝ)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hn : Nonnegative f) (hf : Submodular f)
    (hk : O.card = k) (ho : IsOptimum k f O) (hq : Shares f O q)
    (h : ∀ i, sampleTest cap p b k i.val (R i)) :
    (∫ z, reward f O q cap (sampledRate R) z) ≤ positiveGain b k f (fun i => f {i}) p := by
  let s := fun i => f {i}
  let t := zeroMore m s
  have he : ExtendsScore m s t (f ∅) := by
    refine ⟨zeroMore_real m s,fun i hi => ?_⟩
    rw [show t i = 0 from dite_eq_right (not_lt.mpr hi)]
    exact hn _
  have hs : ∀ i, 0 ≤ t i := by
    intro i
    unfold t zeroMore
    split
    · exact hn _
    · exact le_rfl
  have hsf : ∀ i, t i ≤ pad m f {i} := by
    intro i
    by_cases hi : i.val < n
    · obtain ⟨a,rfl⟩ : ∃ a : Fin n, i = Fin.castAdd m a := ⟨⟨i.val,hi⟩,rfl⟩
      rw [he.real,sample_pad_label]
    · rw [sample_pad_low m f i (le_of_not_gt hi)]
      exact he.low i (le_of_not_gt hi)
  have hm : ∀ i, t i ≤ pad m f ∅ → pad m f {i} ≤ pad m f ∅ := by
    intro i
    rw [pad_base]
    by_cases hi : i.val < n
    · obtain ⟨a,rfl⟩ : ∃ a : Fin n, i = Fin.castAdd m a := ⟨⟨i.val,hi⟩,rfl⟩
      rw [he.real,sample_pad_label]
      exact id
    · rw [sample_pad_low m f i (le_of_not_gt hi)]
      exact fun _ => le_rfl
  have hqs : ∀ i ∈ O.map (Fin.castAddEmb m), zeroMore m q i ≤ t i := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hi
    rw [Fin.castAddEmb_apply,he.real,zeroMore_real]
    exact hq.upper _ ha
  rw [← positiveGain_pad m f b k s t p he]
  apply le_trans _ (sampleGain_le b k (pad m f) t p hp (pad_submodular m f hf) hm)
  have ht := sampled_profile t (zeroMore m q) (O.map (Fin.castAddEmb m)) cap p b k (pad m f)
    hp hs hsf hqs (fun U => hn _) (pad_submodular m f hf) (by rwa [card_map])
    (shares_map m f O q hq) (optimum_map m f O ho) (Nat.le_add_left m n) R h
  simpa only [t,s,sampleReward_map] using ht

theorem sample_guarantee (n : ℕ) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i, sampleTest cap p b k i.val (R i)) :
    Profiles.Guarantee k cap (sampleLaw p n) (Budget.traced (sampleTree b k n)) (sampledRate R) := by
  intro f hn hf O q hk ho hq
  rw [Budget.traced_policy,← positiveGain_eq b k f p hp,← positiveGain_pad k f b k _ _ p (sample_extend f k)]
  exact sample_padded m cap b k p R (pad k f) O q hp (fun U => hn _) (pad_submodular k f hf) hk ho hq h

end
end Secretary.RankStop
