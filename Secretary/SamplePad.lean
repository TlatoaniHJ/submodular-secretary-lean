import Secretary.SampleScores

/-! Adding low-score labels preserves the expected payoff of the
policy that tests positive singleton gain before using a slot. -/
open Finset SubmodularSecretary
namespace Secretary.RankStop
noncomputable section
variable {n : ℕ} {Ω : Type} [Fintype Ω] {T G : Items n}
open Profiles
variable (m : ℕ)

variable (f : Objective n) (b k : ℕ) (s : Fin n → ℝ) (t : Fin (n+m) → ℝ)

theorem pad_map (A : Items n) :
    pad m f (A.map (Fin.castAddEmb m)) = f A := by rw [pad,realPart_map]

theorem pad_base : pad m f ∅ = f ∅ := by simpa using pad_map m f ∅

theorem poolBuy_map (l : List (Fin n)) :
    poolBuy (pad m f) (l.map (Fin.castAdd m)) = (poolBuy f l).map (Fin.castAddEmb m) := by
  induction l using List.reverseRecOn with
  | nil => simp [poolBuy_empty]
  | append_singleton l i ih =>
    rw [List.map_append,List.map_singleton,poolBuy_step,poolBuy_step,ih]
    have he : pad m f (insert (Fin.castAdd m i) ((poolBuy f l).map (Fin.castAddEmb m))) =
        f (insert i (poolBuy f l)) := by
      simpa only [map_insert,Fin.castAddEmb_apply] using pad_map m f (insert i (poolBuy f l))
    unfold buy
    rw [he,pad_map]
    split <;> simp

theorem positive_avg (h : ExtendsScore m s t (f ∅)) (U : Items (n+m)) :
    (∑ π : Equiv.Perm (Fin (n+m)), uniform π *
      pad m f (poolBuy (pad m f) ((poolOrder (positives b (pad m f ∅) t U) π).take k))) =
    ∑ π : Equiv.Perm (Fin n), uniform π *
      f (poolBuy f ((poolOrder (positives b (f ∅) s (Profiles.realPart m U)) π).take k)) := by
  let S := positives b (f ∅) s (Profiles.realPart m U)
  rw [pad_base,positive_pad m s t (f ∅) h]
  apply Eq.trans _ (uniform_trace m (fun l =>
    f (poolBuy f ((l.filter fun i => decide (i ∈ S)).take k))))
  apply sum_congr rfl
  intro π _
  unfold poolOrder
  rw [trace_pool,← List.map_take,poolBuy_map,pad_map]

theorem positiveGain_mean (p : ℝ) :
    positiveGain b k f s p =
      markMean p univ (fun U => ∑ π, uniform π *
        f (poolBuy f ((poolOrder (positives b (f ∅) s U) π).take k))) := by
  unfold positiveGain sampleWeight markMean
  rw [Fintype.sum_prod_type,powerset_univ]
  simp only [mul_sum,mul_assoc]

theorem positiveGain_pad (p : ℝ) (h : ExtendsScore m s t (f ∅)) :
    positiveGain b k (pad m f) t p = positiveGain b k f s p := by
  rw [positiveGain_mean,positiveGain_mean,← markMean_map m p
    (fun U => ∑ π, uniform π * f (poolBuy f ((poolOrder (positives b (f ∅) s U) π).take k)))]
  exact congrArg (markMean p univ) (funext (positive_avg m f b k s t h))

theorem sample_pad_low (i : Fin (n+m)) (hi : n ≤ i.val) : pad m f {i} = f ∅ := by
  have he : Profiles.realPart m {i} = ∅ := by
    ext a
    simp only [Profiles.realPart,mem_filter,mem_singleton,mem_univ,true_and,notMem_empty,
      iff_false]
    intro h
    exact (not_lt.mpr hi) (h ▸ a.isLt : i.val < n)
  rw [pad,he]

theorem sample_pad_label (i : Fin n) : pad m f {Fin.castAdd m i} = f {i} := by
  simpa only [map_singleton,Fin.castAddEmb_apply] using pad_map m f {i}

theorem sample_extend (m : ℕ) :
    ExtendsScore m (fun i => f {i}) (fun i => pad m f {i}) (f ∅) :=
  ⟨sample_pad_label m f,fun i hi => (sample_pad_low m f i hi).le⟩


end
end Secretary.RankStop
