import Secretary.Unroll
import Secretary.Label

/-! The generic calendar bound, conditional on a chronological list of
stops and unlabelled core births. A fresh permutation assigns the core
labels. No independence between the outsiders is needed. -/
open Finset SubmodularSecretary
namespace Secretary.RankStop
noncomputable section
variable {n : ℕ} (f : Objective n) (O : Items n)
variable (l : List Stop) (B : ℝ → Finset O)
variable {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (P : Ω → ℝ → Items n)

def births (p : Equiv.Perm O) (ω : Ω) (t : ℝ) :=
  labels O (B t) p ∪ (P ω t \ O)

omit [Fintype Ω] in
theorem births_core (p : Equiv.Perm O) (ω : Ω) (t : ℝ) :
    O ∩ births O B P p ω t = labels O (B t) p := by
  ext i
  have h : i ∈ labels O (B t) p → i ∈ O := fun hi => labels_subset _ _ _ hi
  simp only [births,mem_inter,mem_union,mem_sdiff]
  tauto

theorem births_outside (hu : UniformOutside O l w P) (p : Equiv.Perm O) :
    UniformOutside O l w (births O B P p) := by
  intro e he i hi
  refine Eq.trans (sum_congr rfl ?_) (hu e he i hi)
  intro ω _
  have h : i ∉ labels O (B e.time) p := fun h => hi (labels_subset _ _ _ h)
  simp [births,h,hi]

def scalar (k : ℕ) (count : ℝ → ℕ) (l : List Stop) :=
  trajectory count (fun t => (count t : ℝ) / k) l 1 0

def expected :=
  ∑ p : Equiv.Perm O, uniform p *
    ∑ ω, w ω * value f (births O B P p ω) l (initial n) true

theorem generic (hn : Nonnegative f) (hf : Submodular f) (ho : O.Nonempty)
    (hl : Chronological l) (hb : Monotone B)
    (hw : ∀ ω, 0 ≤ w ω) (hs : ∑ ω, w ω = 1)
    (hp : ∀ ω, Monotone (P ω)) (hu : UniformOutside O l w P) :
    scalar O.card (fun t => (B t).card) l * f O ≤ expected f O l B w P := by
  obtain ⟨q,hq⟩ := Profiles.shares_exist hn hf ho
  unfold scalar expected
  rw [← trajectory_scale,zero_mul]
  refine (trajectory_average uniform _ _ (fun p t => f (labels O (B t) p)) l 1 0
    (fun _ => 0) ⟨zero_le_one,le_rfl⟩ (by simp)
    (fun a _ => labels_average O (B a.time) hq)).trans ?_
  apply sum_le_sum
  intro p _
  apply mul_le_mul_of_nonneg_left _ (by unfold uniform; positivity)
  have hm (ω : Ω) : Monotone (births O B P p ω) := by
    intro t u h
    exact union_subset_union (labels_mono O p (hb h))
      (sdiff_subset_sdiff (hp ω h) Subset.rfl)
  have h := conditional f O (fun t => labels O (B t) p) l w (births O B P p)
    hn hf hl hw hs hm (fun e _ ω => births_core O B P p ω e.time)
    (births_outside O l B w P hu p)
  simpa only [labels_card] using h

end
end Secretary.RankStop
