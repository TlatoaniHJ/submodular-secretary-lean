import Secretary.OpeningLaw

/-! Feed the stronger first-stop estimate into the conditional recursion. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n : ℕ} (f : Objective n)

variable (O : Items n) (C : ℝ → Items n) (e : Stop) (l : List Stop)
variable {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (P : Ω → ℝ → Items n)

theorem opening_path (hn : Nonnegative f) (hf : Submodular f)
    (hl : Chronological (e :: l)) (hw : ∀ ω, 0 ≤ w ω) (hs : ∑ ω, w ω = 1)
    (hp : ∀ ω, Monotone (P ω))
    (hc : ∀ a ∈ e :: l, ∀ ω, O ∩ P ω a.time = C a.time)
    (hu : UniformOutside O (e :: l) w P) :
    trajectory (fun t => (C t).card) (fun t => f (C t)) l
        (openingSurvival f O (C e.time) e)
        (∫ z, firstLayer f e w (fun ω => P ω e.time) z) ≤
      ∑ ω, w ω * value f (P ω) (e :: l) (initial n) true := by
  obtain ⟨he,hl'⟩ := List.pairwise_cons.mp hl
  let G := fun ω => firstGroup f e (P ω e.time)
  have hG : ∀ ω, (G ω).card ≤ e.rank := fun _ => winners_card _ _ _
  let P' := fun z : Ω × Option (Fin n) => P z.1
  have hu' : UniformOutside O l (joint w G e.rank) P' := by
    intro b hb i hi
    exact (marginal w G e.rank e.pos hG (fun ω => i ∈ P ω b.time)).trans
      (hu b (List.mem_cons_of_mem _ hb) i hi)
  have hnext : ∀ b ∈ l, ∀ z, Clean f
      (nextState f (fun _ => initial n) G z) (P' z b.time) := by
    intro b hb z
    apply clean_advance _ _ _ _ hf (by simp [initial,Clean])
    exact (winners_subset _ _ _).trans (hp z.1 (he b hb))
  have hd := opening_survives f O (C e.time) e w (fun ω => P ω e.time)
    hw (hc e (List.mem_cons_self ..)) (hu e (List.mem_cons_self ..))
  have hx := (firstLayer_value f e w (fun ω => P ω e.time) hn hw).2
  have h := unroll f O C l (joint w G e.rank) P' hn hf hl'
    (joint_nonneg _ _ _ hw) (joint_mass _ _ _ e.pos hG hs)
    (fun z => hp z.1) (fun b hb z => hc b (List.mem_cons_of_mem _ hb) z.1)
    hu' (nextState f (fun _ => initial n) G) false (by simp) hnext _ _ hd
    (openingSurvival_bounds f O (C e.time) e) hx
  rw [joint_sum] at h
  have eq : score f ∅ true = singles f := by ext; simp [score,singles]
  simpa [value,nominees,initial,eq,firstGroup,nextState,G,P'] using h

end
end Secretary.RankStop
