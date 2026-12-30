import Secretary.Calendar

/-! Conditional iteration on a fixed list of stops. An arbitrary finite
law on outsider birth histories suffices if each outsider has the
specified one-time marginal. Choices of positions enlarge this law. -/
open Finset SubmodularSecretary
namespace Secretary.RankStop
noncomputable section
variable {n : ℕ} (f : Objective n) (O : Items n)
variable (C : ℝ → Items n) (l : List Stop)

def Chronological (l : List Stop) := l.Pairwise (fun a b => a.time ≤ b.time)

variable {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (P : Ω → ℝ → Items n)

def UniformOutside : Prop :=
  ∀ e ∈ l, ∀ i ∉ O, (∑ ω, if i ∈ P ω e.time then w ω else 0) = e.time

theorem unroll (hn : Nonnegative f) (hf : Submodular f) (hl : Chronological l)
    (hw : ∀ ω, 0 ≤ w ω) (hs : ∑ ω, w ω = 1)
    (hp : ∀ ω, Monotone (P ω))
    (hc : ∀ e ∈ l, ∀ ω, O ∩ P ω e.time = C e.time)
    (hu : UniformOutside O l w P)
    (s : Ω → State n) (first : Bool)
    (hfirst : first = true → ∀ ω, (s ω).bought = ∅)
    (hclean : ∀ e ∈ l, ∀ ω, Clean f (s ω) (P ω e.time))
    (d x : ℝ) (hd : survives O w s d) (hd1 : d ∈ Set.Icc (0:ℝ) 1)
    (hx : x ≤ ∑ ω, w ω * f (s ω).bought) :
    trajectory (fun t => (C t).card) (fun t => f (C t)) l d x ≤
      ∑ ω, w ω * value f (P ω) l (s ω) first := by
  induction l generalizing Ω first d x with
  | nil => simpa [trajectory,value] using hx
  | cons e l ih =>
    obtain ⟨he,hl'⟩ := List.pairwise_cons.mp hl
    let G := fun ω => nominees f e (P ω e.time) (s ω) first
    have hG : ∀ ω, (G ω).card ≤ e.rank := fun _ => winners_card _ _ _
    let P' := fun z : Ω × Option (Fin n) => P z.1
    have hc' := hc e (List.mem_cons_self ..)
    have hclean' := hclean e (List.mem_cons_self ..)
    have hd' := survives_next f O w s hw e (fun ω => P ω e.time) first hclean' hd
      (hu e (List.mem_cons_self ..))
    have hx' := value_next f O w s hw hs e (fun ω => P ω e.time) (C e.time) first
      hclean' hc' hn hf hfirst hd hd1 hx
    have hu' : UniformOutside O l (joint w G e.rank) P' := by
      intro b hb i hi
      exact (marginal w G e.rank e.pos hG (fun ω => i ∈ P ω b.time)).trans
        (hu b (List.mem_cons_of_mem _ hb) i hi)
    have hnext : ∀ b ∈ l, ∀ z, Clean f (nextState f s G z) (P' z b.time) := by
      intro b hb z
      apply clean_advance _ _ _ _ hf (hclean b (List.mem_cons_of_mem _ hb) z.1)
      exact (winners_subset _ _ _).trans (sdiff_subset.trans (hp z.1 (he b hb)))
    have h := ih (w := joint w G e.rank) (P := P') hl'
      (joint_nonneg _ _ _ hw) (joint_mass _ _ _ e.pos hG hs)
      (fun z => hp z.1) (fun b hb z => hc b (List.mem_cons_of_mem _ hb) z.1)
      hu' (nextState f s G) false (by simp) hnext _ _ hd' (remain_bounds e hd1) hx'
    rw [joint_sum] at h
    simpa only [trajectory,value,G,nextState,P'] using h

def initial (n : ℕ) : State n := ⟨∅,∅⟩

theorem conditional (hn : Nonnegative f) (hf : Submodular f) (hl : Chronological l)
    (hw : ∀ ω, 0 ≤ w ω) (hs : ∑ ω, w ω = 1)
    (hp : ∀ ω, Monotone (P ω))
    (hc : ∀ e ∈ l, ∀ ω, O ∩ P ω e.time = C e.time)
    (hu : UniformOutside O l w P) :
    trajectory (fun t => (C t).card) (fun t => f (C t)) l 1 0 ≤
      ∑ ω, w ω * value f (P ω) l (initial n) true := by
  refine unroll f O C l w P hn hf hl hw hs hp hc hu (fun _ => initial n)
    true (by intros; rfl) ?_ 1 0 ?_ ⟨zero_le_one,le_rfl⟩ ?_
  · simp [initial,Clean]
  · simp [survives,initial]
  · exact sum_nonneg fun ω _ => mul_nonneg (hw ω) (hn _)

end
end Secretary.RankStop
