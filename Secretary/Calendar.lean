import Secretary.DrawLaw
import Secretary.Trajectory

/-! Conditional value for an auxiliary calendar. Stop times, ranks and
the births of core labels are fixed. Only outsider births and position
choices are averaged at this stage. -/
open Finset SubmodularSecretary
namespace Secretary.RankStop
noncomputable section
variable {n : ℕ} (f : Objective n)

def nominees (e : Stop) (P : Items n) (s : State n) (first : Bool) :=
  winners e.rank (P \ s.seen) (score f s.bought first)

def value (P : ℝ → Items n) : List Stop → State n → Bool → ℝ
  | [], s, _ => f s.bought
  | e :: l, s, first =>
      let G := nominees f e (P e.time) s first
      ∑ u, draw e.rank G u * value P l (advance f s G u) false

variable {Ω : Type} [Fintype Ω]
variable (O : Items n) (w : Ω → ℝ) (s : Ω → State n)

def survives (d : ℝ) : Prop :=
  ∀ i ∉ O, (∑ ω, if i ∈ (s ω).seen then w ω else 0) ≤ 1 - d

variable (hw : ∀ ω, 0 ≤ w ω) (hs : ∑ ω, w ω = 1)
variable (e : Stop) (P : Ω → Items n) (C : Items n) (first : Bool)
variable (hclean : ∀ ω, Clean f (s ω) (P ω))
variable (hcore : ∀ ω, O ∩ P ω = C)

include hw hclean in
theorem survives_next {d : ℝ} (hd : survives O w s d)
    (ht : ∀ i ∉ O, (∑ ω, if i ∈ P ω then w ω else 0) = e.time) :
    let G := fun ω => nominees f e (P ω) (s ω) first
    survives O (joint w G e.rank) (nextState f s G) (remaining e d) := by
  intro G i hi
  rw [joint_seen f s w G e.rank e.pos (fun _ => winners_card _ _ _) i]
  exact survival w hw e.rank e.pos i P (fun ω => (s ω).seen)
    (fun ω => score f (s ω).bought first) (fun ω => (hclean ω).2.1) (ht i hi) (hd i hi)

include hw hclean hcore in
theorem outsider {d : ℝ} (hd : survives O w s d) (hd1 : d ≤ 1) (i : Fin n) :
    (∑ ω, if i ∈ (s ω).bought \ C then w ω else 0) ≤ 1 - d := by
  by_cases h : i ∈ O
  · have hin (ω : Ω) : i ∉ (s ω).bought \ C := by
      intro hi
      obtain ⟨ha,hc⟩ := mem_sdiff.mp hi
      rw [← hcore ω] at hc
      exact hc (mem_inter.mpr ⟨h,(hclean ω).2.1 ((hclean ω).1 ha)⟩)
    simpa [hin] using sub_nonneg.mpr hd1
  · refine le_trans (sum_le_sum ?_) (hd i h)
    intro ω _
    split
    next hi =>
      have hm := (hclean ω).1 (mem_sdiff.mp hi).1
      simp [hm]
    · split
      · exact hw ω
      · rfl

include hw hs hclean hcore in
theorem value_next (hn : Nonnegative f) (hf : Submodular f)
    (hfirst : first = true → ∀ ω, (s ω).bought = ∅)
    {d x : ℝ} (hd : survives O w s d) (hd1 : d ∈ Set.Icc (0:ℝ) 1)
    (hx : x ≤ ∑ ω, w ω * f (s ω).bought) :
    let G := fun ω => nominees f e (P ω) (s ω) first
    update e C.card d x (f C) ≤
      ∑ z, joint w G e.rank z * f (nextState f s G z).bought := by
  intro G
  rw [joint_value]
  apply (update_mono e C.card hd1.1 hx (le_refl (f C))).trans
  unfold update
  split
  · exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
      (mean_mono f (s ω).bought e.rank e.pos _ _) (hw ω)
  · apply one_stop w hw hs e.rank e.pos f C (fun ω => (s ω).bought)
      (fun ω => P ω \ (s ω).seen) first hn hf hfirst _ hd1.2
      (outsider f O w s hw P C hclean hcore hd hd1.2)
    intro ω i hi hp
    rw [← hcore ω] at hi
    refine mem_sdiff.mpr ⟨(mem_inter.mp hi).2,fun hi' => ?_⟩
    exact hp.ne' ((hclean ω).2.2 i hi')

end
end Secretary.RankStop
