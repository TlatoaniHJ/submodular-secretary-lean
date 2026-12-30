import Secretary.OpeningPath

/-! Integrate layers only after running the recursion for each fixed
core labelling. The same protected survival bound works at every height. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n : ℕ} (f : Objective n)


theorem update_integral (e : Stop) (c : ℕ) (d : ℝ) (X R : ℝ → ℝ)
    (hx : Integrable X volume) (hr : Integrable R volume) :
    Integrable (fun z => update e c d (X z) (R z)) volume ∧
    (∫ z, update e c d (X z) (R z)) = update e c d (∫ z, X z) (∫ z, R z) := by
  by_cases h : c = 0
  · simp [update,h,hx]
  simp only [update,h,ite_false]
  have hi := hx.const_mul (1 - 1 / (max c e.rank : ℕ) : ℝ)
  have hj := (hr.const_mul d).div_const (max c e.rank : ℕ)
  exact ⟨hi.add hj,by rw [integral_add hi hj,integral_const_mul,integral_div,integral_const_mul]⟩

theorem trajectory_integral (count : ℝ → ℕ) (r : ℝ → ℝ) (R : ℝ → ℝ → ℝ)
    (l : List Stop) (d x : ℝ) (X : ℝ → ℝ) (hd : d ∈ Set.Icc (0:ℝ) 1)
    (hi : Integrable X volume) (hx : (∫ z, X z) ≤ x)
    (hr : ∀ e ∈ l, Integrable (fun z => R z e.time) volume ∧
        (∫ z, R z e.time) ≤ r e.time) :
    Integrable (fun z => trajectory count (R z) l d (X z)) volume ∧
    (∫ z, trajectory count (R z) l d (X z)) ≤ trajectory count r l d x := by
  induction l generalizing d x X with
  | nil => exact ⟨hi,hx⟩
  | cons a l ih =>
    obtain ⟨ha,hb⟩ := hr a (List.mem_cons_self ..)
    obtain ⟨hi',hx'⟩ := update_integral a (count a.time) d X (fun z => R z a.time) hi ha
    exact ih _ _ _ (remain_bounds a hd) hi'
      (hx'.trans_le (update_mono a _ hd.1 hx hb)) (fun b h => hr b (List.mem_cons_of_mem _ h))

variable (O : Items n) (q : Fin n → ℝ) (C : ℝ → Items n) (e : Stop) (l : List Stop)
variable {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (P : Ω → ℝ → Items n)

def level (z : ℝ) :=
  trajectory (fun t => (C t).card) (fun t => height (C t) q z) l
    (openingSurvival f O (C e.time) e) (firstLayer f e w (fun ω => P ω e.time) z)

theorem level_bound {k : ℕ} (ho : IsOptimum k f O) (hq : Shares f O q)
    (hn : Nonnegative f) (hf : Submodular f)
    (hl : Chronological (e :: l)) (hw : ∀ ω, 0 ≤ w ω) (hs : ∑ ω, w ω = 1)
    (hp : ∀ ω, Monotone (P ω))
    (hc : ∀ a ∈ e :: l, ∀ ω, O ∩ P ω a.time = C a.time)
    (hu : UniformOutside O (e :: l) w P) :
    Integrable (level f O q C e l w P) volume ∧
    (∫ z, level f O q C e l w P z) ≤
      ∑ ω, w ω * value f (P ω) (e :: l) (initial n) true := by
  have hp' := opening_path f O C e l w P hn hf hl hw hs hp hc hu
  have hi := (firstLayer_value f e w (fun ω => P ω e.time) hn hw).1
  suffices h : ∀ a ∈ l, Integrable (height (C a.time) q) volume ∧
      (∫ z, height (C a.time) q z) ≤ f (C a.time) by
    obtain ⟨h1,h2⟩ := trajectory_integral (fun t => (C t).card) (fun t => f (C t))
      (fun z t => height (C t) q z) l _ _ _ (openingSurvival_bounds f O (C e.time) e)
      hi le_rfl h
    exact ⟨h1,h2.trans hp'⟩
  intro a ha
  have : Nonempty Ω := by
    by_contra! h
    simp at hs
  obtain ⟨ω⟩ := this
  have hm : C a.time ⊆ O := by
    rw [← hc a (List.mem_cons_of_mem _ ha) ω]
    exact inter_subset_left
  obtain ⟨hi',he⟩ := height_mass (C a.time) q (fun i h => hq.nonneg ho i (hm h))
  exact ⟨hi',he.trans_le (hq.lower _ hm)⟩

end
end Secretary.RankStop
