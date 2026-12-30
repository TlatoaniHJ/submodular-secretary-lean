import Secretary.OpeningCount

/-! The rank calendar profile guarantee for fixed stop times and
unlabelled core slots. At the opening stop we require binomial counts
for outsider subsets. Later stops use only the one-time marginals. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n : ℕ} (f : Objective n)

variable (O : Items n) (q : Fin n → ℝ) (cap : ℕ)
variable (B : ℝ → Finset O)
variable {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (P : Ω → ℝ → Items n)

def refined (k : ℕ) (c : ℝ → ℕ) : List Stop → Rate
  | [] => fun _ _ _ => 0
  | e :: l => fun u a v =>
    trajectory c (fun t => (c t : ℝ) / k) l
      (startD e k a (c e.time) v) (startX e k (c e.time) u a v)

def byLabel (e : Stop) (l : List Stop) (p : Equiv.Perm O) :=
  level f O q (fun t => labels O (B t) p) e l w (births O B P p)

theorem refined_layer (e : Stop) (l : List Stop) (hq : Shares f O q) (hn : O.Nonempty)
    (hc : 0 < cap) (hl : Chronological (e :: l)) (hm : Monotone B)
    (hw : ∀ ω, 0 ≤ w ω) (hb : BinOutside O e w P) (z : ℝ) :
    reward f O q cap (refined O.card (fun t => (B t).card) (e :: l)) z ≤
      ∑ p : Equiv.Perm O, uniform p * byLabel f O q B w P e l p z := by
  unfold reward
  rw [refined,← trajectory_scale]
  simp only [byLabel,level,labels_card]
  exact average_path uniform _ _ (fun p t => height (labels O (B t) p) q z) l _ _
    (fun p => openingSurvival f O (labels O (B e.time) p) e)
    (fun p => firstLayer f e w (fun ω => births O B P p ω e.time) z)
    (first_average f O e w P q z cap B hw hb)
    (fun a _ => later_base O q z hn (B a.time))
    (fun a ha => later_bonus f O q z e cap hq hn hc (B e.time) (B a.time)
      (hm ((List.pairwise_cons.mp hl).1 a ha)))

theorem refined_bound {k : ℕ} (l : List Stop) (ho : IsOptimum k f O) (hq : Shares f O q)
    (hn : Nonnegative f) (hf : Submodular f) (hne : O.Nonempty) (hc : 0 < cap)
    (hl : Chronological l) (hm : Monotone B)
    (hw : ∀ ω, 0 ≤ w ω) (hs : ∑ ω, w ω = 1)
    (hp : ∀ ω, Monotone (P ω)) (hu : UniformOutside O l w P)
    (hb : ∀ e ∈ l.head?, BinOutside O e w P) :
    (∫ z, reward f O q cap (refined O.card (fun t => (B t).card) l) z) ≤
      expected f O l B w P := by
  cases l with
  | nil =>
    simp only [reward,refined,zero_mul,integral_zero,expected,value]
    exact sum_nonneg fun p _ => mul_nonneg (by unfold uniform; positivity)
      (sum_nonneg fun ω _ => mul_nonneg (hw ω) (hn _))
  | cons e l =>
    have h (p : Equiv.Perm O) := level_bound f O q (fun t => labels O (B t) p) e l w
      (births O B P p) ho hq hn hf hl hw hs
      (fun ω _ _ h => union_subset_union (labels_mono O p (hm h))
        (sdiff_subset_sdiff (hp ω h) Subset.rfl))
      (fun a _ ω => births_core O B P p ω a.time)
      (births_outside O (e :: l) B w P hu p)
    have hi (p : Equiv.Perm O) (_ : p ∈ univ) :
        Integrable (fun z => uniform p * byLabel f O q B w P e l p z) volume :=
      (h p).1.const_mul _
    have ht := integral_mono (reward_integrable f O q cap (hq.mass ho).1 _)
      (integrable_finsetSum _ hi)
      (refined_layer f O q cap B w P e l hq hne hc hl hm hw (hb e (by simp)))
    rw [integral_finsetSum _ hi] at ht
    apply ht.trans
    refine sum_le_sum fun p _ => ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (h p).2 (by unfold uniform; positivity)

end
end Secretary.RankStop
