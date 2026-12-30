import Secretary.MatroidModel
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The deterministic part of the threshold argument in §3.
Capping at the comparator's value also handles a nonzero empty-set value. -/
open SubmodularSecretary MeasureTheory Finset
namespace Secretary.Payments
noncomputable section
variable {n : ℕ} (f : Objective n) (V : ℝ)

def cap (A : Items n) := min (f A) V

def gain (A : Items n) (x : Fin n) := cap f V (insert x A) - cap f V A

theorem gain_nonneg (hm : MonotoneObjective f) (A : Items n) (x : Fin n) :
    0 ≤ gain f V A x :=
  sub_nonneg.mpr (min_le_min_right _ (hm _ _ (subset_insert _ _)))

theorem diminishing (hm : MonotoneObjective f) (hs : Submodular f)
    {A B : Items n} (h : A ⊆ B) (x : Fin n) : gain f V B x ≤ gain f V A x := by
  by_cases hx : x ∈ B
  · simpa [gain, insert_eq_of_mem hx] using gain_nonneg f V hm A x
  have hu : insert x A ∪ B = insert x B := by ext; simp; grind
  have hi : insert x A ∩ B = A := by ext; simp; grind
  have hd := hs (insert x A) B
  rw [hu, hi] at hd
  have hab := hm _ _ h
  have hb := hm _ _ (subset_insert x B)
  have ha := hm _ _ (subset_insert x A)
  have hc := hm _ _ (insert_subset_insert x h)
  unfold gain cap
  simp only [min_def]
  split_ifs <;> linarith

/-- The heights are the successive capped marginals along a fixed ordering
of the comparator, starting at A. -/
def layer (h : ℝ) : ℝ → ℝ := (Set.Ioc 0 h).indicator (fun _ => (1 : ℝ))

def owners : List (Fin n) → Items n → ℝ → ℝ
  | [], _ => fun _ => 0
  | x::xs, A => fun z => layer (gain f V A x) z + owners xs (insert x A) z

theorem owners_antitone (hm : MonotoneObjective f) (hs : Submodular f)
    (O : List (Fin n)) {A B : Items n} (h : A ⊆ B) (z : ℝ) :
    owners f V O B z ≤ owners f V O A z := by
  induction O generalizing A B with
  | nil => exact le_rfl
  | cons x xs ih =>
    apply add_le_add _ (ih (insert_subset_insert x h))
    have d := diminishing f V hm hs h x
    simp only [layer, Set.indicator, Set.mem_Ioc]
    split_ifs <;> first | exact le_rfl | exact zero_le_one | grind

def Mass (w : ℝ → ℝ) (v : ℝ) : Prop :=
  Integrable w volume ∧ (∫ z, w z) = v

theorem layer_mass (h : ℝ) (hh : 0 ≤ h) : Mass (layer h) h := by
  unfold Mass layer
  constructor
  · rw [integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const (by simp)
  · rw [integral_indicator_const _ measurableSet_Ioc]
    simp [Measure.real, hh]

theorem owner_mass (hm : MonotoneObjective f) (O : List (Fin n)) (A : Items n) :
    Mass (owners f V O A) (cap f V (A ∪ O.toFinset) - cap f V A) := by
  induction O generalizing A with
  | nil => simp [Mass, owners]
  | cons x xs ih =>
    obtain ⟨hl, el⟩ := layer_mass _ (gain_nonneg f V hm A x)
    obtain ⟨hr, er⟩ := ih (insert x A)
    refine ⟨hl.add hr, ?_⟩
    rw [owners, integral_add hl hr, el, er]
    simp only [List.toFinset_cons, union_insert, insert_union, gain]
    ring

def gamma (v : ℝ) := v * Real.log (1 / v)

def payment (O : List (Fin n)) (A : Items n) (x : Fin n) (v z : ℝ) :=
  (1 - gamma v) * layer (gain f V A x) z +
    gamma v * (owners f V O A z - owners f V O (insert x A) z)

theorem payment_mass (hm : MonotoneObjective f) (O : List (Fin n))
    (hV : V = f O.toFinset) (A : Items n) (x : Fin n) (v : ℝ) :
    Mass (payment f V O A x v) (gain f V A x) := by
  have full (B : Items n) : cap f V (B ∪ O.toFinset) = V :=
    min_eq_right (hV.le.trans (hm _ _ subset_union_right))
  obtain ⟨hc, ec⟩ := layer_mass _ (gain_nonneg f V hm A x)
  obtain ⟨ha, ea⟩ := owner_mass f V hm O A
  obtain ⟨hb, eb⟩ := owner_mass f V hm O (insert x A)
  have hleft := hc.const_mul (1 - gamma v)
  have hright : Integrable (fun z => gamma v * (owners f V O A z - owners f V O (insert x A) z)) volume := (ha.sub hb).const_mul (gamma v)
  refine ⟨hleft.add hright, ?_⟩
  unfold payment
  rw [integral_add hleft hright, integral_const_mul, integral_const_mul,
    integral_sub ha hb, ec, ea, eb, full, full]
  unfold gain
  ring

def ledger (O : List (Fin n)) : List (ℝ × Fin n) → Items n → ℝ → ℝ
  | [], _ => fun _ => 0
  | (v,x)::xs, A => fun z => payment f V O A x v z + ledger O xs (insert x A) z

def bought (l : List (ℝ × Fin n)) := (l.map Prod.snd).toFinset

theorem ledger_mass (hm : MonotoneObjective f) (O : List (Fin n)) (hV : V = f O.toFinset)
    (l : List (ℝ × Fin n)) (A : Items n) :
    Mass (ledger f V O l A) (cap f V (A ∪ bought l) - cap f V A) := by
  induction l generalizing A with
  | nil => simp [Mass, ledger, bought]
  | cons p l ih =>
    obtain ⟨v, x⟩ := p
    obtain ⟨hl, el⟩ := payment_mass f V hm O hV A x v
    obtain ⟨hr, er⟩ := ih (insert x A)
    refine ⟨hl.add hr, ?_⟩
    rw [ledger, integral_add hl hr, el, er]
    simp only [bought, List.map_cons, List.toFinset_cons, union_insert, insert_union, gain]
    ring

/-- Equation ms:eq:payment-identity for an arbitrary realized purchase path.
There is no assumption on its calendar or on its probability. -/
theorem payment_identity (hm : MonotoneObjective f) (O : List (Fin n))
    (l : List (ℝ × Fin n)) (hopt : f (bought l) ≤ f O.toFinset) :
    Mass (ledger f (f O.toFinset) O l ∅) (f (bought l) - f ∅) := by
  simpa only [empty_union, cap, min_eq_left hopt,
    min_eq_left (hm ∅ O.toFinset (empty_subset _))] using
    ledger_mass f (f O.toFinset) hm O rfl l ∅

end
end Secretary.Payments
