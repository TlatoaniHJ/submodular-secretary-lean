import Secretary.StopEvolution

/-! The measurable space of lists of continuous marks. It records
the length together with the sequence padded by a fixed default. -/
open MeasureTheory
namespace Secretary.RankStop
noncomputable section
variable {α β Ω : Type} [MeasurableSpace α] [Inhabited α] [MeasurableSpace β] [MeasurableSpace Ω]

def listCode (l : List α) : ℕ × (ℕ → α) :=
  (l.length, fun i => l[i]?.getD default)

scoped instance markedSpace (α : Type) [MeasurableSpace α] [Inhabited α] :
    MeasurableSpace (List α) := MeasurableSpace.comap listCode inferInstance

variable {l : Ω → List α}

theorem listCode_iff : Measurable l ↔ Measurable (fun ω => listCode (l ω)) := by
  rw [measurable_iff_comap_le,measurable_iff_comap_le]
  exact iff_of_eq (congrArg (· ≤ _) MeasurableSpace.comap_comp)

theorem length_meas (hl : Measurable l) : Measurable (fun ω => (l ω).length) :=
  (listCode_iff.mp hl).fst

theorem entry_meas (hl : Measurable l) (j : ℕ) :
    Measurable (fun ω => (l ω)[j]?.getD default) := (listCode_iff.mp hl).snd.eval

theorem cons_meas {a : Ω → α} (ha : Measurable a) (hl : Measurable l) :
    Measurable (fun ω => a ω :: l ω) := by
  apply listCode_iff.mpr
  unfold listCode
  apply Measurable.prodMk
  · simpa only [List.length_cons] using (length_meas hl).add_const 1
  apply Measurable.of_eval
  intro j
  cases j with
  | zero => exact ha
  | succ j => exact entry_meas hl j

theorem select_nat {n : Ω → ℕ} (hn : Measurable n) (g : Ω → ℕ → β)
    (h : ∀ i, Measurable (fun ω => g ω i)) : Measurable (fun ω => g ω (n ω)) :=
  (measurable_from_prod_countable_left (f := Function.uncurry g) h).comp
    (measurable_id.prodMk hn)

theorem list_cases (hl : Measurable l) (g : Ω → List α → β)
    (h : ∀ n (u : Ω → Fin n → α), Measurable u →
      Measurable (fun ω => g ω (List.ofFn (u ω)))) :
    Measurable (fun ω => g ω (l ω)) := by
  let f := fun (ω : Ω) (j : ℕ) => (l ω)[j]?.getD default
  have hm := select_nat (length_meas hl)
    (fun ω n => g ω (List.ofFn fun i : Fin n => f ω i))
    (fun n => h n _ (Measurable.of_eval (fun i => entry_meas hl i)))
  convert hm using 1
  ext ω
  have he : (fun i : Fin (l ω).length => f ω i) = (l ω).get := by
    ext i
    simp [f]
  rw [he,List.ofFn_get]

theorem ofFn_meas : ∀ m (w : Ω → Fin m → α), Measurable w →
    Measurable (fun ω => List.ofFn (w ω)) := by
  intro m w hw
  induction m with
  | zero => simp
  | succ m im =>
    simp only [List.ofFn_succ]
    exact cons_meas hw.eval (im _ (Measurable.of_eval (fun _ => hw.eval)))

theorem list_recursion (hl : Measurable l) (g : Ω → List α → β)
    (P : (Ω → List α) → Prop) (hn : P (fun _ => []))
    (hs : ∀ (a : Ω → α) (v : Ω → List α), Measurable a → Measurable v → P v →
      P (fun ω => a ω :: v ω))
    (hp : ∀ v, P v → Measurable (fun ω => g ω (v ω))) :
    Measurable (fun ω => g ω (l ω)) := by
  apply list_cases hl
  intro n u hu
  apply hp
  induction n with
  | zero => simpa using hn
  | succ n ih =>
    have hm : Measurable (fun ω (i : Fin n) => u ω i.succ) :=
      Measurable.of_eval fun _ => hu.eval
    simp only [List.ofFn_succ]
    exact hs _ _ hu.eval (ofFn_meas _ _ hm) (ih _ hm)


end
end Secretary.RankStop
