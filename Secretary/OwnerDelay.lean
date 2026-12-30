import Secretary.RelativeBirth

/-! Comparing birth indicators at the two horizons, with a weight
depending on the ordered purchases and both visible sets. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Master.Posterior
open Payments Payments.Track Calendar Arrival Residual Coupling Probe Virtual
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)
variable {α : Type} [Recorder n α] (i : Fin n) (G : Measurement n α)

def early : Measurement n α := fun r U S => if i ∈ U then G r U S else 0
def later : Measurement n α := fun r U S => if i ∈ S then G r U S else 0

structure Stable : Prop where
  nonneg : ∀ r U S, 0 ≤ G r U S
  vanish : ∀ (L : Log n) U S, i ∈ bought L → G (Recorder.save L) U S = 0
  delete : ∀ (L : Log n) U S, bought L ⊆ U → M.indep (bought L) = true → i ∉ bought L →
    G (Recorder.save L) U S ≤ G (Recorder.save L) (U.erase i) S

theorem monotone (hg : Stable M i G) (t s : ℝ) (l : List ℝ)
    (ho : l.Pairwise (· ≤ ·)) (hl : ∀ v ∈ l, v ≤ s) (b : Fin n → ℝ) :
    MonotoneOn (fun r => avg M f G t s l (Function.update b i r)) (Set.Iic t) := by
  intro r hr q hq h
  let c := Function.update b i r
  let d := Function.update b i q
  have hd := later_visible i b h
  obtain ⟨π,hπ⟩ := delay M f i (visible c) (visible d) (visible_mono _) hd l ∅ ho
    (fun _ _ => empty_subset _) M.empty
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Equiv.sum_comp π]
  apply sum_le_sum
  intro w _
  let L := run M f (visible c) l ∅ (π w)
  let D := run M f (visible d) l ∅ w
  change G (Recorder.save L) (visible c s) (visible c t) ≤
    G (Recorder.save D) (visible d s) (visible d t)
  by_cases hi : i ∈ bought L
  · rw [hg.vanish _ _ _ hi]
    exact hg.nonneg _ _ _
  have he : L = D := sync.agree i (hπ w) hi
  have ht : visible d t = visible c t := by
    change r ≤ t at hr
    change q ≤ t at hq
    ext j
    by_cases hj : j = i <;> simp [hj,c,d,hq,hr]
  rw [← he,ht]
  rcases hd s with h|h
  · rw [show visible d s = visible c s from h]
  · obtain ⟨ha,hI⟩ := state M f l s c (π w) ho hl
    rw [show visible d s = (visible c s).erase i from h]
    exact hg.delete _ _ _ ha hI hi

theorem comparison (hg : Stable M i G) (t s : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    t * mean M f (early i G) t s ≤ s * mean M f (later i G) t s := by
  rw [← mean_smul,← mean_smul]
  apply mean_read_le
  intro l ho hl
  rw [Late.read_smul,Late.read_smul]
  have hf : Integrable (fun b => avg M f G t s l (Function.update b i s)) (birthLaw n) := by
    apply observable s (t :: l)
    intro b c h1 h2
    have h : ∀ a ∈ l, visible (Function.update b i s) a = visible (Function.update c i s) a :=
      fun a ha => update_visible i s (h2 a (List.mem_cons_of_mem _ ha))
    simp only [avg,evalMark,update_visible i s h1,update_visible i s (h2 t (List.mem_cons_self ..)),
      run_eq M f l h]
  have he (b : Fin n → ℝ) : avg M f (early i G) t s l b =
      if b i ≤ s then avg M f G t s l b else 0 := by
    by_cases hx : b i ≤ s <;> simp [avg,evalMark,early,hx]
  have ha (b : Fin n → ℝ) : avg M f (later i G) t s l b =
      if b i ≤ t then avg M f G t s l b else 0 := by
    by_cases hx : b i ≤ t <;> simp [avg,evalMark,later,hx]
  unfold Probe.read
  simp_rw [he,ha]
  exact relative i t s hs hst ht _ (integrable_avg M f G t s l) hf
    (monotone M f i G hg t s l ho hl)

end
end Secretary.Master.Posterior
