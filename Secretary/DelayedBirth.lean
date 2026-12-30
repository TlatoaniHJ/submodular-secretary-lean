import Secretary.Freeze
import Secretary.ProbeDrift

/-! Posterior bound under the actual master-clock law. A nonnegative
weight supported on states where i is unpurchased, and nondecreasing
when i is deleted from visibility, gives an early-birth probability
of at most t after weighting. -/
open Finset MeasureTheory ProbabilityTheory SubmodularSecretary
namespace Secretary.Master.Probe
open Calendar Payments Residual Coupling Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)

variable (i : Fin n) (G : Value n)

def current : Probe n := fun A U _ => G A U

def sampled : Probe n := fun A U S => if i ∈ S then G A U else 0

theorem later_visible (b : Fin n → ℝ) {r q : ℝ} (hr : r ≤ q) (v : ℝ) :
    visible (Function.update b i q) v = visible (Function.update b i r) v ∨
    visible (Function.update b i q) v = (visible (Function.update b i r) v).erase i := by
  by_cases h : q ≤ v
  · left
    ext j
    by_cases hj : j = i
    · simp [hj,h,hr.trans h]
    · simp [hj]
  · right
    ext j
    by_cases hj : j = i <;> simp [hj,h]

structure Stable : Prop where
  nonneg : ∀ A U, 0 ≤ G A U
  vanish : ∀ A U, i ∈ A → G A U = 0
  delete : ∀ A U, A ⊆ U → M.indep A = true → i ∉ A → G A U ≤ G A (U.erase i)

theorem later_avg (hg : Stable M i G) (t s : ℝ) (l : List ℝ)
    (ho : l.Pairwise (· ≤ ·)) (hl : ∀ v ∈ l, v ≤ s) (b : Fin n → ℝ) :
    Monotone (fun r => avg M f (current G) t s l (Function.update b i r)) := by
  intro r q hr
  let c := Function.update b i r
  let d := Function.update b i q
  have hd := later_visible i b hr
  obtain ⟨π,hπ⟩ := delay M f i (visible c) (visible d) (visible_mono _) hd l ∅ ho
    (fun _ _ => empty_subset _) M.empty
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Equiv.sum_comp π]
  apply sum_le_sum
  intro w _
  let L := run M f (visible c) l ∅ (π w)
  let D := run M f (visible d) l ∅ w
  change G (bought L) (visible c s) ≤ G (bought D) (visible d s)
  by_cases hi : i ∈ bought L
  · rw [hg.vanish _ _ hi]
    exact hg.nonneg _ _
  have he : L = D := sync.agree i (hπ w) hi
  rw [← he]
  rcases hd s with h|h
  · exact le_of_eq (congrArg (G (bought L)) h.symm)
  · obtain ⟨ha,hI⟩ := state M f l s c (π w) ho hl
    rw [show visible d s = (visible c s).erase i from h]
    exact hg.delete _ _ ha hI hi

theorem sampled_avg (t s : ℝ) (l : List ℝ) (b : Fin n → ℝ) :
    avg M f (sampled i G) t s l b = if b i ≤ t then avg M f (current G) t s l b else 0 := by
  by_cases h : b i ≤ t <;> simp [avg,evalMark,sampled,current,h]

theorem posterior (hg : Stable M i G) (t s : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    mean M f (sampled i G) t s ≤ t * mean M f (current G) t s := by
  rw [← mean_smul]
  apply mean_read_le
  intro l ho hl
  have he : read M f (t • current G) t s l = t * read M f (current G) t s l := by
    simp only [read,avg,evalMark,Pi.smul_apply,smul_eq_mul,← mul_sum,mul_div_assoc,
      integral_const_mul]
  rw [he]
  unfold read
  simp_rw [sampled_avg]
  exact birth_bound i t ht _ (integrable_avg M f (current G) t s l)
    (frozen M f (current G) i t s l) (later_avg M f i G hg t s l ho hl)

end
end Secretary.Master.Probe
