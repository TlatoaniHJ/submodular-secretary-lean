import Secretary.RingPrefixInsertion
import Secretary.BatchDraw

/-! The forward equation for a counted refresh before the freeze.
The joint observable can depend on the full birth vector. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open SubmodularSecretary
open scoped Classical ENNReal
variable {n : ℕ}
open Finset
variable (M : Constraint n) (f : Objective n)


open Residual (birthLaw)
open Master.History (batch batch_apply replaceAfter replace_meas replace_one unit_draws batch_start)
open Master.History.Cube (normal average equation)

variable (S : Items n) (q : State n) (b : Fin n → ℝ)
variable (s t : ℝ) (X : (Fin n → ℝ) → ℝ)

def refreshDrift (v : ℝ) (c : Fin n → ℝ) :=
  ∑ i ∈ choices M f (General.visible S c v) q,
    (X (Function.update c i v) - X c) * speed v

def earlyAverage :=
  ∫ u, X (batch b (choices M f S q) s t u) ∂birthLaw n

def batchDrift :=
  ∫ u, refreshDrift M f S q X t (batch b (choices M f S q) s t u) ∂birthLaw n

theorem visible_batch_at {v : ℝ} {G : Items n}
    (hs : start ≤ s) (h : s ≤ v) (hv : v ≤ freeze) (hb : ∀ i ∈ S, b i ≤ s)
    {u : Fin n → ℝ} (hu : ∀ i, u i ∈ Icc (0:ℝ) 1) :
    General.visible S (batch b G s v u) v = S := by
  apply Finset.filter_true_of_mem
  intro i hi
  rw [batch_apply,horizon,min_eq_left hv]
  split
  · exact mul_le_of_le_one_right ((start_lt.1.le.trans hs).trans h) (hu i).2
  · exact (hb i hi).trans h

theorem early_normal {v : ℝ} (hs : start ≤ s) (h : s < v) (hv : v ≤ freeze)
    (hb : ∀ i ∈ S, b i ≤ s) :
    normal (fun w => X (replaceAfter b (choices M f S q) s w)) v =
      batchDrift M f S q b s v X := by
  apply integral_congr_ae
  filter_upwards [unit_draws n] with u hu
  let G := choices M f S q
  rw [refreshDrift,visible_batch_at S b s hs h.le hv hb hu]
  rw [← Finset.sum_filter_of_ne (p:=fun i => i ∈ G)]
  · simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
    apply Finset.sum_congr rfl
    intro i hi
    rw [replace_one b G s v u i h,ite_eq_left hi]
    simp only [speed,horizon,min_eq_left hv,div_eq_mul_inv,batch,G]
  · intro i _ hn
    by_contra hh
    rw [replace_one b G s v u i h,ite_eq_right hh] at hn
    exact hn (by simp [batch,G])

theorem early_equation {B : ℝ} (hs : start ≤ s) (h : s ≤ t) (ht : t ≤ freeze)
    (hb : ∀ i ∈ S, b i ≤ s) (hm : Measurable X) (hB : ∀ c, ‖X c‖ ≤ B) :
    IntervalIntegrable (fun v => batchDrift M f S q b s v X) volume s t ∧
      earlyAverage M f S q b s t X - X b =
        ∫ v in s..t, batchDrift M f S q b s v X := by
  let G := choices M f S q
  let F := fun w => X (replaceAfter b G s w)
  have hm' : Measurable F :=
    hm.comp (replace_meas G measurable_const measurable_const measurable_id)
  have hs' := start_lt.1.trans_le hs
  obtain ⟨hi,he⟩ := equation hs' h (ht.trans freeze_lt.le) hm' (B:=B) (fun _ => hB _)
  have heq : normal F =ᵐ[volume.restrict (Set.uIoc s t)]
      fun v => batchDrift M f S q b s v X := by
    rw [Set.uIoc_of_le h]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    exact early_normal M f S q b s X hs hv.1 (hv.2.trans ht) hb
  have h₀ : average F s = X b := by
    have hpre : (fun u => X (batch b G s s u)) =ᵐ[birthLaw n] fun _ => X b := by
      filter_upwards [unit_draws n] with u hu
      rw [batch_start b G s hs' hu]
    change (∫ u, X (batch b G s s u) ∂birthLaw n) = _
    rw [integral_congr_ae hpre]
    simp
  rw [h₀] at he
  exact ⟨hi.congr_ae heq,he.trans (intervalIntegral.integral_congr_ae_restrict heq)⟩

variable {M f S} {m : Data n} {out V : Items n}

/-- Both refresh scans use the same nominations as the replay at
the positive set, including after an arbitrary number of late rings. -/
theorem scan_choices (h : Sound M f m S out) (e : Fin n)
    (hv : m.purchases ⊆ V) (hV : V ⊆ S) :
    ((Arrival.nominees m.purchases V (reply f m S out e)).run M (insert e S)).1 =
      choices M (zeroed f) V (m.purchases,m.positive) := by
  have h₁ := hV.trans (Finset.subset_insert e S)
  have h₂ := Arrival.nominees_ext M (h.subset.trans (Finset.subset_insert e S)) h₁
    (u:=reply f m S out e) (v:=fun i => zeroed f (insert i m.positive))
    (fun i hi => reply_current h e (Finset.sdiff_subset_sdiff h₁ Finset.Subset.rfl hi))
  rw [h₂]
  unfold choices
  congr 1
  exact (Arrival.nominees_ext M hv Finset.Subset.rfl (fun _ _ => rfl)).symm

def earlyRow (m : Data n) (e : Fin n) := fun i => m.coins.1 (e,.inl i)

theorem counted_batch (h : Sound M f m S out) (e : Fin n) (hs : m.previous < freeze) :
    early m e t
      ((Arrival.nominees m.purchases S (reply f m S out e)).run M (insert e S)).1 =
        batch m.birth (choices M (zeroed f) S (m.purchases,m.positive)) m.previous
          (horizon t) (earlyRow m e) := by
  rw [scan_choices h e h.subset Finset.Subset.rfl]
  ext i
  simp [early,batch_apply,earlyRow,hs]
  congr 1

theorem beforeTests_early (h : Sound M f m S out) (e : Fin n)
    (hs : m.previous < freeze) (ht : t ≤ freeze) :
    beforeTests M m S e t (reply f m S out e) =
      batch m.birth (choices M (zeroed f) S (m.purchases,m.positive)) m.previous
        t (earlyRow m e) := by
  simp only [beforeTests,refreshed,Test.run_bind,ite_eq_right ht.not_gt,Test.run]
  rw [counted_batch t h e hs,horizon,min_eq_left ht]

end
end Secretary.General.Forecast.Rings
