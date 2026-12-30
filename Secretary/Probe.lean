import Secretary.ExpectedRank
import Secretary.InitialRank

/-! Statistics with a separate sampling horizon. A statistic may
depend on a finite record of ordered purchases, the currently visible
elements and the elements born by the sampling horizon. The record
and sampling horizon have no effect on purchases. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Master
open Calendar Payments Residual Coupling
noncomputable section

abbrev Probe (n : ℕ) := Items n → Items n → Items n → ℝ

/-- A finite statistic of ordered labels. In particular it cannot
depend on any ring time not encoded in the order of purchases. -/
class Recorder (n : ℕ) (α : Type) where
  finite : Finite α
  save : Log n → α
  congr : ∀ L D, L.map Prod.snd = D.map Prod.snd → save L = save D

instance (n : ℕ) : Recorder n (Items n) where
  finite := inferInstance
  save := bought
  congr _ _ h := by simp only [bought,h]

@[simp] theorem save_bought {n : ℕ} (L : Log n) :
    Recorder.save L = (bought L : Items n) := rfl

abbrev Measurement (n : ℕ) (α : Type) := α → Items n → Items n → ℝ

namespace Probe
variable {n m : ℕ} (M : Constraint n) (f : Objective n)
variable {α : Type} [Recorder n α] (g : Measurement n α)
variable (t s : ℝ) (l : List ℝ) (b : Fin n → ℝ)

def evalMark (w : Marks n l) :=
  g (Recorder.save (run M f (visible b) l ∅ w)) (visible b s) (visible b t)

def avg := (∑ w, evalMark M f g t s l b w) / (Fintype.card (Marks n l) : ℝ)

def read := ∫ b, avg M f g t s l b ∂birthLaw n

theorem bounded_probe : ∃ B : ℝ, ∀ A U S, ‖g A U S‖ ≤ B := by
  classical
  let : Fintype α := @Fintype.ofFinite α (Recorder.finite (n := n))
  let : Nonempty α := ⟨Recorder.save (n := n) []⟩
  let r (p : α × Items n × Items n) := ‖g p.1 p.2.1 p.2.2‖
  obtain ⟨p,_,hp⟩ := univ.exists_max_image r univ_nonempty
  exact ⟨r p,fun A U S => hp (A,U,S) (mem_univ _)⟩

theorem avg_bound {B : ℝ} (h : ∀ A U S, ‖g A U S‖ ≤ B) :
    ‖avg M f g t s l b‖ ≤ B := by
  have hb := (norm_nonneg _).trans (h (Recorder.save (n := n) []) ∅ ∅)
  unfold avg
  by_cases hc : Fintype.card (Marks n l) = 0
  · simpa [hc]
  rw [norm_div,Real.norm_natCast]
  apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hc)).mpr
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (s := univ) (g := fun _ => B)
    (fun w _ => show ‖evalMark M f g t s l b w‖ ≤ B from h _ _ _)).trans
  simp [mul_comm]

theorem read_bound {B : ℝ} (h : ∀ A U S, ‖g A U S‖ ≤ B) :
    ‖read M f g t s l‖ ≤ B :=
  mean_norm fun b => avg_bound M f g t s l b h

theorem integrable_avg : Integrable (avg M f g t s l) (birthLaw n) := by
  apply observable s (t :: l)
  intro b c hs hl
  have h : ∀ a ∈ l, visible b a = visible c a :=
    fun a ha => hl a (List.mem_cons_of_mem _ ha)
  simp only [avg,evalMark,hs,hl t (List.mem_cons_self ..),run_eq M f l h]

theorem same_data {t t' s s' : ℝ} {u v : Fin m → ℝ} {b c : Fin n → ℝ}
    (h : view s u b = view s' v c) (ht : visible b t = visible c t') :
    avg M f g t s (rings (schedule u) s) b =
      avg M f g t' s' (rings (schedule v) s') c := by
  obtain ⟨hs,hi,I,h₁,h₂⟩ := view_data h
  rw [h₁,h₂]
  obtain ⟨e,he⟩ := same_labels M f _ _ b c hi I
  unfold avg
  rw [Fintype.card_congr e,← Equiv.sum_comp e (evalMark M f g t' s' _ c)]
  congr 1
  apply sum_congr rfl
  intro w _
  simp only [evalMark,ht,hs,Recorder.congr (α := α) _ _ (he w ∅)]

theorem measurable_avg {Ω : Type} [MeasurableSpace Ω]
    {t s : Ω → ℝ} {u : Ω → Fin m → ℝ} {b : Ω → Fin n → ℝ}
    (ht : Measurable t) (hs : Measurable s) (hu : Measurable u) (hb : Measurable b) :
    Measurable (fun ω => avg M f g (t ω) (s ω) (rings (schedule (u ω)) (s ω)) (b ω)) := by
  let q := fun ω => (view (s ω) (u ω) (b ω), fun j => decide (b ω j ≤ t ω))
  have hq : Measurable q := (measurable_view hs hu hb).prodMk
    (Measurable.of_eval fun j => Arrival.measurable_decision
      (measurableSet_le ((measurable_pi_apply j).comp hb) ht))
  let G := fun ω => avg M f g (t ω) (s ω) (rings (schedule (u ω)) (s ω)) (b ω)
  have hf : G.FactorsThrough q := by
    intro x y h
    apply same_data M f g (congrArg Prod.fst h)
    ext i
    simpa [q] using congrFun (congrArg Prod.snd h) i
  let F := Function.extend q G (fun _ => 0)
  have he : (fun ω => F (q ω)) = G := funext (hf.extend_apply _)
  change Measurable G
  rw [← he]
  exact (measurable_of_countable F).comp hq

end Probe
end
end Secretary.Master
