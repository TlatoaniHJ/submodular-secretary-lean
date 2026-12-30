import Secretary.AffineCertificate
import Secretary.AffineBand

/-! Signs and support of the real multipliers. The data have only
95 interpolation intervals, so these endpoint checks reduce in the kernel. -/
open Set
namespace Secretary.General.Enclosure.Program
open Forecast

def Supported (t : ℝ) : Prop :=
  (∀ i : Kind, 0 ≤ rho bands i.ends t) ∧
  0 ≤ rho bands Band.residual t ∧ 0 ≤ rho bands Band.scalar t ∧
  (switchTime ≤ t → rho bands Band.scalar t = 0) ∧
  (t < switchTime → rho bands Band.thinned t = 0) ∧
  (t < freeze → rho bands Band.sample650 t = 0) ∧
  (t < 3/4 → rho bands Band.sample750 t = 0)

theorem checkpoint_dates : ∀ c ∈ checkpoints,
    405 ≤ c.switch ∧ c.switch ≤ c.last ∧ c.last ≤ 750 := by
  decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem band_dates : ∀ v ∈ bands,
    v.left < v.right ∧
    (850 < v.right → v.scalar = (0,0)) ∧
    (v.left < 850 → v.thinned = (0,0)) ∧
    (v.left < 650 → v.sample650 = (0,0)) ∧
    (v.left < 750 → v.sample750 = (0,0)) := by
  decide

theorem no_weight {v : Band} {t : ℝ} {e : Ends} (h : e = (0,0)) :
    interpolate v e t = 0 := by simp [h,interpolate]

theorem support {t : ℝ} (ht : start ≤ t) : Supported t := by
  have h₀ : 0 ≤ t*10000 := mul_nonneg (start_lt.1.le.trans ht) (by norm_num)
  have hi : t ∈ Icc (tick (index t)) (edge (tick (index t))) := by
    have hh : (index t:ℝ) ≤ t*10000 := Nat.floor_le h₀
    have hr : t*10000 < (index t:ℝ)+1 := Nat.lt_floor_add_one _
    unfold edge tick
    constructor <;> linarith
  cases hf : bands.find? (fun v => v.contains (index t)) with
  | none =>
    have hz (e : Band → Ends) (h : e ⟨0,1,(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)⟩ = (0,0)) :
        rho bands e t = 0 := by
      simp only [rho,lookup,hf,Option.getD_none]
      exact no_weight h
    exact ⟨fun i => le_of_eq (hz i.ends (by cases i <;> rfl)).symm,
      le_of_eq (hz Band.residual rfl).symm,le_of_eq (hz Band.scalar rfl).symm,
      fun _ => hz _ rfl,fun _ => hz _ rfl,fun _ => hz _ rfl,fun _ => hz _ rfl⟩
  | some v =>
    obtain ⟨hv,hs,hh,hu,hw⟩ := band_dates v (List.mem_of_find?_eq_some hf)
    have hc := List.find?_some hf
    have hmem := band_mem hc hi
    have hl : (v.left:ℝ)/1000 ≤ t := hmem.1
    have hr : t < (v.right:ℝ)/1000 := by
      have h' := (of_decide_eq_true hc).2
      have h₂ : (index t:ℝ)+1 ≤ v.right*10 := by exact_mod_cast Nat.succ_le_of_lt h'
      have h₃ : t*10000 < (index t:ℝ)+1 := Nat.lt_floor_add_one _
      linarith
    simp only [Supported,rho,lookup,hf,Option.getD_some]
    refine ⟨fun _ => interpolate_pos _ hv hmem,interpolate_pos _ hv hmem,
      interpolate_pos _ hv hmem,?_,?_,?_,?_⟩
    · intro h
      unfold switchTime at h
      exact no_weight (hs (by exact_mod_cast (show (850:ℝ) < v.right by linarith)))
    · intro h
      unfold switchTime at h
      exact no_weight (hh (by exact_mod_cast (show (v.left:ℝ) < 850 by linarith)))
    · intro h
      unfold freeze at h
      exact no_weight (hu (by exact_mod_cast (show (v.left:ℝ) < 650 by linarith)))
    · intro h
      exact no_weight (hw (by exact_mod_cast (show (v.left:ℝ) < 750 by linarith)))

end Secretary.General.Enclosure.Program
