import Secretary.ForecastCoins
import Secretary.ForecastCaps

/-! Sampling with one probability inside an optimum and another outside.
The deviation from the bilinear lower bound is separately concave. -/
open Finset SubmodularSecretary
namespace Secretary.General.Forecast
noncomputable section
variable {n : ℕ} {f : Objective n} {d : Fin n → ℝ} {A B C D J K U : Items n} {i : Fin n}

variable {O : Items n} {x y : ℝ}

def H (f : Objective n) (d : Fin n → ℝ) (O : Items n) (y x : ℝ) :=
  select O.toList y (select (univ \ O).toList x (sample f d)) ∅

def slack (f : Objective n) (d : Fin n → ℝ) (O : Items n) (y x : ℝ) :=
  H f d O y x - y * (1-x) * f O

theorem H_nonneg (hf : Nonnegative f) (hd : Caps f O d)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ H f d O y x := by
  unfold H
  apply le_trans (select_const O.toList y 0 ∅).symm.le
  apply select_mono hy
  intro X _ _
  apply le_trans (select_const (univ \ O).toList x 0 X).symm.le
  exact select_mono hx (fun Y _ _ => sample_nonneg hf hd Y)

theorem H_cap (hf : Normalized f) (hd : Caps f O d)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    H f d O y x ≤ y * f O := by
  let g := fun X : Items n => ∑ i ∈ X, d i
  have he : select O.toList y g ∅ = y * f O := by
    simp only [g,select_additive (A := ∅) (nodup_toList O) (by simp),sum_empty,
      zero_add,toList_toFinset,hd.shares.total]
  apply le_trans _ he.le
  apply select_mono hy
  intro X _ _
  apply le_trans _ (select_const (univ \ O).toList x (g X) X).le
  apply select_mono hx
  intro Y hX hY
  apply le_trans (sample_cap hf d Y)
  apply le_of_eq
  symm
  apply sum_subset hX
  intro i hi hi'
  have hh := hY hi
  rw [toList_toFinset] at hh
  exact hd.outside i (mem_sdiff.mp ((mem_union.mp hh).resolve_left hi')).2

theorem H_zero (hf : Normalized f) (hd : Caps f O d)
    (hy : y ∈ Set.Icc (0:ℝ) 1) : H f d O y 0 = y * f O := by
  apply le_antisymm (H_cap hf hd hy ⟨le_rfl,zero_le_one⟩)
  let g := fun X : Items n => ∑ i ∈ X, d i
  have he : select O.toList y g ∅ = y * f O := by
    simp only [g,select_additive (A := ∅) (nodup_toList O) (by simp),sum_empty,
      zero_add,toList_toFinset,hd.shares.total]
  rw [← he]
  apply select_mono hy
  intro X _ hx
  rw [empty_union,toList_toFinset] at hx
  rw [select_zero,sample_on hf hd hx]

theorem slack_in (hs : Submodular f) (hd : Caps f O d) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    Chords (fun y => slack f d O y x) := by
  intro p q r hp hq hr hle
  have h : mix r (H f d O p x) (H f d O q x) ≤ H f d O (mix r p q) x :=
    select_chords (select_submodular (sample_submodular hs hd.nonneg) _ hx)
      (nodup_toList O) ∅ hp hq hr hle
  unfold slack mix at *
  linarith only [h]

theorem slack_out (hs : Submodular f) (hd : Caps f O d) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    Chords (slack f d O y) := by
  intro p q r hp hq hr hle
  have h : mix r (H f d O y p) (H f d O y q) ≤ H f d O y (mix r p q) :=
    select_pointwise (F := fun x => select (univ \ O).toList x (sample f d))
      (fun B => select_chords (sample_submodular hs hd.nonneg) (nodup_toList _) B)
      O.toList ∅ hy hp hq hr hle
  unfold slack mix at *
  linarith only [h]

theorem slack_range (hf : Normalized f) (hn : Nonnegative f) (hs : Submodular f)
    (hd : Caps f O d) (hy : y ∈ Set.Icc (0:ℝ) 1) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ slack f d O y x ∧ slack f d O y x ≤ y*x*f O := by
  have h := slack_out hs hd hy (p := 0) (q := 1) ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩
    hx zero_le_one
  have hp := mul_nonneg hx.1 (H_nonneg hn hd hy ⟨zero_le_one,le_rfl⟩)
  simp only [mix,slack,H_zero hf hd hy,mul_zero,zero_add,mul_one] at h
  unfold slack
  constructor
  · linarith only [h,hp]
  · linarith only [H_cap hf hd hy hx]

theorem Chords.right {g : ℝ → ℝ} (h : Chords g) (h₁ : 0 ≤ g 1)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    (1-y)*g x ≤ (1-x)*g y := by
  have hp := sub_pos.mpr (hxy.trans_lt hy)
  let r := (y-x)/(1-x)
  have hr : r ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hxy) hp.le,(div_le_one hp).mpr (by linarith)⟩
  have he : mix r x 1 = y := by unfold mix r; field_simp; ring
  have hh := h ⟨hx,hxy.trans hy.le⟩ ⟨zero_le_one,le_rfl⟩ hr (hxy.trans hy.le)
  rw [he] at hh
  have hu : (1-r)*g x ≤ g y := (le_add_of_nonneg_right (mul_nonneg hr.1 h₁)).trans hh
  have hv := mul_le_mul_of_nonneg_left hu hp.le
  rw [← mul_assoc,show (1-x)*(1-r) = 1-y by unfold r; field_simp; ring] at hv
  exact hv

theorem Chords.left {g : ℝ → ℝ} (h : Chords g) (h₀ : 0 ≤ g 0)
    (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    x*g y ≤ y*g x := by
  have hp := hx.trans_le hxy
  have hr : x/y ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg hx.le hp.le,(div_le_one hp).mpr hxy⟩
  have hh := h ⟨le_rfl,zero_le_one⟩ ⟨hp.le,hy⟩ hr hp.le
  rw [show mix (x/y) 0 y = x by simp [mix,hp.ne']] at hh
  have hu : x/y*g y ≤ g x :=
    (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hr.2) h₀)).trans hh
  have hv := mul_le_mul_of_nonneg_left hu hp.le
  rwa [← mul_assoc,mul_div_cancel₀ _ hp.ne'] at hv

end
end Secretary.General.Forecast
