import Secretary.PartitionExtract
import Secretary.Histogram

/-! Reduction of timed partition hardness to a finite layered instance.
The layer profiles only occur inside pointwise inequalities. Decisions as
functions of the seed or times need no extra measurability hypothesis. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Partition
open _root_.Secretary.Partition.Dyadic
noncomputable section

/-- Data required at a fixed tolerance, for a fixed directed matrix of
layer weights. The finite prior and offline choices precede the policy.
W bounds all label weights independently of the random instance. -/
structure Layers (δ : ℝ) (l m : ℕ) (A : Kernel m) where
  n : ℕ
  c : Parts n
  Ticket : Type
  [finite : Fintype Ticket]
  w : Ticket → ℝ
  nonneg : ∀ i, 0 ≤ w i
  mass : ∑ i, w i = 1
  f : Ticket → Objective n
  cut : ∀ i, CutSum (f i)
  S : Ticket → Items n
  legal : ∀ i, Feasible c (S i)
  offline : 1 - δ ≤ ∑ i, w i * f i (S i)
  W : Fin m → Fin n → ℝ
  small : ∀ i, energy (W i) + (total (W i))^2/l ≤ δ
  online : ∀ (Ω : Type) (P : TimedPolicy Ω n), Legal c P → ∀ (s : Ω) (t : Fin n → ℝ), Function.Injective t →
    (∀ i, 0 ≤ t i ∧ t i < 1) →
    ∃ X : Ticket → Fin m → Fin l → ℝ,
      (∀ a i j, 0 ≤ X a i j ∧ X a i j ≤ histogram l (W i) t j) ∧
      (∑ a, w a * average (fun i => total (X a i))) ≤ 1 / Real.exp 1 + δ ∧
      mixedPayoff f w P (s,t) ≤ (∑ a, w a * revenue A (X a)) + δ

attribute [instance] Layers.finite

def Construction : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ l : ℕ, 0 < l ∧ 1/(l:ℝ) ≤ δ ∧
    ∀ (m : ℕ) (A : Kernel m), 0 < m → forward A → bill A (fun _ _ => 1) = 1 →
      Nonempty (Layers δ l m A)

theorem tangent_at_cutoff : tangent (1/Real.exp 1) (1/Real.exp 1) = bound := by
  have hh := Real.exp_pos 1
  unfold tangent bound
  field_simp
  ring

theorem upper_of_construction (h : Construction) : UpperBound := by
  classical
  intro ε he
  let δ := ε/(8+ε)
  have hd : 0 < δ := by unfold δ; positivity
  have hs : (7+ε)*δ < ε := by
    have hh : (8+ε)*δ = ε := by unfold δ; field_simp
    linarith
  obtain ⟨l,hl,hr,hA⟩ := h δ hd
  obtain ⟨m,A,hm,hf,hb,hk⟩ := normalized_kernel l hl
  obtain ⟨D⟩ := hA m A hm hf hb
  refine ⟨D.n,D.c,univ.image D.f,?_,?_⟩
  · intro f hmem
    obtain ⟨i,_,rfl⟩ := mem_image.mp hmem
    obtain ⟨ha,hc,hd'⟩ := cut_properties (D.cut i)
    exact ⟨ha,hc,hd',D.cut i⟩
  intro Ω ms μ hμ P hp hlegal
  let p := 1/Real.exp 1
  have hp0 : 0 ≤ p := by unfold p; positivity
  have hp1 : p ≤ 1 := (div_le_one (Real.exp_pos 1)).mpr (Real.one_le_exp_iff.mpr (by norm_num))
  have hpoint (s : Ω) (t : Fin D.n → ℝ) (ht : Function.Injective t)
      (hj : ∀ i, 0 ≤ t i ∧ t i < 1) :
      mixedPayoff D.f D.w P (s,t) ≤ (bound + 3*δ) + 3 * envelope l D.W t := by
    obtain ⟨X,hX,hmass,ho⟩ := D.online Ω P hlegal s t ht hj
    have hh := mixed_revenue A p hp1 (hk p hp0 hp1) D.w D.nonneg D.mass X
      (fun i => histogram l (D.W i) t) hX hmass
    change _ ≤ tangent p (p+δ) + 1/(l:ℝ) + 3 * envelope l D.W t at hh
    have htang : tangent p (p+δ) = bound + (1-p)*δ := by
      rw [← tangent_at_cutoff]
      unfold tangent p
      ring
    rw [htang] at hh
    linarith only [hh,hr,ho,mul_nonneg hp0 hd.le]
  have he' := aggregate_bound μ hl hm D.W D.small _ (mixed_integrable D.f D.w μ P hp) hpoint
  obtain ⟨i,O,hi⟩ := extract D.c D.f D.w μ P he hd hs D.cut D.nonneg hp D.S D.legal
    D.offline (by linarith only [he'])
  exact ⟨D.f i,mem_image_of_mem _ (mem_univ i),O,hi⟩

end
end Secretary.Partition
