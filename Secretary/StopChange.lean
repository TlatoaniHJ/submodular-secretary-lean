import Secretary.StopMoments

/-! At a positive stop time, averaging over the core birth times
commutes with the affine update of both moments. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n : ℕ} (f : Objective n)
open Residual (birthLaw unitBirth)
open Calendar (visible visible_mono)

variable (k : ℕ) (A : Opening)

theorem counts_now (t : ℝ) (ht : 0 < t) (m : ℕ) :
    ∀ᵐ b ∂birthLaw m, counts t b t = m := by
  have h : ∀ᵐ b ∂birthLaw m, ∀ i : Fin m, b i ∈ Set.Icc (0:ℝ) 1 := by
    apply ae_all_iff.mpr
    intro i
    exact (measurePreserving_eval (fun _ => unitBirth) i).quasiMeasurePreserving.ae
      (ae_restrict_mem measurableSet_Icc)
  filter_upwards [h] with b hb
  have he : visible b (t/t) = univ := by
    ext i
    simp [div_self ht.ne',(hb i).2]
  rw [counts,he,card_univ,Fintype.card_fin]

theorem moments_nil (t : ℝ) (m : ℕ) : moments k A [] t m = (1,0) := by
  simp [moments,curve,positions]

theorem moments_first (e : Stop) (he : 0 < e.time) (m : ℕ) :
    moments k A [e] e.time m = A e m := by
  have h (F : ℝ × ℝ → ℝ) :
      curve (fun c => F (positions k A c [e])) e.time m = F (A e m) := by
    refine Eq.trans (integral_congr_ae (g := fun _ => F (A e m)) ?_) (by simp)
    filter_upwards [counts_now e.time he m] with b hb
    simp [positions,proceed,hb]
  exact Prod.ext (h Prod.fst) (h Prod.snd)

theorem moments_next (l : List Stop) (e : Stop) (hl : l ≠ []) (he : 0 < e.time) (m : ℕ) :
    moments k A (l ++ [e]) e.time m = stepPair k e m (moments k A l e.time m) := by
  let D := fun b : Fin m → ℝ => (positions k A (counts e.time b) l).1
  let X := fun b : Fin m → ℝ => (positions k A (counts e.time b) l).2
  have hd : Integrable D (birthLaw m) :=
    curve_integrable l _ (position_depends k A l Prod.fst) _ _
  have hx : Integrable X (birthLaw m) :=
    curve_integrable l _ (position_depends k A l Prod.snd) _ _
  have h (F : ℝ × ℝ → ℝ) :
      curve (fun c => F (positions k A c (l ++ [e]))) e.time m =
      ∫ b, F (stepPair k e m (D b,X b)) ∂birthLaw m := by
    apply integral_congr_ae
    filter_upwards [counts_now e.time he m] with b hb
    rw [positions_snoc _ _ _ _ _ hl,hb]
  apply Prod.ext
  · refine (h Prod.fst).trans ?_
    change (∫ b, remaining e (D b) ∂birthLaw m) =
      remaining e (∫ b, D b ∂birthLaw m)
    simp only [remaining,surv]
    rw [integral_add (hd.const_mul _) (integrable_const _),integral_const_mul]
    simp
  · refine (h Prod.snd).trans ?_
    change (∫ b, update e m (D b) (X b) ((m:ℝ)/k) ∂birthLaw m) =
      update e m (∫ b, D b ∂birthLaw m) (∫ b, X b ∂birthLaw m) ((m:ℝ)/k)
    by_cases hm : m = 0
    · simp only [update,hm,ite_true]
    simp only [update,hm,ite_false]
    rw [integral_add (hx.const_mul _) ((hd.mul_const _).div_const _),
      integral_const_mul,integral_div,integral_mul_const]

end
end Secretary.RankStop
