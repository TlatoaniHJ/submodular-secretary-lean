import SubmodularSecretary.TwoPickData

/-! Check the 56 box duals for the budget-two schedule against the
actual row functions. Nonpositive dual prices and the box correction
allow the certificate to have nonzero residuals. -/
namespace SubmodularSecretary.GeneralEveryK
open Finset

def dualVector (I : Finset (Fin 10)) : Fin 41 → ℚ :=
  let d := (dualData.lookup I).getD []
  fun i => -(((d.lookup i.val).getD (basePrices.getD i 0) : ℕ) : ℚ) / 10^12

def certifiedDual (I : Finset (Fin 10)) (y : Fin 41 → ℚ) : Prop :=
  (∀ i, y i ≤ 0) ∧
  3734/10000 ≤ (∑ i, (twoPickRowAt i.val).rhs * y i) +
    ∑ j, sourceUpper 2 I j * min 0 (sourceCost 2 I twoPickP2 twoPickClasses2 j -
      ∑ i, (twoPickRowAt i.val).form 2 I j * y i)

instance (I : Finset (Fin 10)) (y : Fin 41 → ℚ) : Decidable (certifiedDual I y) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Finite rational verification for every possible subset of the top ten. -/
theorem all_duals : ∀ I : Finset (Fin 10), I.card ≤ 2 → certifiedDual I (dualVector I) := by
  native_decide

theorem twoPickLP2 : TwoPickLPBounds 2
    (fun r => (twoPickP2.getD r 0 : ℝ))
    (fun r m H => (classAlpha twoPickClasses2 r m H : ℝ))
    (fun r m H => (classBeta twoPickClasses2 r m H : ℝ)) (3734/10000) := by
  intro I hI x hx
  obtain ⟨hy,hc⟩ := all_duals I hI
  have hd := box_dual_bound
    (fun (i : Fin 41) (j : Fin 40) => ((twoPickRowAt i.val).form 2 I j : ℝ))
    (fun i => ((twoPickRowAt i.val).rhs : ℝ)) (fun i => (dualVector I i : ℝ))
    (fun j => (sourceCost 2 I twoPickP2 twoPickClasses2 j : ℝ))
    (fun j => (sourceUpper 2 I j : ℝ)) x (fun i => by exact_mod_cast hy i)
    (TwoPickFeasible.point_nonneg 2 I x hx) (TwoPickFeasible.point_upper 2 I x hx)
    (fun i => TwoPickFeasible.row_bound 2 I x hx (twoPickRowAt i.val))
  rw [← sourceCost_eval 2 I twoPickP2 twoPickClasses2 x]
  refine le_trans ?_ hd
  have hh := (Rat.cast_le (K := ℝ)).mpr hc
  simpa only [Rat.cast_add,Rat.cast_sum,Rat.cast_mul,Rat.cast_min,Rat.cast_zero,
    Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat] using hh

end SubmodularSecretary.GeneralEveryK
