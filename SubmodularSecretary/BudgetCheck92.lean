import SubmodularSecretary.BudgetCheck

/-! The same price policy with a different reserve and a finer release
grid extends the bound to every budget from 92. The release nodes are
rounded up to millionths and clipped at the horizon. All inequalities
for the individual nodes are checked by kernel reduction. -/
namespace SubmodularSecretary.PoissonPrices

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- Closed rational certificate for K=92, checked in the kernel. -/
theorem costUpper_check_92 : overshootUpper (15617/250) 87 180 ≤ (4069/1000000) := by
  decide +kernel

theorem costUpper_bound_92 : overshoot ((15617/250) : ℝ) 87 ≤ ((4069/1000000) : ℝ) := by
  have h := overshootUpper_sound (15617/250) (by norm_num) 87 180 (by norm_num)
  have hc : (overshootUpper (15617/250) 87 180 : ℝ) ≤ (((4069/1000000) : ℚ) : ℝ) :=
    Rat.cast_le.mpr costUpper_check_92
  push_cast at h hc
  exact h.trans hc

def uniformReleaseData92 : List ℚ :=
  [36254/1000000, 51510/1000000, 64988/1000000, 77624/1000000, 89749/1000000, 101524/1000000,
   113041/1000000, 124357/1000000, 135514/1000000, 146539/1000000, 157453/1000000, 168273/1000000,
   179012/1000000, 189679/1000000, 200282/1000000, 210830/1000000, 221327/1000000, 231779/1000000,
   242189/1000000, 252561/1000000, 262898/1000000, 273204/1000000, 283480/1000000, 293729/1000000,
   303952/1000000, 314151/1000000, 324328/1000000, 334484/1000000, 344621/1000000, 354739/1000000,
   364839/1000000, 374923/1000000, 384992/1000000, 395045/1000000, 405085/1000000, 415111/1000000,
   425124/1000000, 435126/1000000, 445115/1000000, 455094/1000000, 465061/1000000, 475019/1000000,
   484967/1000000, 494905/1000000, 504835/1000000, 514755/1000000, 524668/1000000, 534572/1000000,
   544469/1000000, 554358/1000000, 564239/1000000, 574114/1000000, 583982/1000000, 593844/1000000,
   603699/1000000, 613548/1000000, 623392/1000000, 633229/1000000, 643061/1000000, 652887/1000000,
   662709/1000000, 672525/1000000, 679/1000, 679/1000, 679/1000, 679/1000,
   679/1000, 679/1000, 679/1000, 679/1000, 679/1000, 679/1000,
   679/1000, 679/1000, 679/1000, 679/1000, 679/1000, 679/1000,
   679/1000, 679/1000, 679/1000, 679/1000, 679/1000, 679/1000,
   679/1000, 679/1000, 679/1000]

/-- Closed exact check for all 87 release nodes of the K=92 row. -/
theorem uniformRelease_check_92 : ∀ i : Fin 87,
    let u := uniformReleaseData92[i.val]?.getD 0
    0 ≤ u ∧ u ≤ (679/1000) ∧
      (u = (679/1000) ∨ poissonCdfUpper (92*u) (i.val+1) 180 + (expLower u 20)⁻¹ ≤ 1) := by
  decide +kernel

theorem uniformRelease_monotone_92 : Monotone (fun i : Fin 87 =>
    uniformReleaseData92[i.val]?.getD 0) := by
  unfold Monotone
  decide +kernel

def gridUpper92 : ℚ := (3602/1000000)

/-- Closed finite grid check for K=92. This is the only use of native evaluation for this row. -/
theorem uniformGrid_check_92 :
    certifiedReleaseGrid 92 5 144 (1/25) (679/1000)
      (fun i => uniformReleaseData92[i.val]?.getD 0) (10^18) 20 (10^18) ≤ gridUpper92 := by
  native_decide

/-- Closed kernel-checked mixed-ratio arithmetic for K=92. -/
theorem uniformRatio_check_92 : (32337/100000) ≤
    (367/1000 : ℚ)/(367/1000+(4069/1000000)) *
      (rationalMainLower (1/25) (679/1000) 20-gridUpper92-1/10^30) := by
  decide +kernel

def certificateRow92 : CertificateRow :=
  ⟨92, 32337/100000, 1/25, 679/1000, 5, .uniform⟩

theorem certificateRow92_valid : certificateRow92.parameters.Valid 92 := by
  norm_num [certificateRow92, CertificateRow.parameters, Parameters.Valid]

theorem certificateRow92_cost : cost certificateRow92.parameters 92 ≤ (4069/1000000 : ℝ) := by
  convert costUpper_bound_92 using 1
  norm_num [cost, certificateRow92, CertificateRow.parameters]

/-- Numerical integral bound for the additional K=92 row. Uses the closed finite check `uniformGrid_check_92`. -/
theorem certificateRow92_crossingIntegral :
    crossingIntegral certificateRow92.parameters 92 ≤ (gridUpper92 : ℝ) := by
  let q := certificateRow92.parameters
  let u : Fin 87 → ℚ := fun i => uniformReleaseData92[i.val]?.getD 0
  have hcert (i : Fin 87) : 0 ≤ u i ∧ (u i = 679/1000 ∨
      poissonCdfUpper (92*u i) (i.val+1) 180 + (expLower (u i) 20)⁻¹ ≤ 1) :=
    ⟨(uniformRelease_check_92 i).1, (uniformRelease_check_92 i).2.2⟩
  have h := crossingIntegral_le_releaseGrid q 92 certificateRow92_valid rfl 144 (by norm_num)
    (1/25) (679/1000) (by norm_num [q, certificateRow92, CertificateRow.parameters])
    (by norm_num [q, certificateRow92, CertificateRow.parameters])
    u uniformRelease_monotone_92 180 20 (by norm_num) (by norm_num) hcert
    (10^18) 20 (by norm_num) (by norm_num)
  have hceil : (fastReleaseGridUpper 92 5 144 (1/25) (679/1000) u (10^18) 20 : ℝ) ≤
      (certifiedReleaseGrid 92 5 144 (1/25) (679/1000) u (10^18) 20 (10^18) : ℝ) :=
    Rat.cast_le.mpr (fastReleaseGridUpper_le_certifiedReleaseGrid 92 5 144
      (1/25) (679/1000) (by norm_num) u (10^18) 20 (10^18) (by norm_num))
  have hfinite : (certifiedReleaseGrid 92 5 144 (1/25) (679/1000) u (10^18) 20 (10^18) : ℝ) ≤
      (gridUpper92 : ℝ) := Rat.cast_le.mpr uniformGrid_check_92
  exact h.trans (hceil.trans hfinite)

theorem certificateRow92_ratio : (32337/100000 : ℝ) ≤
    mixedRatio certificateRow92.parameters 92 (367/1000) (4069/1000000) gridUpper92 := by
  have h := mixedRatio_ge_rational_certificate certificateRow92.parameters 92 certificateRow92_valid
    (by norm_num) (1/25) (679/1000) (4069/1000000) gridUpper92 (32337/100000)
    (by norm_num [certificateRow92, CertificateRow.parameters])
    (by norm_num [certificateRow92, CertificateRow.parameters]) (by norm_num) 20 (by norm_num)
    uniformRatio_check_92
  convert h using 1 <;> norm_num

end SubmodularSecretary.PoissonPrices
