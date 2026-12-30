import MainTheorems

/-!
Axiom audit for the main results of *Optimal Submodular Secretary and Beyond*
(arXiv:2611.17292v2).

Lean's `#print axioms` traverses the entire transitive dependency cone of each
declaration. Every main theorem depends only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), plus the 17 finite exact-arithmetic
`native_decide` checks listed at the bottom of this file.
-/

-- Theorem 1.1: Monotone submodular secretary on general matroids (0 native_decide checks)
#print axioms Secretary.matroid

-- Theorem 1.2: Cardinality submodular secretary with 4n + 1 queries (0 native_decide checks)
#print axioms Secretary.main

-- Theorem 1.3: Monotone cardinality hardness (0 native_decide checks)
#print axioms Secretary.hardnessIntro

-- Theorem 1.4: General non-monotone objectives on matroids (1 native_decide check, in part (a))
#print axioms Secretary.matroidGeneralIntro
#print axioms Secretary.generalMatroid
#print axioms Secretary.partitionUpper

-- Theorem 1.5: General cardinality submodular secretary for every k >= 1 (13 native_decide checks)
#print axioms Secretary.everyK

-- Theorem 1.6: Beating 1/e for large k with polynomially many queries (0 native_decide checks)
#print axioms Secretary.beyondIntro

-- Theorem 1.7: Upper bounds below 1/2 (3 native_decide checks, in part (b))
#print axioms Secretary.halfIntro
#print axioms Secretary.halfIntroUntimed

-- Corollary 1.8: Summary of optimal competitive ratios
-- (0 native_decide checks in (a), 13 in (b), 3 in (c); 16 total)
#print axioms Secretary.summary
#print axioms Secretary.summaryMonotone
#print axioms Secretary.summaryB
#print axioms Secretary.summaryC

/-! ### The 17 finite exact-arithmetic `native_decide` certificates used by the main theorems -/

-- Used by Theorem 1.4(a) (1 check):
#print axioms Secretary.General.Enclosure.Program.coefficient_check

-- Used by Theorem 1.5 and Corollary 1.8(b) (13 checks):
#print axioms SubmodularSecretary.GeneralEveryK.pKernel2_numeric
#print axioms SubmodularSecretary.GeneralEveryK.qKernel2_numeric
#print axioms SubmodularSecretary.GeneralEveryK.twoPickSelectedClasses_valid
#print axioms SubmodularSecretary.GeneralEveryK.all_duals
#print axioms Secretary.RankStop.short_check
#print axioms Secretary.RankStop.mix_check_6
#print axioms Secretary.RankStop.mix_check_10
#print axioms Secretary.RankStop.mix_check_12
#print axioms Secretary.RankStop.mix_check_14
#print axioms Secretary.RankStop.tuned_check
#print axioms Secretary.RankStop.grid_check
#print axioms SubmodularSecretary.PoissonPrices.uniformGrid_check_92
#print axioms SubmodularSecretary.PoissonPrices.uniformGrid_check_100

-- Used by Theorem 1.7(b) and Corollary 1.8(c) (3 checks):
#print axioms SubmodularSecretary.FanBound.staircase_certificate
#print axioms SubmodularSecretary.FanBound.block_upper_certificate
#print axioms SubmodularSecretary.FanBound.beta_numeric_certificate
