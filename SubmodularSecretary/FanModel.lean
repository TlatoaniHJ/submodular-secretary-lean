import Model
import Mathlib
import SubmodularSecretary.Block
import SubmodularSecretary.Cardinality
import SubmodularSecretary.Coverage
import SubmodularSecretary.Model
import SubmodularSecretary.Shared

/-! ## FanBound.FiniteDeficitModel -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- The largest positive deficit over a nonempty finite family. This is a
fixed measurable statistic, independent of any selected index. -/
noncomputable def finiteDeficit {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    (f g : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  univ.sup' univ_nonempty (fun i => max (f i ω-g i ω) 0)

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedAnalyticStatements -/
section
namespace SubmodularSecretary.FanBound
open Finset

noncomputable def blockVFinite (L : ℕ) (s : ℝ) : ℝ :=
  s * ∑ a ∈ range L, ((1-s)*s^12)^a
noncomputable def chiBlock (t : ℝ) : ℝ := (12-11*t-t^2)/12
noncomputable def gammaBlock (t : ℝ) : ℝ := (11-11*t-t^2+2*theta t)/12

/-- Analytic finite-exploration identity in `bu3:baseline`, including the
uniform tail (h+1)^(-L) for h=12. Identification with the random block
exploration probability is a separate stochastic obligation. -/
def GroupedWitnessFormula : Prop := ∀ L (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
  blockV s-blockVFinite L s = blockV s*((1-s)*s^12)^L ∧
    0 ≤ blockV s-blockVFinite L s ∧ blockV s-blockVFinite L s ≤ (1/13 : ℝ)^L

/-- Continuous scalar assertions used in the proof of `bu3:thm`: theta is
minimized at 1/2 and increases thereafter, sigma is convex, 0≤chi_h≤1,
gamma_h≤1, and chi_h-gamma_h≤c_b. The 41-step refinements are separate. -/
def GroupedScalar : Prop :=
  MonotoneOn theta (Set.Icc (1/2 : ℝ) 1) ∧ ConvexOn ℝ (Set.Icc (0 : ℝ) 1) sigma ∧
  ∀ t ∈ Set.Icc (0 : ℝ) 1, theta (1/2) ≤ theta t ∧
    0 ≤ chiBlock t ∧ chiBlock t ≤ 1 ∧ gammaBlock t ≤ 1 ∧ chiBlock t-gammaBlock t ≤ cb

/-- The two 41-step refinements in the proof of `bu3:thm`: the boundary
credit upper staircase and the isolation-weight lower staircase. -/
def GroupedStaircases : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) 1,
    chiBlock t-gammaBlock t ≤ cb-∑ i : Fin 41, if tau i < t then nu i else 0) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1,
    (∑ i : Fin 41, if t ≤ tau i then alpha i else 0) ≤ (1-t)^2)

end SubmodularSecretary.FanBound
end

/-! ## FanBound.FanModel -/
section
/-! The fan edge set retains both copies of 01 as distinct elements. Its
underlying simple graph is used only for connectivity and graphic rank. -/
namespace SubmodularSecretary.FanBound
open Finset

abbrev FanEdge (R : ℕ) := Fin R ⊕ Fin R
abbrev FanVertex (R : ℕ) := Fin (R+1)

def edgeLeft {R : ℕ} : FanEdge R → FanVertex R
  | .inl _ => 0
  | .inr i => i.castSucc
def edgeRight {R : ℕ} : FanEdge R → FanVertex R
  | .inl i => i.succ
  | .inr i => i.succ

def fanGraph {R : ℕ} (S : Finset (FanEdge R)) : SimpleGraph (FanVertex R) :=
  SimpleGraph.fromRel (fun v w => ∃ e ∈ S, edgeLeft e = v ∧ edgeRight e = w)

/-- Graphic rank is vertices minus connected components, including isolated
vertices. A proof of its matroid axioms is a separate outstanding obligation. -/
noncomputable def fanRank {R : ℕ} (S : Finset (FanEdge R)) : ℕ :=
  R+1-Nat.card (fanGraph S).ConnectedComponent

noncomputable def arrivedEdges {R : ℕ} (times : FanEdge R → ℝ) (t : ℝ) : Finset (FanEdge R) := by
  classical
  exact univ.filter (fun e => times e < t)
noncomputable def graphBefore {R : ℕ} (times : FanEdge R → ℝ) (t : ℝ) : SimpleGraph (FanVertex R) :=
  fanGraph (arrivedEdges times t)

/-- Bad edges that increase graphic rank at their arrival, expressed by the
standard endpoint-connectivity criterion. The rank-increment equivalence
itself is an outstanding graphic-matroid bridge. -/
noncomputable def retainedBad {R : ℕ} (times : FanEdge R → ℝ) : Finset (Fin R) := by
  classical
  exact univ.filter fun i => ¬(graphBefore times (times (.inr i))).Reachable i.castSucc i.succ

noncomputable def inventory {R : ℕ} (times : FanEdge R → ℝ) (B : Finset (Fin R)) (t : ℝ) : ℕ := by
  classical
  exact (B.filter fun i => t ≤ times (.inr i) ∧ ¬(graphBefore times t).Reachable i.castSucc i.succ).card

/-- q tokens per item, assigned by a permutation of the R=nq spoke positions. -/
def spokeOwner {n q : ℕ} (placement : Equiv.Perm (Fin (n*q))) (i : Fin (n*q)) : Fin n :=
  ((finProdFinEquiv : Fin n × Fin q ≃ Fin (n*q)).symm (placement i)).1

def ownedClocks {n q : ℕ} (placement : Equiv.Perm (Fin (n*q)))
    (itemTimes : Fin n → ℝ) (badTimes : Fin (n*q) → ℝ) : FanEdge (n*q) → ℝ
  | .inl i => itemTimes (spokeOwner placement i)
  | .inr i => badTimes i

/-- Deterministic monotonicity assertion from the proof of `bh:inventory`. -/
def InventoryAntitone : Prop := ∀ R (times : FanEdge R → ℝ) (B : Finset (Fin R)),
  Antitone (inventory times B)

/-- `bu3:local`(a), with the almost-sure no-tie condition made explicit:
an internal edge whose two endpoint spokes have the same owner time can be
retained only before that time. No assumption about independent decisions is
made. The endpoint equalities identify an internal edge in a grouped fan. -/
def InternalBeforeOwner : Prop := ∀ R (times : FanEdge R → ℝ) (i a b : Fin R) (t : ℝ),
  a.succ = i.castSucc → b.succ = i.succ →
  times (.inl a) = t → times (.inl b) = t → times (.inr i) ≠ t →
  i ∈ retainedBad times → times (.inr i) < t

/-- First necessary-condition assertion of `bu3:local`(b), with ties excluded.
The later exclusion events W1 and W2 are separate unfinished targets. -/
def BoundaryEligibility : Prop := ∀ R (times : FanEdge R → ℝ) (i a b : Fin R),
  a.succ = i.castSucc → b.succ = i.succ →
  times (.inr i) ≠ times (.inl a) → times (.inr i) ≠ times (.inl b) →
  i ∈ retainedBad times → times (.inr i) < times (.inl a) ∨ times (.inl b) > times (.inr i)

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedModel -/
section
namespace SubmodularSecretary.FanBound
open Finset

noncomputable def outsideVertexSpokes {R : ℕ} (Z : Finset (Fin R)) : Finset (FanEdge R) :=
  (univ \ Z).image Sum.inl
/-- A bad edge meets a rejected spoke vertex at its right or left endpoint. -/
def BadIncident {R : ℕ} (Z : Finset (Fin R)) (i : Fin R) : Prop :=
  i ∈ Z ∨ ∃ p ∈ Z, p.succ = i.castSucc

/-- Block index for the paper's h=12 consecutive spokes. -/
def groupOf {M : ℕ} (i : Fin (12*M)) : Fin M := ⟨i.val/12,by omega⟩
noncomputable def groupVertices {M : ℕ} (Z : Finset (Fin M)) : Finset (Fin (12*M)) :=
  univ.filter (fun i => groupOf i ∈ Z)
noncomputable def internalSelected {M : ℕ} (T : Finset (Fin (12*M))) (Z : Finset (Fin M)) :=
  T.filter (fun i => i.val % 12 ≠ 0 ∧ groupOf i ∈ Z)
noncomputable def rightBoundary {M : ℕ} (T : Finset (Fin (12*M))) (Z : Finset (Fin M)) :=
  T.filter (fun i => i.val % 12 = 0 ∧ groupOf i ∈ Z)
noncomputable def leftBoundary {M : ℕ} (T : Finset (Fin (12*M))) (Z : Finset (Fin M)) :=
  T.filter (fun i => i.val % 12 = 0 ∧ ∃ p ∈ groupVertices Z, p.succ = i.castSucc)

/-- `bu3:forest`: the stated forest-count inequality, for every set of
rejected blocks and any A⊆T of bad edges. Thus it applies to T=T_j and
A=T_A without further stochastic assumptions. B_Z counts both incidences of
a shared boundary; E_Z counts it once. The first boundary meets the hub,
which is excluded from groupVertices. -/
def GroupedForest : Prop := ∀ M (Z : Finset (Fin M)) (T A : Finset (Fin (12*M))), A ⊆ T →
  (fanRank (outsideVertexSpokes (groupVertices Z) ∪ A.image Sum.inr) : ℝ)-A.card ≤
    (12*M : ℝ)-T.card+(T\A).card-
      ((groupVertices Z).card-(internalSelected T Z).card-
        ((rightBoundary T Z).card+(leftBoundary T Z).card))-
      (rightBoundary T Z ∩ leftBoundary T Z).card-(internalSelected (T\A) Z).card

end SubmodularSecretary.FanBound
end

/-! ## FanBound.RandomFan -/
section
/-! Exact random-fan statement interface. Bijections are averaged uniformly;
all carrier clocks are independent uniform clocks, independent of owner clocks.
No theorem in this file is assumed or asserted proved. -/
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

noncomputable def fanMean (n q : ℕ)
    (X : Equiv.Perm (Fin (n*q)) → (Fin n → ℝ) → (Fin (n*q) → ℝ) → ℝ) : ℝ :=
  (Fintype.card (Equiv.Perm (Fin (n*q))) : ℝ)⁻¹ *
    ∑ τ, ∫ z, X τ z.1 z.2 ∂((uniformClocks n).prod (uniformClocks (n*q)))
noncomputable def conditionalFanProbability (n q : ℕ)
    (E : Equiv.Perm (Fin (n*q)) → (Fin (n*q) → ℝ) → Prop) : ℝ :=
  (Fintype.card (Equiv.Perm (Fin (n*q))) : ℝ)⁻¹ *
    ∑ τ, (uniformClocks (n*q)).real {z | E τ z}

noncomputable def empiricalError {n : ℕ} (t : Fin n → FanTime) : ℝ := by
  classical
  exact sSup {v | ∃ s ∈ Set.Icc (0 : ℝ) 1,
    v = |((univ.filter (fun a => (t a : ℝ) ≤ s)).card : ℝ)/n-s|}
noncomputable def rejectionMeasure {n : ℕ} (t : Fin n → FanTime) (Z : Finset (Fin n)) : Measure FanTime :=
  ENNReal.ofReal (1/(n : ℝ)) • ∑ a ∈ Z, Measure.dirac (t a)
noncomputable def rankCredit (μ : Measure FanTime) : ℝ :=
  (∫ u, psi (u : ℝ)^2 ∂μ) + ∫ u, ∫ v, psi2 (max (u : ℝ) v) ∂μ ∂μ
noncomputable def outsideSpokes {n q : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (Z : Finset (Fin n)) : Finset (FanEdge (n*q)) := by
  classical
  exact (univ.filter fun i => spokeOwner τ i ∉ Z).image Sum.inl
noncomputable def badEdgeSet {R : ℕ} (T : Finset (Fin R)) : Finset (FanEdge R) := T.image Sum.inr

/-- `bh:baseline`: “E[R-|T_j|] ≤ R(κ+o(1))”, with the o(1) expressed
uniformly in positive q as n tends to infinity. This standalone statement is
stronger in its parameter uniformity than the paper's n,q→∞ regime. -/
def FanBaseline : Prop := ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 1 ≤ N ∧
  ∀ n q, N ≤ n → 1 ≤ q →
    fanMean n q (fun τ t z => (n*q : ℝ)-(retainedBad (ownedClocks τ t z)).card) ≤
      (n*q : ℝ)*(kappa+ε)

/-- Explicit finite error sufficient for `bh:baseline`, following its proof.
This supporting target displays the exploration and owner-collision errors. -/
def FanBaselineFinite : Prop := ∀ n q L : ℕ, 1 ≤ n → 1 ≤ q → 1 ≤ L →
  fanMean n q (fun τ t z => (n*q : ℝ)-(retainedBad (ownedClocks τ t z)).card) ≤
    (n*q : ℝ)*(kappa+2*(1/4 : ℝ)^L+2*(L : ℝ)^2/n)+2*L

/-- `bh:credit`: the stated rank-credit event holds for every rejected set
simultaneously, conditional on every fixed vector of owner times. -/
def FanRankCredit : Prop := ∀ n q L : ℕ, 1 ≤ n → 1 ≤ q → 1 ≤ L →
  ∀ ζ : ℝ, 0 < ζ → ζ < 1 → ∀ t : Fin n → FanTime,
  1-ζ ≤ conditionalFanProbability n q (fun τ z =>
    ∀ Z : Finset (Fin n),
      (n*q : ℝ)-fanRank (outsideSpokes τ Z ∪
        badEdgeSet (retainedBad (ownedClocks τ (fun a => t a) z))) ≥
      (n*q : ℝ)*(rankCredit (rejectionMeasure t Z)-
        (4*L*empiricalError t+4*(1/4 : ℝ)^L+(2*L+2 : ℝ)^2/(n*q)+
          (8*L+8)*Real.sqrt ((n*Real.log 2+Real.log (1/ζ))/(n*q)))))

/-- `bh:inventory`: the full simultaneous-in-time inventory bound, with
its paper error term. A nonempty bad-edge set makes its 1/s term meaningful;
the empty-set case is the deterministic zero inventory. -/
def FanInventory : Prop := ∀ n q L p : ℕ, 1 ≤ n → 1 ≤ q → 1 ≤ L → 1 ≤ p →
  ∀ ζ : ℝ, 0 < ζ → ζ < 1 → ∀ (t : Fin n → FanTime) (B : Finset (Fin (n*q))),
  B.Nonempty → 1-ζ ≤ conditionalFanProbability n q (fun τ z =>
    ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (inventory (ownedClocks τ (fun a => t a) z) B s : ℝ) ≤ (B.card : ℝ)*
        ((1-s)*(1-rho s^2)+2*L*empiricalError t+2*(1/4 : ℝ)^L+
          2*(L : ℝ)^2/(n*q)+5/p+
          (2*L+8*L*Real.sqrt ((n*q : ℝ)*Real.log (p/ζ)))/B.card))

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedRandomFan -/
section
/-! Proof-free random grouped-fan targets. Twelve consecutive spoke vertices
share the owner of their block. The block-to-token bijection is uniform, with
q tokens per owner; carrier clocks remain independent uniform coordinates. -/
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

noncomputable def groupedOwnedClocks {n q : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (t : Fin n → ℝ) (z : Fin (12*(n*q)) → ℝ) : FanEdge (12*(n*q)) → ℝ :=
  Sum.elim (fun i => t (spokeOwner τ (groupOf i))) z

noncomputable def groupedFanMean (n q : ℕ)
    (X : Equiv.Perm (Fin (n*q)) → (Fin n → ℝ) → (Fin (12*(n*q)) → ℝ) → ℝ) : ℝ :=
  (Fintype.card (Equiv.Perm (Fin (n*q))) : ℝ)⁻¹ *
    ∑ τ, ∫ z, X τ z.1 z.2 ∂((uniformClocks n).prod (uniformClocks (12*(n*q))))

/-- `bu3:baseline`: “E[R-|T_j|] ≤ R(β_h+o(1))”, for h=12. As with
`FanBaseline`, uniformity over every positive q is stronger than the paper's
joint n,q→∞ regime. No online or transfer-construction assumption occurs. -/
def GroupedBaseline : Prop := ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 1 ≤ N ∧
  ∀ n q, N ≤ n → 1 ≤ q →
    groupedFanMean n q (fun τ t z =>
      (12*(n*q) : ℝ)-(retainedBad (groupedOwnedClocks τ t z)).card) ≤
        (12*(n*q) : ℝ)*(beta+ε)

/-- Explicit supporting bound for `bu3:baseline`: depth-L exploration,
owner collisions in 2L+1 blocks, and at most 2(L+1) boundary blocks. -/
def GroupedBaselineFinite : Prop := ∀ n q L : ℕ, 1 ≤ n → 1 ≤ q → 1 ≤ L →
  groupedFanMean n q (fun τ t z =>
    (12*(n*q) : ℝ)-(retainedBad (groupedOwnedClocks τ t z)).card) ≤
      (12*(n*q) : ℝ)*(beta+2*(1/13 : ℝ)^L+(2*L+1 : ℝ)^2/n)+24*(L+1)

end SubmodularSecretary.FanBound
end

/-! ## FanBound.SharedModel -/
section
/-! Proof-free shared-boundary target for the grouped fan. -/
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

noncomputable def rejectedBlocks {n q : ℕ} (τ : Equiv.Perm (Fin (n*q))) (Z : Finset (Fin n)) :
    Finset (Fin (n*q)) := univ.filter (fun p => spokeOwner τ p ∈ Z)

noncomputable def groupedSharedCount {n q : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (t : Fin n → FanTime) (z : Fin (12*(n*q)) → ℝ) (Z : Finset (Fin n)) : ℕ :=
  (rightBoundary (retainedBad (groupedOwnedClocks τ (fun a => t a) z)) (rejectedBlocks τ Z) ∩
    leftBoundary (retainedBad (groupedOwnedClocks τ (fun a => t a) z)) (rejectedBlocks τ Z)).card

noncomputable def conditionalGroupedProbability (n q : ℕ)
    (E : Equiv.Perm (Fin (n*q)) → (Fin (12*(n*q)) → ℝ) → Prop) : ℝ :=
  (Fintype.card (Equiv.Perm (Fin (n*q))) : ℝ)⁻¹ *
    ∑ τ, (uniformClocks (12*(n*q))).real {z | E τ z}

/-- Explicit conditional finite form sufficient for `bu3:shared`. With
probability at least 1-ζ, simultaneously for every rejected owner set, its
shared retained boundaries have count at least M(sigma(x)-error), M=nq.
The supporting finite formulation allows 3/M for token and end corrections;
the paper's headline has only an asymptotically vanishing error. -/
def GroupedSharedFinite : Prop := ∀ n q : ℕ, 1 ≤ n → 1 ≤ q →
  ∀ ζ : ℝ, 0 < ζ → ζ < 1 → ∀ t : Fin n → FanTime,
    1-ζ ≤ conditionalGroupedProbability n q (fun τ z => ∀ Z : Finset (Fin n),
      (n*q : ℝ)*(sigma ((Z.card : ℝ)/n)-2*empiricalError t-3/(n*q)-
        8*Real.sqrt ((n*Real.log 2+Real.log (1/ζ))/(n*q))) ≤
      groupedSharedCount τ t z Z)

noncomputable def conditionalGroupedMean (n q : ℕ)
    (X : Equiv.Perm (Fin (n*q)) → (Fin (12*(n*q)) → ℝ) → ℝ) : ℝ :=
  (Fintype.card (Equiv.Perm (Fin (n*q))) : ℝ)⁻¹ *
    ∑ τ, ∫ z, X τ z ∂uniformClocks (12*(n*q))

/-- Finite expectation form of `bu3:shared`, conditional on fixed owner times.
The rejected set may be any measurable function of the complete placement and
carrier clocks. The extra ζ pays for the exceptional concentration event. -/
def GroupedSharedMeanFinite : Prop := ∀ n q : ℕ, 1 ≤ n → 1 ≤ q →
  ∀ ζ : ℝ, 0 < ζ → ζ < 1 → ∀ t : Fin n → FanTime,
  ∀ Z : Equiv.Perm (Fin (n*q)) → (Fin (12*(n*q)) → ℝ) → Finset (Fin n),
    (∀ τ, Measurable (Z τ)) →
    (n*q : ℝ)*(conditionalGroupedMean n q (fun τ z => sigma (((Z τ z).card : ℝ)/n))-
      2*empiricalError t-3/(n*q)-
      8*Real.sqrt ((n*Real.log 2+Real.log (1/ζ))/(n*q))-ζ) ≤
    conditionalGroupedMean n q (fun τ z => (groupedSharedCount τ t z (Z τ z) : ℝ))

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedCreditModel -/
section
/-! Proof-free rejected-block credit targets for `bu3:credit`. -/
namespace SubmodularSecretary.FanBound
open MeasureTheory

/-- The actual quantity |V_Z|-I_Z-B_Z in `bu3:credit`, using the finite fan's
retained bad-edge set. Both incidences of a shared boundary are counted. -/
noncomputable def groupedRankCredit {n q : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (t : Fin n → FanTime) (z : Fin (12*(n*q)) → ℝ) (Z : Finset (Fin n)) : ℝ :=
  let T := retainedBad (groupedOwnedClocks τ (fun a => t a) z)
  let S := rejectedBlocks τ Z
  (groupVertices S).card-(internalSelected T S).card-(rightBoundary T S).card-(leftBoundary T S).card

noncomputable def groupedGammaCredit {n : ℕ} (t : Fin n → FanTime) (Z : Finset (Fin n)) : ℝ :=
  ∫ u : FanTime, gammaBlock u ∂rejectionMeasure t Z

/-- Conditional finite probability form of `bu3:credit`, uniform over all
rejected owner sets. The 22 counts token-sampling and end corrections; the
208 deviation coefficient comes from a fixed-window bounded-differences
proof. Unlike the paper's per-owner route, this formulation permits arbitrary
fixed owner times and repeated labels, and uses their empirical discrepancy. -/
def GroupedCreditFinite : Prop := ∀ n q : ℕ, 1 ≤ n → 1 ≤ q →
  ∀ ζ : ℝ, 0 < ζ → ζ < 1 → ∀ t : Fin n → FanTime,
    1-ζ ≤ conditionalGroupedProbability n q (fun τ z => ∀ Z : Finset (Fin n),
      12*(n*q : ℝ)*groupedGammaCredit t Z-4*(n*q : ℝ)*empiricalError t-22-
        208*Real.sqrt ((n*q : ℝ)*(n*Real.log 2+Real.log (1/ζ))) ≤
      groupedRankCredit τ t z Z)

/-- Finite expectation form of `bu3:credit` for every measurable rejected-set
rule, with no information restriction needed on that rule. The failure-event
charge 48Mζ is a conservative bounded-range estimate. -/
def GroupedCreditMeanFinite : Prop := ∀ n q : ℕ, 1 ≤ n → 1 ≤ q →
  ∀ ζ : ℝ, 0 < ζ → ζ < 1 → ∀ t : Fin n → FanTime,
  ∀ Z : Equiv.Perm (Fin (n*q)) → (Fin (12*(n*q)) → ℝ) → Finset (Fin n),
    (∀ τ, Measurable (Z τ)) →
    12*(n*q : ℝ)*conditionalGroupedMean n q (fun τ z => groupedGammaCredit t (Z τ z))-
      4*(n*q : ℝ)*empiricalError t-22-
      208*Real.sqrt ((n*q : ℝ)*(n*Real.log 2+Real.log (1/ζ)))-48*(n*q : ℝ)*ζ ≤
    conditionalGroupedMean n q (fun τ z => groupedRankCredit τ t z (Z τ z))

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedDeficitModel -/
section
namespace SubmodularSecretary.FanBound

/-- Largest positive `bu3:shared` shortfall among all rejected owner sets. -/
noncomputable def groupedSharedDeficit {n q : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (t : Fin n → FanTime) (z : Fin (12*(n*q)) → ℝ) : ℝ :=
  finiteDeficit (fun (Z : Finset (Fin n)) _ => (n*q : ℝ)*sigma ((Z.card : ℝ)/n))
    (fun Z z => (groupedSharedCount τ t z Z : ℝ)) z

/-- Largest positive `bu3:credit` shortfall among all rejected owner sets. -/
noncomputable def groupedCreditDeficit {n q : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (t : Fin n → FanTime) (z : Fin (12*(n*q)) → ℝ) : ℝ :=
  finiteDeficit (fun (Z : Finset (Fin n)) _ => 12*(n*q : ℝ)*groupedGammaCredit t Z)
    (fun Z z => groupedRankCredit τ t z Z) z

end SubmodularSecretary.FanBound
end

/-! ## FanBound.SharedExpectedModel -/
section
/-! Expected shared-boundary statements. The owner-time law is arbitrary;
only its empirical discrepancy enters the bound. Thus the generic empirical
arrival estimate can be supplied by the transfer workstream at merge time. -/
namespace SubmodularSecretary.FanBound
open MeasureTheory

noncomputable def sharedOwnerMean {n : ℕ} (q : ℕ) (μ : Measure (Fin n → FanTime))
    (X : (Fin n → FanTime) → Equiv.Perm (Fin (n*q)) → (Fin (12*(n*q)) → ℝ) → ℝ) : ℝ :=
  ∫ t, conditionalGroupedMean n q (X t) ∂μ

/-- Expected finite form of `bu3:shared`. Owner times have law μ, independently
of the uniform token bijection and carrier clocks. The rejected set can depend
measurably on all of these variables. Integrability of the empirical discrepancy
is the only regularity hypothesis on μ. -/
def GroupedSharedExpectedFinite : Prop := ∀ n q : ℕ, 1 ≤ n → 1 ≤ q →
  ∀ (μ : Measure (Fin n → FanTime)), IsProbabilityMeasure μ →
  Integrable (fun t => empiricalError t) μ →
  ∀ ζ : ℝ, 0 < ζ → ζ < 1 →
  ∀ Z : (Fin n → FanTime) → Equiv.Perm (Fin (n*q)) → (Fin (12*(n*q)) → ℝ) → Finset (Fin n),
    (∀ τ, Measurable (fun v : (Fin n → FanTime) × (Fin (12*(n*q)) → ℝ) => Z v.1 τ v.2)) →
    (n*q : ℝ)*(sharedOwnerMean q μ (fun t τ z => sigma (((Z t τ z).card : ℝ)/n))-
      2*(∫ t, empiricalError t ∂μ)-3/(n*q)-
      8*Real.sqrt ((n*Real.log 2+Real.log (1/ζ))/(n*q))-ζ) ≤
    sharedOwnerMean q μ (fun t τ z => (groupedSharedCount τ t z (Z t τ z) : ℝ))

/-- `bu3:shared`, conditional only on the generic empirical-arrival error:
for every ε>0 there are δ>0 and Q such that, whenever E ε_j≤δ and q≥Q,
E E_Z ≥ (R/12)(E sigma(x_j)−ε), uniformly in n, the owner-time law, and every
measurable rejected-set rule. The transfer model must supply E ε_j→0;
this statement does not assume the fan-specific conclusion. -/
def GroupedSharedExpected : Prop := ∀ ε : ℝ, 0 < ε →
  ∃ δ : ℝ, 0 < δ ∧ ∃ Q : ℕ, 1 ≤ Q ∧
  ∀ n q : ℕ, 1 ≤ n → Q ≤ q →
  ∀ (μ : Measure (Fin n → FanTime)), IsProbabilityMeasure μ →
  Integrable (fun t => empiricalError t) μ → (∫ t, empiricalError t ∂μ) ≤ δ →
  ∀ Z : (Fin n → FanTime) → Equiv.Perm (Fin (n*q)) → (Fin (12*(n*q)) → ℝ) → Finset (Fin n),
    (∀ τ, Measurable (fun v : (Fin n → FanTime) × (Fin (12*(n*q)) → ℝ) => Z v.1 τ v.2)) →
    (n*q : ℝ)*(sharedOwnerMean q μ (fun t τ z => sigma (((Z t τ z).card : ℝ)/n))-ε) ≤
    sharedOwnerMean q μ (fun t τ z => (groupedSharedCount τ t z (Z t τ z) : ℝ))

/-- Exact generic empirical-arrival input needed from the transfer model.
For its law of n independent uniform owner timestamps, the discrepancy is
integrable and its expected value tends to zero. No rejection set or fan
randomness occurs in this hypothesis. -/
def OwnerEmpiricalConvergence
    (μ : (n : ℕ) → Measure (Fin n → FanTime)) : Prop :=
  (∀ n, IsProbabilityMeasure (μ n)) ∧
  (∀ n, 1 ≤ n → Integrable (fun t => empiricalError t) (μ n)) ∧
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 1 ≤ N ∧
    ∀ n, N ≤ n → (∫ t, empiricalError t ∂μ n) ≤ ε

/-- Paper `bu3:shared`, with its generic owner-arrival estimate named as an
explicit transfer dependency. The two size thresholds are uniform over every
measurable rejected-set rule, including rules using the entire fan outcome. -/
def GroupedSharedOfEmpirical : Prop :=
  ∀ μ : (n : ℕ) → Measure (Fin n → FanTime), OwnerEmpiricalConvergence μ →
  ∀ ε : ℝ, 0 < ε → ∃ N Q : ℕ, 1 ≤ N ∧ 1 ≤ Q ∧
  ∀ n q : ℕ, N ≤ n → Q ≤ q →
  ∀ Z : (Fin n → FanTime) → Equiv.Perm (Fin (n*q)) → (Fin (12*(n*q)) → ℝ) → Finset (Fin n),
    (∀ τ, Measurable (fun v : (Fin n → FanTime) × (Fin (12*(n*q)) → ℝ) => Z v.1 τ v.2)) →
    (n*q : ℝ)*(sharedOwnerMean q (μ n) (fun t τ z => sigma (((Z t τ z).card : ℝ)/n))-ε) ≤
    sharedOwnerMean q (μ n) (fun t τ z => (groupedSharedCount τ t z (Z t τ z) : ℝ))

end SubmodularSecretary.FanBound
end

/-! ## GreedyDynamics -/
section
namespace SubmodularSecretary
open Finset

noncomputable def greedyStep {n : ℕ} (f : Objective n) (A : Finset (Fin n)) (i : Fin n) :
    Finset (Fin n) := if f A < f (insert i A) then insert i A else A

noncomputable def greedySet {n : ℕ} (f : Objective n) (l : List (Fin n)) : Finset (Fin n) :=
  l.foldl (greedyStep f) ∅

theorem greedyStep_gain {n : ℕ} (f : Objective n) (A : Finset (Fin n)) (i : Fin n) :
    f (greedyStep f A i) = f A + max (f (insert i A)-f A) 0 := by
  unfold greedyStep
  split_ifs with h
  · rw [max_eq_left (by linarith)]; ring
  · rw [max_eq_right (by linarith)]; ring

theorem union_gain_le_marginals_disjoint {n : ℕ} {f : Objective n} (hf : Submodular f)
    (A X : Finset (Fin n)) (hd : Disjoint A X) :
    f (A ∪ X)-f A ≤ ∑ i ∈ X, (f (insert i A)-f A) := by
  induction X using Finset.induction_on with
  | empty => simp
  | @insert i X hi ih =>
    have hiA : i ∉ A := fun h => disjoint_left.mp hd h (mem_insert_self _ _)
    have hdX : Disjoint A X := hd.mono_right (subset_insert _ _)
    have hiAX : i ∉ A ∪ X := by simp [hiA, hi]
    have hm := diminishing_returns hf (subset_union_left : A ⊆ A ∪ X) hiAX
    rw [sum_insert hi, union_insert]
    linarith [ih hdX]

/-- The remaining-optimum potential after one uncapped Greedy decision. -/
theorem greedy_potential_step {n : ℕ} {f : Objective n} (hf : Submodular f)
    (A O U : Finset (Fin n)) (hd : Disjoint A U) (i : Fin n) (hi : i ∈ U) :
    f (A ∪ (O ∩ U)) +
      (if i ∉ O ∧ f A < f (insert i A) then
        f (insert i (A ∪ (O ∩ U)))-f (A ∪ (O ∩ U)) else 0) ≤
      f (greedyStep f A i ∪ (O ∩ U.erase i)) := by
  have hiA : i ∉ A := fun h => disjoint_left.mp hd h hi
  have hsubset : A ⊆ A ∪ (O ∩ U.erase i) := subset_union_left
  have hnot : i ∉ A ∪ (O ∩ U.erase i) := by simp [hiA]
  by_cases hiO : i ∈ O
  · have hins : insert i (A ∪ (O ∩ U.erase i)) = A ∪ (O ∩ U) := by
      ext x; simp; grind
    have hacc : insert i A ∪ (O ∩ U.erase i) = A ∪ (O ∩ U) := by
      rw [insert_union]; exact hins
    simp only [hiO, not_true_eq_false, false_and, ite_false, add_zero]
    unfold greedyStep
    split_ifs with hg
    · rw [hacc]
    · have hm := diminishing_returns hf hsubset hnot
      rw [hins] at hm
      linarith
  · have hrest : O ∩ U.erase i = O ∩ U := by ext x; simp; grind
    rw [hrest]
    by_cases hg : f A < f (insert i A)
    · simp [greedyStep, hiO, hg, insert_union]
    · simp [greedyStep, hiO, hg]

/-- Conditional potential recurrence, stated as a finite sum over the next item. -/
theorem greedy_potential_sum {n : ℕ} {f : Objective n} (hf : Submodular f)
    (hn : Nonnegative f) (A O U : Finset (Fin n)) (hd : Disjoint A U) :
    ((U.card : ℝ)-1)*f (A ∪ (O ∩ U)) ≤
      ∑ i ∈ U, f (greedyStep f A i ∪ (O ∩ U.erase i)) := by
  classical
  let X := U.filter (fun i => i ∉ O ∧ f A < f (insert i A))
  have hdX : Disjoint (A ∪ (O ∩ U)) X := by
    apply disjoint_left.mpr
    intro i hi hix
    have hx := mem_filter.mp hix
    rcases mem_union.mp hi with ha | ho
    · exact disjoint_left.mp hd ha hx.1
    · exact hx.2.1 (mem_inter.mp ho).1
  have hm := union_gain_le_marginals_disjoint hf (A ∪ (O ∩ U)) X hdX
  have hsum := sum_le_sum (fun i hi => greedy_potential_step hf A O U hd i hi)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter] at hsum
  have hz := hn ((A ∪ (O ∩ U)) ∪ X)
  change f (A ∪ (O ∩ U) ∪ X)-f (A ∪ (O ∩ U)) ≤ _ at hm
  change (U.card : ℝ)*f (A ∪ (O ∩ U)) +
    (∑ i ∈ X, (f (insert i (A ∪ (O ∩ U)))-f (A ∪ (O ∩ U)))) ≤ _ at hsum
  linarith

/-- Conditional value recurrence, also without conditional-probability notation. -/
theorem greedy_value_sum {n : ℕ} {f : Objective n} (hf : Submodular f)
    (A O U : Finset (Fin n)) :
    ((U.card : ℝ)-1)*f A + f (A ∪ (O ∩ U)) ≤ ∑ i ∈ U, f (greedyStep f A i) := by
  have hr := union_gain_le_positive_marginals hf A (O ∩ U)
  have hs : (∑ i ∈ O ∩ U, max (f (insert i A)-f A) 0) ≤
      ∑ i ∈ U, max (f (insert i A)-f A) 0 :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right (fun i _ _ => le_max_right _ _)
  simp_rw [greedyStep_gain]
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  linarith

end SubmodularSecretary
end

/-! ## PermutationPrefixes -/
section
/-! Finite conditional averaging over a uniform permutation, by swapping two
unrevealed positions. No independence of the evolving policy state is assumed. -/
namespace SubmodularSecretary
open Finset

noncomputable def arrivalPrefix {n : ℕ} (π : Equiv.Perm (Fin n)) (j : ℕ) : List (Fin n) :=
  ((List.finRange n).take j).map π

noncomputable def arrivalRemaining {n : ℕ} (π : Equiv.Perm (Fin n)) (j : ℕ) : Finset (Fin n) :=
  univ \ (arrivalPrefix π j).toFinset

theorem mem_arrivalPrefix {n : ℕ} (π : Equiv.Perm (Fin n)) (j : ℕ) (i : Fin n) :
    i ∈ arrivalPrefix π j ↔ (π.symm i).val < j := by
  unfold arrivalPrefix
  constructor
  · intro h
    obtain ⟨r,hr,he⟩ := List.mem_map.mp h
    have hri : r = π.symm i := by rw [← he, Equiv.symm_apply_apply]
    rw [List.mem_take_iff_idxOf_lt (by simp), List.idxOf_finRange, hri] at hr
    exact hr
  · intro h
    apply List.mem_map.mpr
    refine ⟨π.symm i, ?_, π.apply_symm_apply i⟩
    rwa [List.mem_take_iff_idxOf_lt (by simp), List.idxOf_finRange]

@[simp] theorem mem_arrivalRemaining {n : ℕ} (π : Equiv.Perm (Fin n)) (j : ℕ) (i : Fin n) :
    i ∈ arrivalRemaining π j ↔ j ≤ (π.symm i).val := by
  simp [arrivalRemaining, mem_arrivalPrefix]

theorem arrivalRemaining_card {n : ℕ} (π : Equiv.Perm (Fin n)) (j : ℕ) :
    (arrivalRemaining π j).card = n-j := by
  have ht : ((List.finRange n).take j).Nodup := (List.nodup_finRange n).take
  have hn : (arrivalPrefix π j).Nodup := ht.map π.injective
  rw [arrivalRemaining, card_sdiff_of_subset (subset_univ _), card_univ,
    List.toFinset_card_of_nodup hn]
  simp only [arrivalPrefix, List.length_map, List.length_take, List.length_finRange, Fintype.card_fin]
  omega

theorem arrivalPrefix_succ {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) :
    arrivalPrefix π (j.val+1) = arrivalPrefix π j.val ++ [π j] := by
  unfold arrivalPrefix
  rw [List.take_succ_eq_append_getElem (by simpa using j.isLt), List.map_append]
  simp

theorem arrivalRemaining_succ {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) :
    arrivalRemaining π (j.val+1) = (arrivalRemaining π j.val).erase (π j) := by
  ext i
  simp only [mem_arrivalRemaining, mem_erase]
  have he : i = π j ↔ (π.symm i).val = j.val := by
    constructor
    · rintro rfl; simp
    · intro h; exact π.symm.injective (by simpa using Fin.ext h)
  simp only [ne_eq, he]
  omega

theorem arrivalPrefix_swap {n : ℕ} (π : Equiv.Perm (Fin n)) (j r : Fin n) (hjr : j ≤ r) :
    arrivalPrefix (π * Equiv.swap j r) j.val = arrivalPrefix π j.val := by
  unfold arrivalPrefix
  apply List.map_congr_left
  intro i hi
  have hil : i.val < j.val := by
    simpa only [List.idxOf_finRange] using (List.mem_take_iff_idxOf_lt (by simp)).mp hi
  have hij : i ≠ j := by intro h; subst i; omega
  have hir : i ≠ r := by intro h; subst i; exact (not_le_of_gt hil) hjr
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hij hir]

/-- Sum over next arrivals equals the sum over all unobserved labels divided
by their number; multiplying out avoids all division and positivity issues. -/
theorem permutation_next_sum {n : ℕ} (j : Fin n)
    (F : List (Fin n) → Fin n → ℝ) :
    ((n-j.val : ℕ) : ℝ) * (∑ π : Equiv.Perm (Fin n), F (arrivalPrefix π j.val) (π j)) =
      ∑ π : Equiv.Perm (Fin n), ∑ i ∈ arrivalRemaining π j.val, F (arrivalPrefix π j.val) i := by
  classical
  have hf (r : Fin n) (hr : r ∈ Ici j) :
      (∑ π : Equiv.Perm (Fin n), F (arrivalPrefix π j.val) (π r)) =
        ∑ π : Equiv.Perm (Fin n), F (arrivalPrefix π j.val) (π j) := by
    have h := Equiv.sum_comp (Equiv.mulRight (Equiv.swap j r))
      (fun π : Equiv.Perm (Fin n) => F (arrivalPrefix π j.val) (π j))
    change (∑ π : Equiv.Perm (Fin n), F (arrivalPrefix (π * Equiv.swap j r) j.val)
      ((π * Equiv.swap j r) j)) = _ at h
    simpa only [arrivalPrefix_swap _ _ _ (mem_Ici.mp hr),
      Equiv.Perm.mul_apply, Equiv.swap_apply_left] using h
  have hinner (π : Equiv.Perm (Fin n)) :
      (∑ i ∈ arrivalRemaining π j.val, F (arrivalPrefix π j.val) i) =
        ∑ r ∈ Ici j, F (arrivalPrefix π j.val) (π r) := by
    symm
    apply sum_equiv π
    · intro r; simp
    · intro r _; rfl
  simp_rw [hinner]
  rw [sum_comm]
  symm
  calc
    _ = ∑ _r ∈ Ici j, ∑ π : Equiv.Perm (Fin n), F (arrivalPrefix π j.val) (π j) :=
      sum_congr rfl (fun r hr => hf r hr)
    _ = _ := by simp [Fin.card_Ici]

end SubmodularSecretary
end

/-! ## GreedyPrefixes -/
section
namespace SubmodularSecretary
open Finset

theorem greedyStep_subset {n : ℕ} (f : Objective n) (A : Finset (Fin n)) (i : Fin n) :
    greedyStep f A i ⊆ insert i A := by unfold greedyStep; split <;> simp

theorem greedySet_subset {n : ℕ} (f : Objective n) (l : List (Fin n)) :
    greedySet f l ⊆ l.toFinset := by
  have aux : ∀ (l : List (Fin n)) (A : Finset (Fin n)),
      l.foldl (greedyStep f) A ⊆ A ∪ l.toFinset := by
    intro l
    induction l with
    | nil => intro A; simp
    | cons i l ih =>
      intro A
      have hs := ih (greedyStep f A i)
      simp only [List.foldl_cons]
      apply hs.trans
      intro x hx
      rcases mem_union.mp hx with h | h
      · have h' := greedyStep_subset f A i h
        simp only [mem_insert] at h'
        simp; grind
      · simp only [List.toFinset_cons, mem_union, mem_insert]
        exact Or.inr (Or.inr h)
  simpa [greedySet] using aux l ∅

theorem greedySet_append_singleton {n : ℕ} (f : Objective n) (l : List (Fin n)) (i : Fin n) :
    greedySet f (l ++ [i]) = greedyStep f (greedySet f l) i := by
  simp [greedySet, List.foldl_append]

noncomputable def permutationAverage {n : ℕ} (X : Equiv.Perm (Fin n) → ℝ) : ℝ :=
  (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * ∑ π, X π

theorem permutationAverage_mono {n : ℕ} {X Y : Equiv.Perm (Fin n) → ℝ}
    (h : ∀ π, X π ≤ Y π) : permutationAverage X ≤ permutationAverage Y :=
  mul_le_mul_of_nonneg_left (sum_le_sum (fun π _ => h π)) (by positivity)

@[simp] theorem permutationAverage_const (n : ℕ) (c : ℝ) :
    permutationAverage (n := n) (fun _ => c) = c := by
  have hcard : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp [permutationAverage, hcard]

theorem permutationAverage_add {n : ℕ} (X Y : Equiv.Perm (Fin n) → ℝ) :
    permutationAverage (fun π => X π+Y π) = permutationAverage X+permutationAverage Y := by
  simp [permutationAverage, sum_add_distrib, mul_add]

theorem permutationAverage_mul {n : ℕ} (c : ℝ) (X : Equiv.Perm (Fin n) → ℝ) :
    permutationAverage (fun π => c*X π) = c*permutationAverage X := by
  simp only [permutationAverage, ← mul_sum]
  ring

theorem permutation_next_average {n : ℕ} (j : Fin n) (F : List (Fin n) → Fin n → ℝ) :
    ((n-j.val : ℕ) : ℝ)*permutationAverage (fun π => F (arrivalPrefix π j.val) (π j)) =
      permutationAverage (fun π => ∑ i ∈ arrivalRemaining π j.val, F (arrivalPrefix π j.val) i) := by
  unfold permutationAverage
  rw [← mul_assoc, mul_comm ((n-j.val : ℕ) : ℝ), mul_assoc, permutation_next_sum]

noncomputable def greedyPrefixValue {n : ℕ} (f : Objective n) (j : ℕ) : ℝ :=
  permutationAverage (fun π => f (greedySet f (arrivalPrefix π j)))
noncomputable def greedyPrefixPotential {n : ℕ} (f : Objective n) (O : Finset (Fin n)) (j : ℕ) : ℝ :=
  permutationAverage (fun π => f (greedySet f (arrivalPrefix π j) ∪ (O ∩ arrivalRemaining π j)))

@[simp] theorem greedyPrefixValue_zero {n : ℕ} (f : Objective n) : greedyPrefixValue f 0 = f ∅ := by
  simp [greedyPrefixValue, arrivalPrefix, greedySet]
@[simp] theorem greedyPrefixPotential_zero {n : ℕ} (f : Objective n) (O : Finset (Fin n)) :
    greedyPrefixPotential f O 0 = f O := by
  simp [greedyPrefixPotential, arrivalPrefix, greedySet, arrivalRemaining]

theorem greedy_value_recurrence {n : ℕ} {f : Objective n} (hf : Submodular f)
    (O : Finset (Fin n)) (j : Fin n) :
    (((n-j.val : ℕ) : ℝ)-1)*greedyPrefixValue f j.val + greedyPrefixPotential f O j.val ≤
      ((n-j.val : ℕ) : ℝ)*greedyPrefixValue f (j.val+1) := by
  have hs := permutationAverage_mono (fun π : Equiv.Perm (Fin n) =>
    greedy_value_sum hf (greedySet f (arrivalPrefix π j.val)) O (arrivalRemaining π j.val))
  simp_rw [arrivalRemaining_card] at hs
  rw [permutationAverage_add, permutationAverage_mul] at hs
  have he := permutation_next_average j (fun l i => f (greedyStep f (greedySet f l) i))
  have hv : (fun π : Equiv.Perm (Fin n) =>
      f (greedyStep f (greedySet f (arrivalPrefix π j.val)) (π j))) =
      (fun π => f (greedySet f (arrivalPrefix π (j.val+1)))) := by
    funext π; rw [arrivalPrefix_succ, greedySet_append_singleton]
  rw [hv] at he
  exact hs.trans_eq he.symm

theorem greedy_potential_recurrence {n : ℕ} {f : Objective n} (hf : Submodular f)
    (hn : Nonnegative f) (O : Finset (Fin n)) (j : Fin n) :
    (((n-j.val : ℕ) : ℝ)-1)*greedyPrefixPotential f O j.val ≤
      ((n-j.val : ℕ) : ℝ)*greedyPrefixPotential f O (j.val+1) := by
  have hd (π : Equiv.Perm (Fin n)) :
      Disjoint (greedySet f (arrivalPrefix π j.val)) (arrivalRemaining π j.val) :=
    disjoint_left.mpr (fun _ hiA hiU =>
      (mem_sdiff.mp hiU).2 (greedySet_subset f _ hiA))
  have hs := permutationAverage_mono (fun π : Equiv.Perm (Fin n) =>
    greedy_potential_sum hf hn (greedySet f (arrivalPrefix π j.val)) O (arrivalRemaining π j.val) (hd π))
  simp_rw [arrivalRemaining_card] at hs
  rw [permutationAverage_mul] at hs
  have he := permutation_next_average j (fun l i =>
    f (greedyStep f (greedySet f l) i ∪ (O ∩ (univ \ l.toFinset).erase i)))
  have hv : (fun π : Equiv.Perm (Fin n) =>
      f (greedyStep f (greedySet f (arrivalPrefix π j.val)) (π j) ∪
        (O ∩ (univ \ (arrivalPrefix π j.val).toFinset).erase (π j)))) =
      (fun π => f (greedySet f (arrivalPrefix π (j.val+1)) ∪ (O ∩ arrivalRemaining π (j.val+1)))) := by
    funext π
    rw [arrivalRemaining_succ, arrivalPrefix_succ, greedySet_append_singleton]
    rfl
  rw [hv] at he
  exact hs.trans_eq he.symm

end SubmodularSecretary
end

/-! ## FanBound.CarrierPoolModel -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- A uniform injection of K fixed atoms into the remaining carriers.
The rejected carrier set is fixed before this injection; an owner's later
selection decision is allowed to depend on its whole realization. -/
structure CarrierPool (ν K : ℕ) where
  population : ℕ
  positive : 0 < population
  le_total : population ≤ ν
  sample : Finset (Fin population)
  sample_card : sample.card=K
  rejected : Finset (Fin population)
  excludedRejected : ℕ
  excluded_bound : excludedRejected ≤ ν-population

noncomputable def CarrierPool.hits {ν K : ℕ} (d : CarrierPool ν K)
    (π : Equiv.Perm (Fin d.population)) : ℝ := by
  classical
  exact ((d.sample.filter (fun i => π i ∈ d.rejected)).card : ℝ)

noncomputable def CarrierPool.density {ν K : ℕ} (d : CarrierPool ν K) : ℝ :=
  ((d.rejected.card+d.excludedRejected : ℕ) : ℝ)/ν

noncomputable def CarrierPool.selectedHits {ν K : ℕ} (d : CarrierPool ν K)
    (select : Equiv.Perm (Fin d.population) → ℝ) : ℝ :=
  permutationAverage (fun π => select π*d.hits π)

noncomputable def CarrierPool.selectedDensity {ν K : ℕ} (d : CarrierPool ν K)
    (select : Equiv.Perm (Fin d.population) → ℝ) : ℝ :=
  d.density*permutationAverage select

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedJointModel -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

/-- The actual isolated-block pool with the last block omitted. Both boundary
edges arrive after the fixed owner time s. The first block may be included:
the proved cut argument needs only its left boundary to be absent. -/
noncomputable def isolatedFanPool {M : ℕ} (P : Finset (Fin M)) (s : ℝ)
    (z : Fin (12*(M+1)) → ℝ) : Finset (Fin M) := by
  classical
  exact P.filter (fun p => s < z ⟨12*p.val,by omega⟩ ∧ s < z ⟨12*(p.val+1),by omega⟩)

/-- The eleven internal edges per selected block, as actual fan edges.
The inline finite index keeps this model independent of graph proof modules. -/
noncomputable def poolInternalEdges {M : ℕ} (P : Finset (Fin M)) : Finset (Fin (12*(M+1))) :=
  (P ×ˢ (univ : Finset (Fin 11))).image
    (fun pr : Fin M × Fin 11 => ⟨12*pr.1.val+pr.2.succ.val,by omega⟩)

/-- An owner's candidate blocks in a fixed class, with the final block
removed. The equivalence identifies token indices with fan block positions. -/
noncomputable def ownerInteriorPool {n q M : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (a : Fin n) (S : Finset (Fin (n*q))) (e : Fin (M+1) ≃ Fin (n*q)) : Finset (Fin M) := by
  classical
  exact univ.filter (fun p => e p.castSucc ∈ S ∧ spokeOwner τ (e p.castSucc)=a)

/-- Population estimate from the first paragraph of `bu3:joint`, in a
uniform o(q) form for the actual owner placement and boundary clocks.
The paper's sharper explicit finite variance constant is not claimed. -/
def GroupedIsolatedPopulation : Prop := ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, 1 ≤ Q ∧
    ∀ n q M : ℕ, 1 ≤ n → Q ≤ q →
    ∀ (a : Fin n) (S : Finset (Fin (n*q))) (e : Fin (M+1) ≃ Fin (n*q)),
    ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 →
      permutationAverage (fun τ => ∫ z,
        |((isolatedFanPool (ownerInteriorPool τ a S e) s z).card : ℝ)-
          q*((S.card : ℝ)/(n*q : ℕ))*(1-s)^2| ∂uniformClocks (12*(M+1))) ≤ q*ε

/-- One-owner conditional form of `bu3:joint`. The exact carrier-pool
conditioning, adaptive selection, integrability, and excluded-fraction inputs
are visible here. This is not the full level-process assertion: constructing
these pools from actual executions, integrating owner timestamps, and summing
owner/class contributions remain separate obligations. -/
def GroupedOwnerCredit : Prop := ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, 1 ≤ Q ∧
    ∀ n q M ν : ℕ, 1 ≤ n → Q ≤ q →
    ∀ (a : Fin n) (S : Finset (Fin (n*q))) (e : Fin (M+1) ≃ Fin (n*q))
      (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
    ∀ (d : ∀ (τ : Equiv.Perm (Fin (n*q))) (z : Fin (12*(M+1)) → ℝ),
      CarrierPool ν (11*(isolatedFanPool (ownerInteriorPool τ a S e) s z).card))
      (select : ∀ τ z, Equiv.Perm (Fin (d τ z).population) → ℝ),
    (∀ τ z π, 0 ≤ select τ z π ∧ select τ z π ≤ 1) →
    ∀ δ : ℝ, 0 ≤ δ → (∀ τ z, ((ν-(d τ z).population : ℕ) : ℝ)/ν ≤ δ) →
    (∀ τ, Integrable (fun z => (d τ z).selectedDensity (select τ z)) (uniformClocks (12*(M+1)))) →
    (∀ τ, Integrable (fun z => (d τ z).selectedHits (select τ z)) (uniformClocks (12*(M+1)))) →
    (11*(q : ℝ)*((S.card : ℝ)/(n*q : ℕ))*(1-s)^2)*
      permutationAverage (fun τ => ∫ z, (d τ z).selectedDensity (select τ z) ∂uniformClocks (12*(M+1)))-
      permutationAverage (fun τ => ∫ z, (d τ z).selectedHits (select τ z) ∂uniformClocks (12*(M+1))) ≤
      11*q*ε+Real.sqrt (11*q : ℝ)+11*q*δ

end SubmodularSecretary.FanBound
end

/-! ## FanBound.FanRoleModel -/
section
/-! Proof-free carrier-role model and the exact generic W2 sampling input. -/
namespace SubmodularSecretary.FanBound
open Finset

/-- Fan atoms carried by the queried ground-set elements. Multiple atoms
may have the same carrier, as required for grouped spokes. -/
noncomputable def fanCarriedAtoms {R n : ℕ} (carrier : FanEdge R → Fin n)
    (S : Finset (Fin n)) : Finset (FanEdge R) :=
  univ.filter (fun e => carrier e ∈ S)

/-- A fixed good carrier map and a uniformly permuted bad-role placement.
Unused roles are dummy slots. The atom-to-role map will be assumed injective
where internal pool permutations are used. -/
noncomputable def fanRoleCarrier {R n ν : ℕ} (good : Fin R → Fin n)
    (item : Fin ν → Fin n) (role : Fin R → Fin ν) (π : Equiv.Perm (Fin ν)) :
    FanEdge R → Fin n := Sum.elim good (fun i => item (π.symm (role i)))

/-- Rejected slots in an actual history. The history restriction excludes
unseen items; rejection is the complement of the actual accepted prefix. -/
noncomputable def fanPrefixRejectedSlots {Ω : Type} {n ν : ℕ} (P : TimedPolicy Ω n)
    (cap : ℕ) (seed : Ω) (times : Fin n → ℝ) (history : List (Fin n))
    (item : Fin ν → Fin n) (f : Objective n) : Finset (Fin ν) := by
  classical
  exact univ.filter (fun i => item i ∈ history.toFinset ∧
    item i ∉ (timedRunList P cap f seed times history).accepted)

/-- The precise generic input proved by W2 as
`Transfer.exists_pair_pool_sampling`. It is a finite internal-permutation
sampling theorem, with no fan premise or secretary hardness conclusion. Its
permutation average agrees definitionally with this workstream's average. -/
def TransferInternalPoolSampling : Prop := ∀ (ν : ℕ) (B Q : Finset (Fin ν)), Q.Nonempty →
    ∃ p : ℕ, ∃ twist : Equiv.Perm (Fin p) → Equiv.Perm (Fin ν),
      (∀ ρ r, r ∈ B \ Q → twist ρ r = r) ∧
      ∀ (π : Equiv.Perm (Fin ν)) (S : Finset (Fin ν)) (accept : Equiv.Perm (Fin p) → ℝ),
        (∀ ρ, 0 ≤ accept ρ ∧ accept ρ ≤ 1) →
        permutationAverage (fun ρ => accept ρ*((S.card : ℝ)/ν -
          ((Q.image (twist ρ*π).symm ∩ S).card : ℝ)/Q.card)) ≤
          (B.card : ℝ)/ν + 1/Real.sqrt (Q.card : ℝ)

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedDeficitStatements -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

/-- `bu3:shared`, in a form uniform over every rejected set: the canonical
maximum positive deficit is o(M). The only owner-law input is a small
expected empirical discrepancy; no policy decisions are measured. -/
def GroupedSharedDeficitExpected : Prop := ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∃ Q : ℕ, 1 ≤ Q ∧ ∀ n q : ℕ, 1 ≤ n → Q ≤ q →
    ∀ (μ : Measure (Fin n → FanTime)), IsProbabilityMeasure μ →
    Integrable (fun t => empiricalError t) μ → (∫ t, empiricalError t ∂μ) ≤ δ →
    sharedOwnerMean q μ (fun t τ z => groupedSharedDeficit τ t z) ≤ (n*q : ℝ)*ε

/-- `bu3:credit`, in a form uniform over every rejected set: the canonical
maximum positive deficit is o(R), R=12M. The finite error constants differ
from the paper, but the asymptotic uniformity is preserved. -/
def GroupedCreditDeficitExpected : Prop := ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∃ Q : ℕ, 1 ≤ Q ∧ ∀ n q : ℕ, 1 ≤ n → Q ≤ q →
    ∀ (μ : Measure (Fin n → FanTime)), IsProbabilityMeasure μ →
    Integrable (fun t => empiricalError t) μ → (∫ t, empiricalError t ∂μ) ≤ δ →
    sharedOwnerMean q μ (fun t τ z => groupedCreditDeficit τ t z) ≤ 12*(n*q : ℝ)*ε

/-- Pointwise carried-objective portion of the proof of `bu3:thm`:
`bu3:forest`, `bu3:credit`, and `bu3:shared` are assembled with canonical
clock-only deficits. The baseline, hazard, and joint credit remain explicit;
this is not the completed level-process or hardness conclusion. The inline
rank-minus-bad-count expression is the fan component value. -/
def GroupedCarriedScore : Prop := ∀ n q g : ℕ,
    ∀ (τ : Equiv.Perm (Fin (n*q))) (t : Fin n → FanTime) (z : Fin (12*(n*q)) → ℝ)
      (carrier : FanEdge (12*(n*q)) → Fin g) (ownerItem : Fin n → Fin g),
    (∀ i, carrier (.inl i)=ownerItem (spokeOwner τ (groupOf i))) →
    ∀ out : Finset (Fin g),
    let Z := univ.filter (fun a => ownerItem a ∉ out)
    let T := retainedBad (groupedOwnedClocks τ (fun a => t a) z)
    let A := T.filter (fun i => carrier (.inr i) ∈ out)
    let atoms := fanCarriedAtoms carrier out
    (fanRank atoms : ℝ)-(atoms ∩ univ.image Sum.inr).card ≤
      (12*(n*q) : ℝ)-T.card+(T\A).card-
      12*(n*q : ℝ)*groupedGammaCredit t Z-(n*q : ℝ)*sigma ((Z.card : ℝ)/n)-
      (internalSelected (T\A) (rejectedBlocks τ Z)).card+
      groupedCreditDeficit τ t z+groupedSharedDeficit τ t z

end SubmodularSecretary.FanBound
end

/-! ## FanBound.FanReferenceModel -/
section
/-! Strict-prefix reference oracle for the actual fan component. -/
namespace SubmodularSecretary.FanBound
open Finset

/-- Roles revealed strictly before slot j, retaining only carriers in S.
This definition takes the observed list, not a completed role permutation. -/
noncomputable def fanPrefixRoles {n ν : ℕ} (item : Fin ν → Fin n)
    (j : Fin ν) (l : List (Fin ν)) (S : Finset (Fin n)) : Finset (Fin ν) := by
  classical
  exact univ.filter (fun r => ∃ i : Fin ν, i < j ∧ item i ∈ S ∧ l[i.val]?=some r)

noncomputable def fanPrefixAtoms {R n ν : ℕ} (good : Fin R → Fin n)
    (item : Fin ν → Fin n) (role : Fin R → Fin ν)
    (j : Fin ν) (l : List (Fin ν)) (S : Finset (Fin n)) : Finset (FanEdge R) := by
  classical
  exact univ.filter (Sum.elim (fun i => good i ∈ S)
    (fun i => role i ∈ fanPrefixRoles item j l S))

/-- Other components are fixed in this local oracle. Multi-component
transfer assembly remains a separate obligation. -/
noncomputable def fanReferenceObjective {R n ν : ℕ} (good : Fin R → Fin n)
    (item : Fin ν → Fin n) (role : Fin R → Fin ν) (w : ℝ) (other : Objective n)
    (j : Fin ν) (l : List (Fin ν)) : Objective n :=
  fun S => other S+w*((fanRank (fanPrefixAtoms good item role j l S) : ℝ)-
    ((fanPrefixAtoms good item role j l S) ∩ (univ : Finset (Fin R)).image Sum.inr).card)

noncomputable def fanTimedRejection {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n)
    (cap : ℕ) (f : Objective n) (seed : Ω) (times : Fin n → ℝ)
    (history : List (Fin n)) (e : Fin n) : ℝ := by
  classical
  exact if e ∈ (timedRunList P cap f seed times history).accepted then 0 else 1

end SubmodularSecretary.FanBound
end

/-! ## FanBound.HazardStatements -/
section
/-! Prefix-constrained inventory interface for the `bh:hazard` argument.
The actual oracle/deletion-decision and fan-inventory bridges are separate
obligations; this layer does not identify abstract roles with a full run. -/
namespace SubmodularSecretary.FanBound
open Finset

/-- Number of currently eligible hidden roles after a strict prefix. -/
noncomputable def roleInventory {ν : ℕ} (E : List (Fin ν) → Finset (Fin ν))
    (l : List (Fin ν)) : ℕ := (E l \ l.toFinset).card

noncomputable def roleRate {ν : ℕ} (j : Fin ν)
    (E : List (Fin ν) → Finset (Fin ν)) (l : List (Fin ν)) : ℝ :=
  (roleInventory E l : ℝ)/(ν-j.val : ℕ)

/-- Finite predictable-inventory estimate used by `bh:hazard`. The eligible
roles E and deletion decision D see only the strict prefix. A global good event
may depend on the whole permutation; it is used only to charge failures.
The bound pays one per late target role and at most |W| on a failed run. -/
def PredictableInventoryBound : Prop :=
  ∀ (ν : ℕ) (W : Finset (Fin ν))
    (E : Fin ν → List (Fin ν) → Finset (Fin ν))
    (D : Fin ν → List (Fin ν) → ℝ),
    (∀ j l, E j l ⊆ W) → (∀ j l, 0 ≤ D j l ∧ D j l ≤ 1) →
  ∀ (c : Fin ν → ℝ), (∀ j, 0 ≤ c j) →
  ∀ (early : Finset (Fin ν)) (G : Finset (Equiv.Perm (Fin ν))),
    (∀ π ∈ G, ∀ j ∈ early, roleRate j (E j) (arrivalPrefix π j.val) ≤ c j) →
    permutationAverage (fun π => ∑ j : Fin ν,
      if π j ∈ E j (arrivalPrefix π j.val) then D j (arrivalPrefix π j.val) else 0) ≤
      (∑ j ∈ early, c j*permutationAverage (fun π => D j (arrivalPrefix π j.val)))+
      permutationAverage (fun π => ∑ j : Fin ν,
        if j ∉ early ∧ π j ∈ E j (arrivalPrefix π j.val) then (1 : ℝ) else 0)+
      W.card*permutationAverage (fun π => if π ∉ G then (1 : ℝ) else 0)

end SubmodularSecretary.FanBound
end

/-! ## FanBound.FanCarrierModel -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Reassign only the target bad edges B to carrier roles. All spoke times
and all other bad-edge times are held fixed, as in the conditioning of
`bh:hazard`. The role map e need only be injective on B. -/
noncomputable def stagedFanClocks {R ν : ℕ} (u v : Fin R → ℝ)
    (B : Finset (Fin R)) (e : Fin R → Fin ν) (a : Fin ν → ℝ)
    (π : Equiv.Perm (Fin ν)) : FanEdge R → ℝ := by
  classical
  exact Sum.elim u (fun i => if i ∈ B then a (π.symm (e i)) else v i)

/-- The graph known from the strict carrier-role prefix at a fixed time.
Target bad edges depend only on membership of their role in the prefix. -/
noncomputable def prefixFanEdges {R ν : ℕ} (u v : Fin R → ℝ)
    (B : Finset (Fin R)) (e : Fin R → Fin ν) (t : ℝ)
    (l : List (Fin ν)) : Finset (FanEdge R) := by
  classical
  exact univ.filter (Sum.elim (fun i => u i < t)
    (fun i => if i ∈ B then e i ∈ l else v i < t))

/-- Eligible roles of target bad edges. Their endpoints are disconnected in
the prefix graph. Removing already revealed roles gives the actual inventory. -/
noncomputable def eligibleFanRoles {R ν : ℕ} (u v : Fin R → ℝ)
    (B : Finset (Fin R)) (e : Fin R → Fin ν) (t : ℝ)
    (l : List (Fin ν)) : Finset (Fin ν) := by
  classical
  exact (B.filter (fun i => ¬(fanGraph (prefixFanEdges u v B e t l)).Reachable i.castSucc i.succ)).image e

/-- Actual finite-fan inventory equals the number of still hidden eligible
roles. The carrier timestamps are strictly increasing; their almost-sure
ordering in the transfer clock model remains a model bridge. -/
def FanCarrierInventory : Prop := ∀ R ν (u v : Fin R → ℝ) (B : Finset (Fin R))
  (e : Fin R → Fin ν), Set.InjOn e (B : Set (Fin R)) →
  ∀ a : Fin ν → ℝ, StrictMono a → ∀ (π : Equiv.Perm (Fin ν)) (j : Fin ν),
    roleInventory (eligibleFanRoles u v B e (a j)) (arrivalPrefix π j.val) =
    inventory (stagedFanClocks u v B e a π) B (a j)

/-- The next role is eligible precisely when it carries a target bad edge
that belongs to the actual retained set. This identifies the counted hits in
`bh:hazard` without assuming that the algorithm's decisions are independent. -/
def FanCarrierHit : Prop := ∀ R ν (u v : Fin R → ℝ) (B : Finset (Fin R))
  (e : Fin R → Fin ν) (a : Fin ν → ℝ), StrictMono a →
  ∀ (π : Equiv.Perm (Fin ν)) (j : Fin ν),
    π j ∈ eligibleFanRoles u v B e (a j) (arrivalPrefix π j.val) ↔
    ∃ i ∈ B, e i=π j ∧ i ∈ retainedBad (stagedFanClocks u v B e a π)

end SubmodularSecretary.FanBound
end

/-! ## FanBound.FanPartialReferenceModel -/
section
/-! The class-restricted role oracle used by the fan hazard bounds. -/
namespace SubmodularSecretary.FanBound
open Finset

/-- Only bad edges in B are reassigned. All good carriers and the other bad
carriers are fixed. The role map need only be injective on B. -/
noncomputable def fanPartialRoleCarrier {R n ν : ℕ} (base : FanEdge R → Fin n)
    (item : Fin ν → Fin n) (B : Finset (Fin R)) (role : Fin R → Fin ν)
    (π : Equiv.Perm (Fin ν)) : FanEdge R → Fin n := by
  classical
  exact Sum.elim (fun i => base (.inl i))
    (fun i => if i ∈ B then item (π.symm (role i)) else base (.inr i))

noncomputable def fanPartialPrefixAtoms {R n ν : ℕ} (base : FanEdge R → Fin n)
    (item : Fin ν → Fin n) (B : Finset (Fin R)) (role : Fin R → Fin ν)
    (j : Fin ν) (l : List (Fin ν)) (S : Finset (Fin n)) : Finset (FanEdge R) := by
  classical
  exact univ.filter (Sum.elim (fun i => base (.inl i) ∈ S)
    (fun i => if i ∈ B then role i ∈ fanPrefixRoles item j l S else base (.inr i) ∈ S))

noncomputable def fanPartialReference {R n ν : ℕ} (base : FanEdge R → Fin n)
    (item : Fin ν → Fin n) (B : Finset (Fin R)) (role : Fin R → Fin ν)
    (w : ℝ) (other : Objective n) (j : Fin ν) (l : List (Fin ν)) : Objective n :=
  fun S => other S+w*((fanRank (fanPartialPrefixAtoms base item B role j l S) : ℝ)-
    ((fanPartialPrefixAtoms base item B role j l S) ∩ (univ : Finset (Fin R)).image Sum.inr).card)

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedEligibilityModel -/
section
namespace SubmodularSecretary.FanBound

/-- Eligibility in `bu3:hazard`: an internal edge has a late owner; a
boundary has at least one late incident owner. The hub has no owner. -/
def GroupedEligible {M : ℕ} (U : Fin M → ℝ) (s : ℝ) (i : Fin (12*M)) : Prop :=
  s < U (groupOf i) ∨ (i.val % 12 = 0 ∧ 0 < (groupOf i).val ∧ s < U ⟨(groupOf i).val-1,by have h := (groupOf i).isLt; omega⟩)

noncomputable def groupedEligibleCount {n q : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (t : Fin n → ℝ) (B : Finset (Fin (12*(n*q)))) (s : ℝ) : ℕ := by
  classical
  exact (B.filter (GroupedEligible (fun p => t (spokeOwner τ p)) s)).card

/-- The fan-specific eligible-population error in `bu3:hazard`. For every
fixed positive target density α, the expected positive excess over w*chiBlock
is o(w) as the number of owners grows, uniformly in q, the token placement,
the complete-block target class, and the carrier time s. -/
def GroupedEligibilityExpected : Prop := ∀ α ε : ℝ, 0 < α → 0 < ε →
  ∃ N : ℕ, 1 ≤ N ∧ ∀ n q : ℕ, N ≤ n → 1 ≤ q →
  ∀ (τ : Equiv.Perm (Fin (n*q))) (S : Finset (Fin (n*q))),
    α*(n*q : ℝ) ≤ S.card → ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 →
    (∫ t, max ((groupedEligibleCount τ t (groupVertices S) s : ℝ)-12*S.card*chiBlock s) 0
      ∂uniformClocks n) ≤ 12*S.card*ε

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedCarrierHazardModel -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

/-- Grouped owner clocks with the bad edges of a target class assigned to
carrier roles. This is the actual fan clock assignment used in `bu3:hazard`. -/
noncomputable def stagedGroupedClocks {n q ν : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (t : Fin n → ℝ) (v : Fin (12*(n*q)) → ℝ) (S : Finset (Fin (n*q)))
    (e : Fin (12*(n*q)) → Fin ν) (a : Fin ν → ℝ) (π : Equiv.Perm (Fin ν)) :=
  stagedFanClocks (fun i => t (spokeOwner τ (groupOf i))) v (groupVertices S) e a π

/-- Number (or fractional mass) of rejected retained target edges. Under an
injective role map, each such edge is counted exactly at its carrier slot. -/
noncomputable def groupedCarrierHitCount {n q ν : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (v : Fin (12*(n*q)) → ℝ) (S : Finset (Fin (n*q)))
    (e : Fin (12*(n*q)) → Fin ν) (a : Fin ν → ℝ)
    (R : (Fin n → ℝ) → Equiv.Perm (Fin ν) → Fin ν → ℝ)
    (t : Fin n → ℝ) (π : Equiv.Perm (Fin ν)) : ℝ := by
  classical
  exact ∑ j : Fin ν, if ∃ i ∈ groupVertices S, e i=π j ∧
    i ∈ retainedBad (stagedGroupedClocks τ t v S e a π) then R t π j else 0

/-- Finite-owner approximation to `bu3:hazard` for actual retained grouped-fan
edges. The explicit transfer inputs are a strict-prefix reference decision,
agreement on retained hits, and a total decision-change budget b. The
remaining errors are wb/ν+2√w+wε, uniformly over placements, class sizes of
fixed positive density, and positive q. Converting the weighted slot sum to
the lower-level rejection measure and supplying the actual policy/oracle
coupling remain transfer-model obligations; neither is assumed implicitly. -/
def GroupedCarrierHazard : Prop := ∀ α ε : ℝ, 0 < α → 0 < ε →
  ∃ N : ℕ, 1 ≤ N ∧ ∀ n q ν : ℕ, N ≤ n → 1 ≤ q → 0 < ν →
  ∀ (τ : Equiv.Perm (Fin (n*q))) (S : Finset (Fin (n*q))),
  α*(n*q : ℝ) ≤ S.card →
  ∀ (e : Fin (12*(n*q)) → Fin ν), Set.InjOn e (groupVertices S : Set _) →
  ∀ (v : Fin (12*(n*q)) → ℝ) (a : Fin ν → ℝ), (∀ j, a j ∈ Set.Icc (0 : ℝ) 1) →
  ∀ (D : (Fin n → ℝ) → Fin ν → List (Fin ν) → ℝ)
    (R : (Fin n → ℝ) → Equiv.Perm (Fin ν) → Fin ν → ℝ),
  (∀ t j l, 0 ≤ D t j l ∧ D t j l ≤ 1) →
  (∀ t π j, 0 ≤ R t π j ∧ R t π j ≤ 1) →
  (∀ t π j, (∃ i ∈ groupVertices S, e i=π j ∧
    i ∈ retainedBad (stagedGroupedClocks τ t v S e a π)) →
    R t π j = D t j (arrivalPrefix π j.val)) →
  ∀ b : ℝ, (∀ t π, (∑ j : Fin ν, |D t j (arrivalPrefix π j.val)-R t π j|) ≤ b) →
  Integrable (fun t => permutationAverage (groupedCarrierHitCount τ v S e a R t)) (uniformClocks n) →
  Integrable (fun t => permutationAverage (fun π => ∑ j : Fin ν, chiBlock (a j)*R t π j))
    (uniformClocks n) →
  (∫ t, permutationAverage (groupedCarrierHitCount τ v S e a R t) ∂uniformClocks n) ≤
    (12*S.card : ℝ)/ν*(∫ t, permutationAverage (fun π => ∑ j : Fin ν, chiBlock (a j)*R t π j)
      ∂uniformClocks n)+(12*S.card : ℝ)/ν*b+2*Real.sqrt (12*S.card)+12*S.card*ε

noncomputable def slotRejectionDecision {n ν : ℕ}
    (Z : (Fin n → ℝ) → Equiv.Perm (Fin ν) → Finset (Fin ν))
    (t : Fin n → ℝ) (π : Equiv.Perm (Fin ν)) (j : Fin ν) : ℝ := by
  classical
  exact if j ∈ Z t π then 1 else 0

/-- `bu3:hazard`, for fixed lower-level carrier times and every measurable
adaptive rejected-slot rule. For each positive class density and error ε,
large n and a reference/actual decision discrepancy at most νε/3 imply
E X ≤ w(E ∫chiBlock dλ+ε). All fan-specific error terms have vanished
uniformly in q, placement, the role injection, and the other bad-edge clocks.
The strict-prefix oracle agreement and discrepancy hypotheses are the
explicit transfer-model inputs. Random lower-level clocks may be integrated
once the transfer construction supplies this conditional model. -/
def GroupedRejectionHazard : Prop := ∀ α ε : ℝ, 0 < α → 0 < ε →
  ∃ N : ℕ, 1 ≤ N ∧ ∀ n q ν : ℕ, N ≤ n → 1 ≤ q → 0 < ν →
  ∀ (τ : Equiv.Perm (Fin (n*q))) (S : Finset (Fin (n*q))),
  α*(n*q : ℝ) ≤ S.card →
  ∀ (e : Fin (12*(n*q)) → Fin ν), Set.InjOn e (groupVertices S : Set _) →
  ∀ (v : Fin (12*(n*q)) → ℝ) (a : Fin ν → FanTime)
    (Z : (Fin n → ℝ) → Equiv.Perm (Fin ν) → Finset (Fin ν)),
  (∀ π, Measurable (fun t => Z t π)) →
  ∀ D : (Fin n → ℝ) → Fin ν → List (Fin ν) → ℝ,
  (∀ t j l, 0 ≤ D t j l ∧ D t j l ≤ 1) →
  (∀ t π j, (∃ i ∈ groupVertices S, e i=π j ∧
    i ∈ retainedBad (stagedGroupedClocks τ t v S e (fun k => (a k : ℝ)) π)) →
    slotRejectionDecision Z t π j = D t j (arrivalPrefix π j.val)) →
  (∀ t π, (∑ j : Fin ν, |D t j (arrivalPrefix π j.val)-slotRejectionDecision Z t π j|) ≤ (ν : ℝ)*ε/3) →
  (∫ t, permutationAverage (groupedCarrierHitCount τ v S e (fun k => (a k : ℝ))
      (slotRejectionDecision Z) t) ∂uniformClocks n) ≤
    (12*S.card : ℝ)*((∫ t, permutationAverage (fun π =>
      ∫ u, chiBlock (u : ℝ) ∂rejectionMeasure a (Z t π)) ∂uniformClocks n)+ε)

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedHazardExcessModel -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

/-- The clock-only population error in the finite-prior grouped hazard
estimate; it does not contain any policy decisions. -/
noncomputable def groupedHazardExcess {n q ν : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (t : Fin n → ℝ) (S : Finset (Fin (n*q))) (a : Fin ν → ℝ) : ℝ :=
  (1/(ν : ℝ))*∑ j : Fin ν,
    max ((groupedEligibleCount τ t (groupVertices S) (a j) : ℝ)-12*S.card*chiBlock (a j)) 0

/-- Uniform expectation of the clock-only error used to integrate the
whole-prior grouped hazard estimate without measurable policy decisions. -/
def GroupedHazardExcessExpected : Prop := ∀ α ε : ℝ, 0 < α → 0 < ε →
  ∃ N : ℕ, 1 ≤ N ∧ ∀ n q ν : ℕ, N ≤ n → 1 ≤ q → 0 < ν →
  ∀ (τ : Equiv.Perm (Fin (n*q))) (S : Finset (Fin (n*q))), α*(n*q : ℝ) ≤ S.card →
  ∀ a : Fin ν → ℝ, (∀ j, a j ∈ Set.Icc (0 : ℝ) 1) →
    (∫ t, groupedHazardExcess τ t S a ∂uniformClocks n) ≤ 12*S.card*ε

end SubmodularSecretary.FanBound
end

/-! ## FanBound.FanExecutionModel -/
section
/-! Proof-free local execution statements for the fan-specific parts of
`bh:hazard`, `bu3:hazard`, and `bu3:joint`. These retain their exact local
conditioning scope and do not assert the multi-level hardness reduction. -/
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

/-- A weighted fan component plus arbitrary fixed other components. Its
atoms are carried by the actual queried ground-set items. -/
noncomputable def fanCarrierObjective {R n : ℕ} (carrier : FanEdge R → Fin n)
    (w : ℝ) (other : Objective n) : Objective n :=
  fun S => other S+w*((fanRank (fanCarriedAtoms carrier S) : ℝ)-
    ((fanCarriedAtoms carrier S) ∩ (univ : Finset (Fin R)).image Sum.inr).card)

/-- `bu3:joint`, actual-policy one-owner credit over the complete outer role
prior in a local model where all bad fan roles share one carrier population.
Pool selection may depend on boundary slots and owner selection is fully adaptive.
The class-restricted variant is `GroupedJointClassPriorCredit` below. The explicit error remains to be integrated over clocks and
owner placement and summed across classes/owners for the full lemma. -/
def GroupedJointPriorCredit : Prop := ∀
    {Ω : Type} {M n ν : ℕ} (policy : TimedPolicy Ω n)
    (cap : ℕ) (seed : Ω) (times : Fin n → ℝ) (history : List (Fin n))
    (good : Fin (12*(M+1)) → Fin n) (item : Fin ν → Fin n)
    (role : Fin (12*(M+1)) → Fin ν) (hinj : Function.Injective role)
    (P : Finset (Fin M)) (s : ℝ) (U : Fin (M+1) → ℝ)
    (hgood : ∀ i, times (good i)=U (groupOf i))
    (hpast : ∀ e ∈ history.toFinset, times e < s)
    (hU : ∀ p ∈ P, s ≤ U p.castSucc) (w : ℝ) (other : Objective n) (A : ℝ)
    (select : Equiv.Perm (Fin ν) → ℝ), (∀ π, 0 ≤ select π ∧ select π ≤ 1) →
    let pool := fun (π : Equiv.Perm (Fin ν)) => isolatedFanPool P s (fun i => times (item (π.symm (role i))))
    let Q : Equiv.Perm (Fin ν) → Finset (Fin (12*(M+1))) := fun π => poolInternalEdges (pool π)
    let F : Equiv.Perm (Fin ν) → Objective n := fun π S => fanCarrierObjective (fanRoleCarrier good item role π) w other S
    let Z : Equiv.Perm (Fin ν) → Finset (Fin ν) := fun π => fanPrefixRejectedSlots policy cap seed times history item (F π)
    permutationAverage (fun π => select π*(A*((Z π).card : ℝ)/ν-
      (((Q π).filter (fun i => π.symm (role i) ∈ Z π)).card : ℝ))) ≤
    permutationAverage (fun π => |(11*(pool π).card : ℝ)-A|+
      Real.sqrt (11*(pool π).card)+(11*(pool π).card : ℝ)*((12*(M+1) : ℝ)/ν))

/-- `bu3:hazard`, local finite-prior form for the actual final policy output.
Only the designated complete-block class is reassigned; the other objective
components are fixed. The population excess is clock-only, and no policy
measurability premise is imposed. Full multi-component assembly is separate. -/
def GroupedPolicyHazardFinitePrior : Prop := ∀ {Ω : Type} {n q ν g : ℕ} (hν : 0 < ν)
    (policy : TimedPolicy Ω g) (cap : ℕ) (seed : Ω) (times : Fin g → ℝ)
    (base : FanEdge (12*(n*q)) → Fin g)
    (item : Fin ν → Fin g) (τ : Equiv.Perm (Fin (n*q))) (t : Fin n → ℝ)
    (S : Finset (Fin (n*q))) (role : Fin (12*(n*q)) → Fin ν)
    (hinj : Set.InjOn role (groupVertices S : Set _))
    (hslots : StrictMono (fun j => times (item j)))
    (hgood : ∀ i, times (base (.inl i))=t (spokeOwner τ (groupOf i)))
    (howner : ∀ j k, times (item j) ≠ t k)
    (hbad : ∀ j i, i ∉ groupVertices S → times (base (.inr i)) ≠ times (item j))
    (w : ℝ) (other : Objective g),
    let F := fun π S' => fanCarrierObjective (fanPartialRoleCarrier base item (groupVertices S) role π) w other S'
    let A := fun π j => if item j ∈ timedOutput policy cap (F π) seed times then (0 : ℝ) else 1
    permutationAverage (groupedCarrierHitCount τ (fun i => times (base (.inr i))) S role
      (fun j => times (item j)) (fun _ => A) t) ≤
      (12*S.card : ℝ)/ν*permutationAverage (fun π => ∑ j : Fin ν, chiBlock (times (item j))*A π j)+
      (12*S.card : ℝ)/ν*(12*S.card)+2*Real.sqrt (12*S.card)+
      (1/(ν : ℝ))*∑ j : Fin ν,
        max ((groupedEligibleCount τ t (groupVertices S) (times (item j)) : ℝ)-
          12*S.card*chiBlock (times (item j))) 0

/-- `bu3:joint`, uniform expected clock-only error of the actual outer-prior
credit, including owner placement and bad-role placement. This integrates
no policy-dependent quantity. -/
def GroupedJointRoleError : Prop := ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, 1 ≤ Q ∧
    ∀ n q M ν : ℕ, 1 ≤ n → Q ≤ q →
    ∀ (owner : Fin n) (S : Finset (Fin (n*q))) (e : Fin (M+1) ≃ Fin (n*q))
      (role : Fin (12*(M+1)) → Fin ν), Function.Injective role →
    ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 →
    permutationAverage (fun τ => permutationAverage (fun π => ∫ a,
      |11*((isolatedFanPool (ownerInteriorPool τ owner S e) s (fun i => a (π.symm (role i)))).card : ℝ)-
        11*(q : ℝ)*((S.card : ℝ)/(n*q : ℕ))*(1-s)^2|+
      Real.sqrt (11*(isolatedFanPool (ownerInteriorPool τ owner S e) s (fun i => a (π.symm (role i)))).card)+
      11*(isolatedFanPool (ownerInteriorPool τ owner S e) s (fun i => a (π.symm (role i)))).card*
        ((12*(M+1) : ℝ)/ν) ∂uniformClocks ν)) ≤
      11*q*ε+Real.sqrt (11*q)+11*q*((12*(M+1) : ℝ)/ν)

/-- `bu3:joint`, the class-restricted one-owner finite-prior credit. Outside-
class carriers are fixed and only class-role injectivity is required. The
candidate blocks' internal edges belong to the class; boundary edges may
lie outside it. The full level sum and conditional population embedding into
the global transfer family remain separate obligations. -/
def GroupedJointClassPriorCredit : Prop := ∀
    {Ω : Type} {M n ν : ℕ} (hνnat : 0 < ν) (policy : TimedPolicy Ω n)
    (cap : ℕ) (seed : Ω) (times : Fin n → ℝ) (history : List (Fin n))
    (base : FanEdge (12*(M+1)) → Fin n) (item : Fin ν → Fin n)
    (B : Finset (Fin (12*(M+1))))
    (role : Fin (12*(M+1)) → Fin ν) (hinj : Set.InjOn role (B : Set _))
    (P : Finset (Fin M)) (hPB : poolInternalEdges P ⊆ B) (s : ℝ) (U : Fin (M+1) → ℝ)
    (hgood : ∀ i, times (base (.inl i))=U (groupOf i))
    (hpast : ∀ e ∈ history.toFinset, times e < s)
    (hU : ∀ p ∈ P, s ≤ U p.castSucc) (w : ℝ) (other : Objective n) (A : ℝ)
    (select : Equiv.Perm (Fin ν) → ℝ), (∀ π, 0 ≤ select π ∧ select π ≤ 1) →
    let pool := fun (π : Equiv.Perm (Fin ν)) => isolatedFanPool P s (fun i => times (fanPartialRoleCarrier base item B role π (.inr i)))
    let Q : Equiv.Perm (Fin ν) → Finset (Fin (12*(M+1))) := fun π => poolInternalEdges (pool π)
    let F : Equiv.Perm (Fin ν) → Objective n := fun π S => fanCarrierObjective (fanPartialRoleCarrier base item B role π) w other S
    let Z : Equiv.Perm (Fin ν) → Finset (Fin ν) := fun π => fanPrefixRejectedSlots policy cap seed times history item (F π)
    permutationAverage (fun π => select π*(A*((Z π).card : ℝ)/ν-
      (((Q π).filter (fun i => π.symm (role i) ∈ Z π)).card : ℝ))) ≤
    permutationAverage (fun π => |(11*(pool π).card : ℝ)-A|+
      Real.sqrt (11*(pool π).card)+(11*(pool π).card : ℝ)*((B.card : ℝ)/ν))

/-- Uniform clock-only error for class-restricted joint credit, including
random owner placement and independent outside-class and carrier clocks. -/
def GroupedJointClassError : Prop := ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, 1 ≤ Q ∧
    ∀ n q M ν : ℕ, 1 ≤ n → Q ≤ q →
    ∀ (owner : Fin n) (S : Finset (Fin (n*q))) (e : Fin (M+1) ≃ Fin (n*q))
      (B : Finset (Fin (12*(M+1)))) (role : Fin (12*(M+1)) → Fin ν), Set.InjOn role (B : Set _) →
    ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 →
    permutationAverage (fun τ => permutationAverage (fun π => ∫ z : (Fin ν → ℝ) × (Fin (12*(M+1)) → ℝ),
      |11*((isolatedFanPool (ownerInteriorPool τ owner S e) s (fun i => if i ∈ B then z.1 (π.symm (role i)) else z.2 i)).card : ℝ)-
        11*(q : ℝ)*((S.card : ℝ)/(n*q : ℕ))*(1-s)^2|+
      Real.sqrt (11*(isolatedFanPool (ownerInteriorPool τ owner S e) s (fun i => if i ∈ B then z.1 (π.symm (role i)) else z.2 i)).card)+
      11*(isolatedFanPool (ownerInteriorPool τ owner S e) s (fun i => if i ∈ B then z.1 (π.symm (role i)) else z.2 i)).card*
        ((B.card : ℝ)/ν) ∂((uniformClocks ν).prod (uniformClocks (12*(M+1)))))) ≤
      11*q*ε+Real.sqrt (11*q)+11*q*((B.card : ℝ)/ν)

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedCarrierHazardAEModel -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

/-- Almost-everywhere oracle form of the conditional grouped hazard estimate.
This permits the null set of owner/carrier timestamp ties, without imposing
impossible everywhere clock-separation hypotheses. The same explicit
integrability and local conditional-model scope as GroupedCarrierHazard apply. -/
def GroupedCarrierHazardAE : Prop := ∀ α ε : ℝ, 0 < α → 0 < ε →
  ∃ N : ℕ, 1 ≤ N ∧ ∀ n q ν : ℕ, N ≤ n → 1 ≤ q → 0 < ν →
  ∀ (τ : Equiv.Perm (Fin (n*q))) (S : Finset (Fin (n*q))),
  α*(n*q : ℝ) ≤ S.card →
  ∀ (e : Fin (12*(n*q)) → Fin ν), Set.InjOn e (groupVertices S : Set _) →
  ∀ (v : Fin (12*(n*q)) → ℝ) (a : Fin ν → ℝ), (∀ j, a j ∈ Set.Icc (0 : ℝ) 1) →
  ∀ (D : (Fin n → ℝ) → Fin ν → List (Fin ν) → ℝ)
    (R : (Fin n → ℝ) → Equiv.Perm (Fin ν) → Fin ν → ℝ),
  (∀ t j l, 0 ≤ D t j l ∧ D t j l ≤ 1) →
  (∀ t π j, 0 ≤ R t π j ∧ R t π j ≤ 1) →
  (∀ᵐ t ∂uniformClocks n, ∀ π j, (∃ i ∈ groupVertices S, e i=π j ∧
    i ∈ retainedBad (stagedGroupedClocks τ t v S e a π)) →
    R t π j = D t j (arrivalPrefix π j.val)) →
  ∀ b : ℝ, (∀ᵐ t ∂uniformClocks n, ∀ π, (∑ j : Fin ν, |D t j (arrivalPrefix π j.val)-R t π j|) ≤ b) →
  Integrable (fun t => permutationAverage (groupedCarrierHitCount τ v S e a R t)) (uniformClocks n) →
  Integrable (fun t => permutationAverage (fun π => ∑ j : Fin ν, chiBlock (a j)*R t π j))
    (uniformClocks n) →
  (∫ t, permutationAverage (groupedCarrierHitCount τ v S e a R t) ∂uniformClocks n) ≤
    (12*S.card : ℝ)/ν*(∫ t, permutationAverage (fun π => ∑ j : Fin ν, chiBlock (a j)*R t π j)
      ∂uniformClocks n)+(12*S.card : ℝ)/ν*b+2*Real.sqrt (12*S.card)+12*S.card*ε

end SubmodularSecretary.FanBound
end

/-! ## RemainingVariance -/
section
/-! A without-replacement second-moment bound, derived from permutation
averaging. Independence of the remaining labels is never assumed. -/
namespace SubmodularSecretary
open Finset

theorem permutationAverage_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (X : ι → Equiv.Perm (Fin n) → ℝ) :
    permutationAverage (fun π => ∑ i ∈ s, X i π) = ∑ i ∈ s, permutationAverage (X i) := by
  unfold permutationAverage
  rw [sum_comm,mul_sum]

theorem permutation_coordinate_average {n : ℕ} (hn : 0 < n) (z : Fin n → ℝ) (r : Fin n) :
    permutationAverage (fun π : Equiv.Perm (Fin n) => z (π r)) = (∑ i, z i)/(n : ℝ) := by
  let j : Fin n := ⟨0,hn⟩
  have hnext := permutation_next_average j (fun _ i => z i)
  have hs := Equiv.sum_comp (Equiv.mulRight (Equiv.swap j r))
    (fun π : Equiv.Perm (Fin n) => z (π j))
  change (∑ π : Equiv.Perm (Fin n), z ((π*Equiv.swap j r) j)) = _ at hs
  simp only [Equiv.Perm.mul_apply,Equiv.swap_apply_left] at hs
  have he : permutationAverage (fun π : Equiv.Perm (Fin n) => z (π r)) =
      permutationAverage (fun π : Equiv.Perm (Fin n) => z (π j)) := by
    unfold permutationAverage; rw [hs]
  simp only [j,Nat.sub_zero,arrivalRemaining,arrivalPrefix,List.take_zero,List.map_nil,List.toFinset_nil,
    sdiff_empty,permutationAverage_const] at hnext
  rw [he]
  apply (eq_div_iff (by exact_mod_cast hn.ne')).mpr
  simpa only [mul_comm] using hnext

theorem permutation_remaining_average {n : ℕ} (hn : 0 < n) (z : Fin n → ℝ) (j : ℕ) :
    permutationAverage (fun π => ∑ i ∈ arrivalRemaining π j, z i) =
      ((n-j : ℕ) : ℝ)/(n : ℝ)*(∑ i, z i) := by
  classical
  let positions : Finset (Fin n) := univ.filter (fun r => j ≤ r.val)
  have he (π : Equiv.Perm (Fin n)) :
      (∑ i ∈ arrivalRemaining π j, z i) = ∑ r ∈ positions, z (π r) := by
    symm
    apply sum_equiv π
    · intro r; simp [positions]
    · intro _ _; rfl
  simp_rw [he]
  rw [permutationAverage_sum]
  simp_rw [permutation_coordinate_average hn]
  have hc : positions.card = n-j := by
    have h := arrivalRemaining_card (1 : Equiv.Perm (Fin n)) j
    have he : positions = arrivalRemaining (1 : Equiv.Perm (Fin n)) j := by
      ext r
      simp only [positions,mem_filter,mem_univ,true_and,mem_arrivalRemaining]
      rfl
    rwa [← he] at h
  simp only [sum_const,nsmul_eq_mul,hc]
  ring

noncomputable def remainingSum {n : ℕ} (z : Fin n → ℝ) (π : Equiv.Perm (Fin n)) (j : ℕ) : ℝ :=
  ∑ i ∈ arrivalRemaining π j, z i

theorem remainingSum_succ {n : ℕ} (z : Fin n → ℝ) (π : Equiv.Perm (Fin n)) (j : Fin n) :
    remainingSum z π (j.val+1) = remainingSum z π j.val-z (π j) := by
  unfold remainingSum
  rw [arrivalRemaining_succ, sum_erase_eq_sub (by simp)]

theorem remaining_square_recurrence {n : ℕ} (z : Fin n → ℝ) (j : Fin n) :
    ((n-j.val : ℕ) : ℝ)*permutationAverage (fun π => (remainingSum z π (j.val+1))^2) =
      (((n-j.val : ℕ) : ℝ)-2)*permutationAverage (fun π => (remainingSum z π j.val)^2) +
        permutationAverage (fun π => ∑ i ∈ arrivalRemaining π j.val, (z i)^2) := by
  have hn := permutation_next_average j (fun l i => ((∑ a ∈ univ\l.toFinset, z a)-z i)^2)
  change ((n-j.val : ℕ) : ℝ)*permutationAverage (fun π => (remainingSum z π j.val-z (π j))^2) =
    permutationAverage (fun π => ∑ i ∈ arrivalRemaining π j.val, (remainingSum z π j.val-z i)^2) at hn
  simp_rw [← remainingSum_succ] at hn
  rw [hn]
  have he (π : Equiv.Perm (Fin n)) :
      (∑ i ∈ arrivalRemaining π j.val, (remainingSum z π j.val-z i)^2) =
        (((n-j.val : ℕ) : ℝ)-2)*(remainingSum z π j.val)^2+
          ∑ i ∈ arrivalRemaining π j.val, (z i)^2 := by
    calc
      _ = ∑ i ∈ arrivalRemaining π j.val, ((remainingSum z π j.val)^2-
          2*remainingSum z π j.val*z i+(z i)^2) := by apply sum_congr rfl; intro i _; ring
      _ = _ := by
        rw [sum_add_distrib,sum_sub_distrib,sum_const,← mul_sum,arrivalRemaining_card,nsmul_eq_mul]
        change _*(remainingSum z π j.val)^2-2*remainingSum z π j.val*remainingSum z π j.val+_ = _
        ring
  simp_rw [he]
  rw [permutationAverage_add,permutationAverage_mul]

theorem remaining_second_moment {n : ℕ} (hn : 0 < n) (z : Fin n → ℝ)
    (hz : ∑ i, z i = 0) (j : ℕ) (hj : j < n) :
    permutationAverage (fun π => (remainingSum z π j)^2) ≤
      ((n-j : ℕ) : ℝ)/(n : ℝ)*(∑ i, (z i)^2) := by
  induction j with
  | zero =>
    have he (π : Equiv.Perm (Fin n)) : remainingSum z π 0 = 0 := by
      simpa [remainingSum,arrivalRemaining,arrivalPrefix] using hz
    simp_rw [he]
    rw [permutationAverage_const]
    norm_num only [zero_pow (by norm_num : 2 ≠ 0)]
    positivity
  | succ j ih =>
    have hjn : j < n := by omega
    have hi := ih hjn
    have hr := remaining_square_recurrence z ⟨j,hjn⟩
    rw [permutation_remaining_average hn] at hr
    have hm : (2 : ℝ) ≤ (n-j : ℕ) := by exact_mod_cast (show 2 ≤ n-j by omega)
    have hm' : (0 : ℝ) < (n-(j+1) : ℕ) := by exact_mod_cast (show 0 < n-(j+1) by omega)
    have he : ((n-j : ℕ) : ℝ) = (n-(j+1) : ℕ)+1 := by
      exact_mod_cast (show n-j = n-(j+1)+1 by omega)
    have hmul := mul_le_mul_of_nonneg_left hi (show 0 ≤ ((n-j : ℕ) : ℝ)-2 by linarith)
    apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < (n-j : ℕ) by linarith)).mp
    calc
      _ = _ := hr
      _ ≤ (((n-j : ℕ) : ℝ)-2)*(((n-j : ℕ) : ℝ)/(n : ℝ)*(∑ i, (z i)^2)) +
          ((n-j : ℕ) : ℝ)/(n : ℝ)*(∑ i, (z i)^2) := add_le_add hmul le_rfl
      _ = _ := by rw [he]; ring

end SubmodularSecretary
end

/-! ## RemainingFluctuations -/
section
namespace SubmodularSecretary
open Finset

theorem permutationAverage_abs_le_sqrt {n : ℕ} (X : Equiv.Perm (Fin n) → ℝ) :
    permutationAverage (fun π => |X π|) ≤ Real.sqrt (permutationAverage (fun π => (X π)^2)) := by
  have hc : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by exact_mod_cast Fintype.card_pos
  have ha : 0 ≤ permutationAverage (fun π => |X π|) := by
    unfold permutationAverage
    positivity
  have hb : 0 ≤ permutationAverage (fun π => (X π)^2) := by
    unfold permutationAverage
    positivity
  have hs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Equiv.Perm (Fin n)))
    (fun π => |X π|) (fun _ => (1 : ℝ))
  simp only [mul_one,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,sq_abs] at hs
  have he (Y : Equiv.Perm (Fin n) → ℝ) :
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ)*permutationAverage Y = ∑ π, Y π := by
    rw [permutationAverage,← mul_assoc,mul_inv_cancel₀ hc.ne',one_mul]
  rw [← he (fun π => |X π|),← he (fun π => (X π)^2)] at hs
  have hsq : (permutationAverage (fun π => |X π|))^2 ≤ permutationAverage (fun π => (X π)^2) := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hc)).mp
    nlinarith only [hs]
  exact (Real.le_sqrt ha hb).mpr hsq

/-- The fluctuation estimate used for the fixed histogram. It is valid for
any zero-sum population, sampled without replacement in a uniform order. -/
theorem remaining_absolute_moment {n : ℕ} (hn : 0 < n) (z : Fin n → ℝ)
    (hz : ∑ i, z i = 0) (j : ℕ) (hj : j < n) :
    permutationAverage (fun π => |remainingSum z π j|) ≤
      Real.sqrt (((n-j : ℕ) : ℝ)/(n : ℝ)*(∑ i, (z i)^2)) :=
  (permutationAverage_abs_le_sqrt _).trans (Real.sqrt_le_sqrt (remaining_second_moment hn z hz j hj))

end SubmodularSecretary
end

/-! ## FanBound.ScheduledSamplingStatements -/
section
/-! Proof-free conditional sampling target for the grouped eligible roles. -/
namespace SubmodularSecretary.FanBound

/-- Finite generic sampling estimate used in `bu3:hazard`. The eligible set
E_j can change with the carrier slot, but is fixed before sampling the role
permutation. Decisions depend only on the strict revealed prefix. Every row
has at most w eligible roles. No independence of the decisions is assumed. -/
def ScheduledEligibleSampling : Prop := ∀ ν : ℕ, 0 < ν →
  ∀ (E : Fin ν → Finset (Fin ν)) (w : ℝ), 0 ≤ w →
  (∀ j, ((E j).card : ℝ) ≤ w) →
  ∀ D : Fin ν → List (Fin ν) → ℝ, (∀ j l, 0 ≤ D j l ∧ D j l ≤ 1) →
  permutationAverage (fun π => ∑ j : Fin ν,
    if π j ∈ E j then D j (arrivalPrefix π j.val) else 0) ≤
  permutationAverage (fun π => ∑ j : Fin ν,
    ((E j).card : ℝ)/ν * D j (arrivalPrefix π j.val))+2*Real.sqrt w

/-- Scheduled invisible-role estimate with actual decisions R. The reference
D sees only the strict prefix; counted invisible hits are dominated by D on
eligible roles, and the total changed-decision cost is b. The population
error has the same w*b/ν + 2√w form as fixed-set invisible sampling. -/
def ScheduledInvisibleSampling : Prop := ∀ ν : ℕ, 0 < ν →
  ∀ (E : Fin ν → Finset (Fin ν)) (w : ℝ), 0 ≤ w →
  (∀ j, ((E j).card : ℝ) ≤ w) →
  ∀ D : Fin ν → List (Fin ν) → ℝ, (∀ j l, 0 ≤ D j l ∧ D j l ≤ 1) →
  ∀ (R : Equiv.Perm (Fin ν) → Fin ν → ℝ) (X : Equiv.Perm (Fin ν) → ℝ) (b : ℝ),
  (∀ π, X π ≤ ∑ j : Fin ν, if π j ∈ E j then D j (arrivalPrefix π j.val) else 0) →
  (∀ π, (∑ j : Fin ν, |D j (arrivalPrefix π j.val)-R π j|) ≤ b) →
  permutationAverage X ≤
    permutationAverage (fun π => ∑ j : Fin ν, ((E j).card : ℝ)/ν * R π j)+
    w/ν*b+2*Real.sqrt w

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedCreditExpectedModel -/
section
/-! Expected grouped-credit targets with the generic owner-arrival input
separated from all fan-specific probability estimates. -/
namespace SubmodularSecretary.FanBound
open MeasureTheory

/-- Finite expected `bu3:credit` under any probability law of owner times,
independent of the uniform token permutation and carrier clocks. -/
def GroupedCreditExpectedFinite : Prop := ∀ n q : ℕ, 1 ≤ n → 1 ≤ q →
  ∀ (μ : Measure (Fin n → FanTime)), IsProbabilityMeasure μ →
  Integrable (fun t => empiricalError t) μ →
  ∀ ζ : ℝ, 0 < ζ → ζ < 1 →
  ∀ Z : (Fin n → FanTime) → Equiv.Perm (Fin (n*q)) → (Fin (12*(n*q)) → ℝ) → Finset (Fin n),
    (∀ τ, Measurable (fun v : (Fin n → FanTime) × (Fin (12*(n*q)) → ℝ) => Z v.1 τ v.2)) →
    12*(n*q : ℝ)*sharedOwnerMean q μ (fun t τ z => groupedGammaCredit t (Z t τ z))-
      4*(n*q : ℝ)*(∫ t, empiricalError t ∂μ)-22-
      208*Real.sqrt ((n*q : ℝ)*(n*Real.log 2+Real.log (1/ζ)))-48*(n*q : ℝ)*ζ ≤
    sharedOwnerMean q μ (fun t τ z => groupedRankCredit τ t z (Z t τ z))

/-- `bu3:credit`: sufficiently small expected empirical discrepancy and
sufficiently many blocks per owner give the paper's expected gamma credit,
uniformly in n, owner-time laws, and all measurable rejected-set rules. The
conditional concentration route needs no extra q²/n restriction. -/
def GroupedCreditExpected : Prop := ∀ ε : ℝ, 0 < ε →
  ∃ δ : ℝ, 0 < δ ∧ ∃ Q : ℕ, 1 ≤ Q ∧
  ∀ n q : ℕ, 1 ≤ n → Q ≤ q →
  ∀ (μ : Measure (Fin n → FanTime)), IsProbabilityMeasure μ →
  Integrable (fun t => empiricalError t) μ → (∫ t, empiricalError t ∂μ) ≤ δ →
  ∀ Z : (Fin n → FanTime) → Equiv.Perm (Fin (n*q)) → (Fin (12*(n*q)) → ℝ) → Finset (Fin n),
    (∀ τ, Measurable (fun v : (Fin n → FanTime) × (Fin (12*(n*q)) → ℝ) => Z v.1 τ v.2)) →
    12*(n*q : ℝ)*(sharedOwnerMean q μ (fun t τ z => groupedGammaCredit t (Z t τ z))-ε) ≤
    sharedOwnerMean q μ (fun t τ z => groupedRankCredit τ t z (Z t τ z))

/-- Paper `bu3:credit`, conditional on the same generic empirical-clock
convergence input as `bu3:shared`. The fan-specific finite bounds and all
adaptive rejected-set estimates are conclusions, not hypotheses. -/
def GroupedCreditOfEmpirical : Prop :=
  ∀ μ : (n : ℕ) → Measure (Fin n → FanTime), OwnerEmpiricalConvergence μ →
  ∀ ε : ℝ, 0 < ε → ∃ N Q : ℕ, 1 ≤ N ∧ 1 ≤ Q ∧
  ∀ n q : ℕ, N ≤ n → Q ≤ q →
  ∀ Z : (Fin n → FanTime) → Equiv.Perm (Fin (n*q)) → (Fin (12*(n*q)) → ℝ) → Finset (Fin n),
    (∀ τ, Measurable (fun v : (Fin n → FanTime) × (Fin (12*(n*q)) → ℝ) => Z v.1 τ v.2)) →
    12*(n*q : ℝ)*(sharedOwnerMean q (μ n) (fun t τ z => groupedGammaCredit t (Z t τ z))-ε) ≤
    sharedOwnerMean q (μ n) (fun t τ z => groupedRankCredit τ t z (Z t τ z))

end SubmodularSecretary.FanBound
end

/-! ## FanBound.HazardFiniteStatements -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- The paper's ungrouped-fan eligibility profile χ=1−ρ². -/
noncomputable def chi (t : ℝ) : ℝ := 1-rho t^2

/-- Deterministic division step in `bh:hazard`. The fan inventory bound and
lower-level empirical arrival bound give the displayed hazard envelope before
time 1-γ. Here r is the number of remaining carrier positions. -/
def InventoryHazardRate : Prop := ∀ (s ν θ η γ t I r : ℝ),
  0 ≤ s → 0 < ν → 0 ≤ θ → 0 ≤ η → η < γ → t ∈ Set.Icc (0 : ℝ) (1-γ) →
  I ≤ s*((1-t)*chi t+θ) → ν*(1-t-η) ≤ r →
  I/r ≤ s/ν*(chi t+(θ+η)/(γ-η))

/-- Finite sampling core of `bh:hazard`, with all error terms explicit.
The deletion decision D and eligibility E see only the strict prefix. R is the
actual rejection rule; agreement on target hits and a bound on the total
changed decisions are the precise remaining oracle-deletion obligations.
This statement does not assume that the abstract E has been identified with
the fan inventory, or that the late/failure probabilities are already bounded. -/
def FanHazardSamplingFinite : Prop := ∀ (ν : ℕ), 1 ≤ ν →
  ∀ (W : Finset (Fin ν)) (E : Fin ν → List (Fin ν) → Finset (Fin ν))
    (D : Fin ν → List (Fin ν) → ℝ) (R : Equiv.Perm (Fin ν) → Fin ν → ℝ),
    (∀ j l, E j l ⊆ W) → (∀ j l, 0 ≤ D j l ∧ D j l ≤ 1) →
    (∀ π j, π j ∈ E j (arrivalPrefix π j.val) → R π j = D j (arrivalPrefix π j.val)) →
  ∀ (b κ : ℝ), 0 ≤ κ →
    (∀ π, (∑ j : Fin ν, |D j (arrivalPrefix π j.val)-R π j|) ≤ b) →
  ∀ (w : Fin ν → ℝ), (∀ j, 0 ≤ w j ∧ w j ≤ 1) →
  ∀ (early : Finset (Fin ν)) (G : Finset (Equiv.Perm (Fin ν))),
    (∀ π ∈ G, ∀ j ∈ early,
      roleRate j (E j) (arrivalPrefix π j.val) ≤ (W.card : ℝ)/ν*(w j+κ)) →
    permutationAverage (fun π => ∑ j : Fin ν,
      if π j ∈ E j (arrivalPrefix π j.val) then R π j else 0) ≤
      (W.card : ℝ)/ν*permutationAverage (fun π => ∑ j : Fin ν, w j*R π j)+
      W.card*(b/ν+κ)+
      permutationAverage (fun π => ∑ j : Fin ν,
        if j ∉ early ∧ π j ∈ E j (arrivalPrefix π j.val) then (1 : ℝ) else 0)+
      W.card*permutationAverage (fun π => if π ∉ G then (1 : ℝ) else 0)

end SubmodularSecretary.FanBound
end

/-! ## FanBound.FanHazardPrefixStatements -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Actual finite-fan form of the conditional sampling estimate in
`bh:hazard`. The target class B alone is reassigned. The remaining transfer
inputs are the prefix deletion rule D, its agreement with actual rejection on
retained target hits, and at most b total changed decisions. G is any event
where the fan inventory and the lower-level empirical denominator bounds hold.
The late term is the actual fraction of carrier slots after 1-γ. -/
def FanHazardPrefixBound : Prop := ∀ (R ν : ℕ), 1 ≤ ν →
  ∀ (u v : Fin R → ℝ) (B : Finset (Fin R)) (e : Fin R → Fin ν),
    Set.InjOn e (B : Set (Fin R)) →
  ∀ a : Fin ν → ℝ, StrictMono a → (∀ j, a j ∈ Set.Icc (0 : ℝ) 1) →
  ∀ (D : Fin ν → List (Fin ν) → ℝ) (A : Equiv.Perm (Fin ν) → Fin ν → ℝ),
    (∀ j l, 0 ≤ D j l ∧ D j l ≤ 1) →
    (∀ π j, (∃ i ∈ B, e i=π j ∧ i ∈ retainedBad (stagedFanClocks u v B e a π)) →
      A π j = D j (arrivalPrefix π j.val)) →
  ∀ (b θ η γ : ℝ), 0 ≤ θ → 0 ≤ η → η < γ →
    (∀ π, (∑ j : Fin ν, |D j (arrivalPrefix π j.val)-A π j|) ≤ b) →
  ∀ G : Finset (Equiv.Perm (Fin ν)),
    (∀ π ∈ G, ∀ j, a j ≤ 1-γ →
      (inventory (stagedFanClocks u v B e a π) B (a j) : ℝ) ≤
        B.card*((1-a j)*chi (a j)+θ)) →
    (∀ π ∈ G, ∀ j, a j ≤ 1-γ → (ν : ℝ)*(1-a j-η) ≤ (ν-j.val : ℕ)) →
    permutationAverage (fun π => ∑ j : Fin ν,
      if ∃ i ∈ B, e i=π j ∧ i ∈ retainedBad (stagedFanClocks u v B e a π)
      then A π j else 0) ≤
      (B.card : ℝ)/ν*permutationAverage (fun π => ∑ j : Fin ν, chi (a j)*A π j)+
      B.card*(b/ν+(θ+η)/(γ-η)+
        ((univ.filter (fun j => 1-γ < a j)).card : ℝ)/ν+
        permutationAverage (fun π => if π ∉ G then (1 : ℝ) else 0))

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedExclusionStatements -/
section
namespace SubmodularSecretary.FanBound

/-- The W1/W2 exclusions of `bu3:local`(b), in both orientations of a
boundary, for interior blocks of the actual finite h=12 fan. Boundary p is
between blocks p-1 and p. The first two disjuncts use p as the selected owner;
the last two use p-1. Two left neighbours and one right neighbour must exist.
No independence, no-tie, or probabilistic hypothesis is used here. -/
def GroupedLocalExclusion : Prop := ∀ (M : ℕ) (U : Fin M → ℝ)
    (z : Fin (12*M) → ℝ) (p : Fin M) (hp : 2 ≤ p.val) (hn : p.val+1 < M),
  let b : Fin (12*M) := ⟨12*p.val,by omega⟩
  let V := z b
  let u := U ⟨p.val-1,by omega⟩
  let l := U ⟨p.val-2,by omega⟩
  let r := U ⟨p.val+1,hn⟩
  let leftPath := ∀ i : Fin (12*M), 12*(p.val-1) ≤ i.val → i.val < 12*p.val → z i < V
  let rightPath := ∀ i : Fin (12*M), 12*p.val < i.val → i.val ≤ 12*(p.val+1) → z i < V
  ((V < U p ∧ u < V ∧ r < V ∧ rightPath) ∨
   (U p < V ∧ V < u ∧ l < V ∧ leftPath) ∨
   (V < u ∧ l < V ∧ U p < V ∧ leftPath) ∨
   (u < V ∧ V < U p ∧ r < V ∧ rightPath)) →
    b ∉ retainedBad (Sum.elim (fun i => U (groupOf i)) z)

end SubmodularSecretary.FanBound
end

/-! ## FanBound.ConcentrationStatements -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

/-- Mean under a uniformly random permutation and independent coordinates. -/
noncomputable def permutationProductMean {α : Type*} [MeasurableSpace α] (R : ℕ)
    (μ : Fin R → Measure α) (h : Equiv.Perm (Fin R) → (Fin R → α) → ℝ) : ℝ :=
  (Fintype.card (Equiv.Perm (Fin R)) : ℝ)⁻¹ * ∑ τ, ∫ z, h τ z ∂Measure.pi μ
noncomputable def permutationProductProbability {α : Type*} [MeasurableSpace α] (R : ℕ)
    (μ : Fin R → Measure α) (E : Equiv.Perm (Fin R) → (Fin R → α) → Prop) : ℝ :=
  (Fintype.card (Equiv.Perm (Fin R)) : ℝ)⁻¹ * ∑ τ, (Measure.pi μ).real {z | E τ z}

/-- `bh:bd`: “If h changes by at most c when two values of τ are swapped
or one z_i is changed”, both tails are at most exp(-Δ²/(4Rc²)). Independent
coordinate laws may differ and their common state space is arbitrary; in
particular a coordinate may itself be a vector, as in `bu3:shared`.
This states the nondegenerate case R≥1,c>0. Measurability is explicit;
integrability must be deduced from bounded differences, not assumed. -/
def FanBoundedDifferences : Prop :=
  ∀ (α : Type) (_ : MeasurableSpace α) (R : ℕ), 1 ≤ R →
  ∀ μ : Fin R → Measure α, (∀ i, IsProbabilityMeasure (μ i)) →
  ∀ h : Equiv.Perm (Fin R) → (Fin R → α) → ℝ,
  (∀ τ, Measurable (h τ)) → ∀ c : ℝ, 0 < c →
  (∀ τ i j z, |h (τ * Equiv.swap i j) z-h τ z| ≤ c) →
  (∀ τ i z a, |h τ (Function.update z i a)-h τ z| ≤ c) →
  (∀ τ, Integrable (h τ) (Measure.pi μ)) ∧
  ∀ Δ : ℝ, 0 < Δ →
    permutationProductProbability R μ (fun τ z => h τ z ≤ permutationProductMean R μ h-Δ) ≤
      Real.exp (-Δ^2/(4*R*c^2)) ∧
    permutationProductProbability R μ (fun τ z => permutationProductMean R μ h+Δ ≤ h τ z) ≤
      Real.exp (-Δ^2/(4*R*c^2))

end SubmodularSecretary.FanBound
end

/-! ## FanBound.WitnessModel -/
section
namespace SubmodularSecretary.FanBound

/-- The depth-L left witness in the one-fan paragraph of `bh:sec`, with
zero-based spoke indices. Every edge of the witnessing path must be early. -/
def LeftWitness {R : ℕ} (times : FanEdge R → ℝ) (L : ℕ) (p : Fin R) (t : ℝ) : Prop :=
  ∃ k : Fin R, k ≤ p ∧ p.val-k.val < L ∧ times (.inl k) < t ∧
    ∀ i : Fin R, k.val < i.val → i.val ≤ p.val → times (.inr i) < t
/-- The symmetric depth-L right witness of `bh:sec`. -/
def RightWitness {R : ℕ} (times : FanEdge R → ℝ) (L : ℕ) (p : Fin R) (t : ℝ) : Prop :=
  ∃ k : Fin R, p ≤ k ∧ k.val-p.val < L ∧ times (.inl k) < t ∧
    ∀ i : Fin R, p.val < i.val → i.val ≤ k.val → times (.inr i) < t

/-- The deterministic connectivity implication in the one-fan paragraph.
The probability identity for these events is a distinct obligation. -/
def WitnessConnectivity : Prop := ∀ R (times : FanEdge R → ℝ) L (p : Fin R) t,
  (LeftWitness times L p t ∨ RightWitness times L p t) →
    (graphBefore times t).Reachable 0 p.succ

end SubmodularSecretary.FanBound
end

/-! ## FanBound.ExplorationStatements -/
section
namespace SubmodularSecretary.FanBound

/-- The unrooted left tail of depth L in `bh:baseline`: all L spokes are
late and all L bad edges are early. Indices are zero based. -/
def LeftLongTail {R : ℕ} (times : FanEdge R → ℝ) (L : ℕ) (i : Fin R) (t : ℝ) : Prop :=
  ∀ k : Fin R, i.val-L ≤ k.val → k.val < i.val →
    t ≤ times (.inl k) ∧ times (.inr k) < t

/-- Deterministic finite left-exploration alternative in `bh:baseline`.
If b_i is excluded, then its left endpoint has a depth-L witness or the
entire depth-L left tail is unrooted and early. -/
def LeftExplorationAlternative : Prop :=
  ∀ R (times : FanEdge R → ℝ) L (i p : Fin R), 1 ≤ L → L ≤ i.val →
    p.succ = i.castSucc → i ∉ retainedBad times →
      LeftWitness times L p (times (.inr i)) ∨ LeftLongTail times L i (times (.inr i))

end SubmodularSecretary.FanBound
end

/-! ## FanBound.RightExplorationStatements -/
section
namespace SubmodularSecretary.FanBound

/-- Unrooted right tail in `bh:baseline`: L late spokes and the L early bad
edges leading rightward, at zero-based positions i,...,i+L-1. -/
def RightLongTail {R : ℕ} (times : FanEdge R → ℝ) (L : ℕ) (i : Fin R) (t : ℝ) : Prop :=
  (∀ k : Fin R, i.val ≤ k.val → k.val < i.val+L → t ≤ times (.inl k)) ∧
  (∀ d : Fin R, i.val < d.val → d.val ≤ i.val+L → times (.inr d) < t)

/-- Right counterpart of the deterministic finite-exploration alternative
in `bh:baseline`. The endpoint margin keeps all L positions inside the fan. -/
def RightExplorationAlternative : Prop :=
  ∀ R (times : FanEdge R → ℝ) L (i : Fin R), 1 ≤ L → i.val+L < R →
    i ∉ retainedBad times →
      RightWitness times L i (times (.inr i)) ∨ RightLongTail times L i (times (.inr i))

end SubmodularSecretary.FanBound
end

/-! ## FanBound.ClockStatements -/
section
/-! Proof-free local clock events and probability targets. These product laws
express independent clocks; coupling them to random owner placement is separate. -/
namespace SubmodularSecretary.FanBound
open MeasureTheory Set

noncomputable def clockLaw : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
noncomputable def clockCube (L : ℕ) : Measure (Fin L → ℝ) := Measure.pi (fun _ => clockLaw)

/-- Canonical conditional sections of W1∪W2 in `bu3:local`(b): below t,
fourteen clocks are early; above t, thirteen are early and one is late. -/
def localExclusion (t : ℝ) : Set (ℝ × (ℝ × (Fin 13 → ℝ))) :=
  {z | ((z.1 < t ∧ z.2.1 < z.1) ∨ (t < z.1 ∧ z.1 < z.2.1)) ∧
    ∀ i, z.2.2 i < z.1}

/-- `bu3:local`(c), conditional on owner times t,u. Coordinates are the
boundary carrier and the two adjacent internal carriers. -/
def localRetention (t u : ℝ) : Set (ℝ × (ℝ × ℝ)) :=
  {z | (z.1 < t ∧ z.1 < z.2.1) ∨ (t < z.1 ∧ z.1 < u ∧ z.1 < z.2.2)}

/-- Exact independent-clock calculations used in `bu3:local`: eligibility
(1+t²)/2, canonical exclusions theta(t), retention w-w²/2 with w=max(t,u),
and isolation (1-t)². This deliberately does not assert the distinct-owner
coupling or the deterministic specialization of W1/W2 to a finite fan. -/
def LocalClockProbabilities : Prop :=
  (∀ t ∈ Icc (0 : ℝ) 1,
    (clockLaw.prod clockLaw).real {z : ℝ × ℝ | z.1 < t ∨ z.1 < z.2} = (1+t^2)/2) ∧
  (∀ t ∈ Icc (0 : ℝ) 1,
    (clockLaw.prod (clockLaw.prod (clockCube 13))).real (localExclusion t) = theta t) ∧
  (∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
    (clockLaw.prod (clockLaw.prod clockLaw)).real (localRetention t u) = max t u-(max t u)^2/2) ∧
  (∀ t ∈ Icc (0 : ℝ) 1,
    (clockLaw.prod clockLaw).real {z : ℝ × ℝ | t < z.1 ∧ t < z.2} = (1-t)^2)

end SubmodularSecretary.FanBound
end

/-! ## FanBound.Statements -/
section
/-! Target statement layer. All analytic target definitions are imported from
`AnalyticStatements.lean`; neither file imports any FanBound proof. -/
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

/-- The finite-family hardness conclusion shared by `bh:thm` and `bu3:thm`.
The family precedes all policies, including their private spaces and laws;
policies may therefore know the entire family. The cap k is allowed to exceed
n0 exactly as in `thm:transfer`. The inherited timestamp runner enforces the
information constraint. Padding to n≥k is a separate transfer obligation. -/
def FamilyHardness (C : ℝ) : Prop := ∀ ε : ℝ, 0 < ε →
  ∃ (n0 : ℕ) (F : Finset (Objective n0)), 1 ≤ n0 ∧ F.Nonempty ∧
    (∀ f ∈ F, Normalized f ∧ Nonnegative f ∧ Submodular f ∧
      0 < optimum n0 f ∧ ∀ a, f {a} ≤ ε*optimum n0 f) ∧
    ∀ k, n0 ≤ k → ∀ (Ω : Type) (_ : MeasurableSpace Ω) (law : Measure Ω),
      IsProbabilityMeasure law → ∀ P : TimedPolicy Ω n0,
      TimedAdmissible law P k → ∃ f ∈ F, timedValue law P k f ≤ (C+ε)*optimum k f
/-- `bh:thm`: “For every ε>0 there is a finite family …”, with C_fan. -/
def FanHardness : Prop := FamilyHardness Cfan
/-- `bu3:thm`: “bh:thm holds with C_fan replaced by C_blk”. -/
def BlockHardness : Prop := FamilyHardness Cblk
/-- `thm:half-intro`(b): uniform sufficiently-large-budget bound 0.497053,
with singleton values at most 10⁻⁶ OPT, even for timestamp-observing policies. -/
def HalfIntroB : Prop := ∃ k0 : ℕ, 1 ≤ k0 ∧ ∀ k, k0 ≤ k →
  ∀ (Ω : Type) (_ : MeasurableSpace Ω) (law : Measure Ω), IsProbabilityMeasure law →
  ∀ P : (n : ℕ) → TimedPolicy Ω n, (∀ n, TimedAdmissible law (P n) k) →
  ∃ (n : ℕ) (f : Objective n), k ≤ n ∧ Normalized f ∧ Nonnegative f ∧ Submodular f ∧
    0 < optimum k f ∧ (∀ a, f {a} ≤ (1/10^6)*optimum k f) ∧
    timedValue law (P n) k f ≤ (497053/10^6)*optimum k f

/-- Attainability in the original audited permutation model. Uniformity in the
objective and input size is explicit. This is a definition, not a hardness
assumption. Arbitrary probability spaces and measurable admissible policies
are allowed, as in the existing statement layer. -/
def Attainable (k : ℕ) (r : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (law : Measure Ω), IsProbabilityMeasure law ∧
    ∃ P : (n : ℕ) → Policy Ω n, (∀ n, Admissible law (P n) k) ∧
      ∀ n, k ≤ n → ∀ f : Objective n, Nonnegative f → Submodular f →
        0 < optimum k f → r*optimum k f ≤ expectedValue law (P n) k f
noncomputable def bestRatio (k : ℕ) : ℝ := sSup {r | Attainable k r}
/-- Upper half of `cor:general-between`: “limsup_k ρ_k≤0.497053”. -/
def GeneralRatioUpper : Prop := Filter.limsup bestRatio Filter.atTop ≤ (497053/10^6 : ℝ)

/-- Exact-constant asymptotic conclusion in `bh:thm` and `bu3:thm`,
for the original permutation-model attainable ratio. -/
def FamilyRatioUpper (C : ℝ) : Prop := Filter.limsup bestRatio Filter.atTop ≤ C
/-- `bh:thm`: “limsup ρ_k ≤ C_fan”. -/
def FanRatioUpper : Prop := FamilyRatioUpper Cfan
/-- `bu3:thm`: “limsup ρ_k ≤ C_blk”. -/
def BlockRatioUpper : Prop := FamilyRatioUpper Cblk


/-- Cyclic predecessor, with the finite index itself witnessing m>0. -/
def cyclicPrevious {m : ℕ} (j : Fin m) (d : ℕ) : Fin m :=
  ⟨(j.val+m-d%m)%m,Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
noncomputable def harmonicMass (N : ℕ) : ℝ := ∑ d : Fin N, 1/((d.val : ℝ)+1)
noncomputable def harmonicWeight (N : ℕ) (d : Fin N) : ℝ :=
  1/(((d.val : ℝ)+1)*harmonicMass N)
noncomputable def controlPath {m : ℕ} (p : Fin m → ℝ → ℝ) (j : Fin m) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, p j s
noncomputable def levelKernel {m : ℕ} (N : ℕ) (a : Fin m → ℝ → ℝ) (j : Fin m) (t : ℝ) : ℝ :=
  ∑ d : Fin N, harmonicWeight N d*a (cyclicPrevious j (d.val+1)) t
/-- Exact analytic lemma requested from W2: `lem:control`. This is a named
hypothesis, not a theorem of this workstream; it contains no fan-specific
probability or rank-credit assertion. Cyclic indices use Fin m. -/
def TransferControl : Prop := ∀ m N : ℕ, 1 ≤ N → 2*N < m →
  ∀ p : Fin m → ℝ → ℝ, (∀ j, Measurable (p j)) →
  (∀ j t, t ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ p j t ∧ p j t ≤ 1) →
  let Pbar := (∑ j, controlPath p j 1)/(m : ℝ)
  (∑ j, ∫ t in (0 : ℝ)..1, p j t*(1-levelKernel N (controlPath p) j t))/(m : ℝ) ≤
    Pbar-Pbar^2/2+9/(8*harmonicMass N)
/-- Exact output bounds needed from W2's `lem:transfer-valid`, parameterized
by the family produced by the construction. The singleton equality 1/n_j
implies the displayed bound, which is the part needed by W6. This interface
does not assert existence of a family or any online expected-value estimate. -/
def TransferValidity (n m : ℕ) (Y : ℝ) (F : Finset (Objective n)) : Prop :=
  ∀ f ∈ F, Normalized f ∧ Nonnegative f ∧ Submodular f ∧
    (∀ a, f {a} ≤ 1/Y) ∧
    (m : ℝ)*(1-1/(4*Y^2)) ≤ optimum n f ∧ optimum n f ≤ m

/-- Strict cumulative mass of a finite level's weighted arrival steps. It is
the left-limit cumulative function used by `bu3:harm` at an atom time. -/
noncomputable def arrivalStepPath {L : ℕ} (w τ : Fin L → ℝ) (t : ℝ) : ℝ :=
  ∑ i, if τ i < t then w i else 0

noncomputable def arrivalTerminalMean {m : ℕ} (L : Fin m → ℕ)
    (w : ∀ j, Fin (L j) → ℝ) : ℝ := (∑ j, ∑ i, w j i)/(m : ℝ)

noncomputable def arrivalInteraction {m : ℕ} (N : ℕ) (L : Fin m → ℕ)
    (w τ : ∀ j, Fin (L j) → ℝ) (j : Fin m) : ℝ :=
  ∑ i, w j i * levelKernel N (fun j => arrivalStepPath (w j) (τ j)) j (τ j i)

/-- Exact generic finite-step control input from W2's
`level_staircase_harmonic_control`, written with Fin cyclic indices. The
finite weighted steps and increment error are arbitrary; this hypothesis
contains no fan, rejected-block, or matroid assertion. Its ZMod/Fin indexing
identification is a merge-time obligation. -/
def TransferStepControl : Prop := ∀ m N : ℕ, 1 ≤ N → 2*N < m →
  ∀ (L : Fin m → ℕ) (w τ : ∀ j, Fin (L j) → ℝ),
  (∀ j i, 0 ≤ w j i) → (∀ j i, 0 ≤ τ j i ∧ τ j i < 1) →
  (∀ j, (∑ i, w j i) ≤ 1) → ∀ E : ℝ,
  (∀ j t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ s ∈ Set.Icc (0 : ℝ) t,
    arrivalStepPath (w j) (τ j) t-arrivalStepPath (w j) (τ j) s ≤ t-s+E) →
  (∑ j, ∑ i, w j i*(1-levelKernel N (fun j => arrivalStepPath (w j) (τ j)) j (τ j i)))/(m : ℝ) ≤
    arrivalTerminalMean L w-(arrivalTerminalMean L w)^2/2+9/(8*harmonicMass N)+E

/-- Finite-arrival form of `bu3:harm`: the noncyclic interaction of levels
j>N is at least m*xbar²/2−9m/(8H_N)−N−4mη'. Zero-based indices retain j≥N.
It is conditional only on generic finite-step transfer control. Arrival times
lie in [0,1); total mass at each level is at most one, and the empirical
increment envelope has error 2η'. The parameter regime is 1≤N and 2N<m.
These are the finite rejection steps needed in the construction, rather than
an assertion for every possible nonatomic right-continuous path. -/
def GroupedHarmonic : Prop := ∀ m N : ℕ, 1 ≤ N → 2*N < m →
  ∀ (L : Fin m → ℕ) (w τ : ∀ j, Fin (L j) → ℝ),
  (∀ j i, 0 ≤ w j i) → (∀ j i, 0 ≤ τ j i ∧ τ j i < 1) →
  (∀ j, (∑ i, w j i) ≤ 1) → ∀ η : ℝ, 0 ≤ η →
  (∀ j t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ s ∈ Set.Icc (0 : ℝ) t,
    arrivalStepPath (w j) (τ j) t-arrivalStepPath (w j) (τ j) s ≤ t-s+2*η) →
  (m : ℝ)*(arrivalTerminalMean L w)^2/2-9*m/(8*harmonicMass N)-N-4*m*η ≤
    ∑ j : Fin m, if N ≤ j.val then arrivalInteraction N L w τ j else 0

noncomputable def rejectionStepWeights {n : ℕ} (Z : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ Z then 1/(n : ℝ) else 0

/-- `bu3:harm` specialized to actual finite rejection steps on an empirical
clock event. Rejection sets are arbitrary; the only stochastic input is the
levelwise discrepancy bound. Endpoint clock 1 is excluded explicitly, as it
is almost surely under the intended uniform arrival law. -/
def GroupedHarmonicRejection : Prop := ∀ m N : ℕ, 1 ≤ N → 2*N < m →
  ∀ L : Fin m → ℕ, (∀ j, 1 ≤ L j) →
  ∀ (t : ∀ j, Fin (L j) → FanTime) (Z : ∀ j, Finset (Fin (L j))),
    (∀ j i, (t j i : ℝ) < 1) → ∀ η : ℝ, 0 ≤ η →
    (∀ j, empiricalError (t j) ≤ η) →
    let w := fun j => rejectionStepWeights (Z j)
    let τ := fun j i => (t j i : ℝ)
    (m : ℝ)*(arrivalTerminalMean L w)^2/2-9*m/(8*harmonicMass N)-N-4*m*η ≤
      ∑ j : Fin m, if N ≤ j.val then arrivalInteraction N L w τ j else 0

noncomputable def truncatedRejection {n : ℕ} (t : Fin n → FanTime)
    (Z : Finset (Fin n)) (κ : ℝ) : Finset (Fin n) := by
  classical
  exact Z.filter (fun i => (t i : ℝ) ≤ κ)

/-- Isolation-weighted interaction appearing in `bu3:joint`. -/
noncomputable def isolationInteraction {m : ℕ} (N : ℕ) (L : Fin m → ℕ)
    (t : ∀ j, Fin (L j) → FanTime) (Z : ∀ j, Finset (Fin (L j))) (j : Fin m) : ℝ :=
  ∑ i : Fin (L j), rejectionStepWeights (Z j) i*(1-(t j i : ℝ))^2*
    levelKernel N (fun k => arrivalStepPath (rejectionStepWeights (Z k)) (fun a => (t k a : ℝ))) j (t j i)

/-- Finite rejection-step isolation-staircase consequence of `bu3:harm`,
used in the level sum of `bu3:thm`. All cutoffs use ≤ and all lower-level
CDFs are strict, so atomic arrival times and ties are represented exactly.
Only the generic W2 `TransferStepControl` will be a theorem hypothesis. -/
def GroupedIsolationHarmonic : Prop := ∀ m N : ℕ, 1 ≤ N → 2*N < m →
  ∀ L : Fin m → ℕ, (∀ j, 1 ≤ L j) →
  ∀ (t : ∀ j, Fin (L j) → FanTime) (Z : ∀ j, Finset (Fin (L j))),
    (∀ j i, (t j i : ℝ) < 1) → ∀ η : ℝ, 0 ≤ η →
    (∀ j, empiricalError (t j) ≤ η) →
    (m : ℝ)/2*(∑ k : Fin 41, alpha k*(arrivalTerminalMean L
      (fun j => rejectionStepWeights (truncatedRejection (t j) (Z j) (tau k))))^2)-
      (9*m/(8*harmonicMass N)+N+4*m*η)/4 ≤
    ∑ j : Fin m, if N ≤ j.val then isolationInteraction N L t Z j else 0

/-- The deterministic grouped analytic level score after the baseline,
credit, shared-boundary, joint, hazard, and pair estimates are assembled.
It is an explicit functional of finite rejected sets, not an assertion that
an arbitrary online execution satisfies that preceding model reduction. -/
noncomputable def groupedLevelScore {m : ℕ} (N : ℕ) (L : Fin m → ℕ)
    (t : ∀ j, Fin (L j) → FanTime) (Z : ∀ j, Finset (Fin (L j))) : ℝ :=
  let x := arrivalTerminalMean L (fun j => rejectionStepWeights (Z j))
  (m : ℝ)*(1-x^2)/4+(m : ℝ)*beta/2+
    (∑ j, ∫ u, chiBlock (u : ℝ)-gammaBlock (u : ℝ) ∂rejectionMeasure (t j) (Z j))/2-
    (∑ j, sigma (∑ i, rejectionStepWeights (Z j) i))/24-
    (11/24 : ℝ)*(∑ j : Fin m, if N ≤ j.val then isolationInteraction N L t Z j else 0)

/-- Analytic level-sum conclusion in the proof of `bu3:thm`, for finite
rejection paths on an empirical-discrepancy event. The statement keeps the
explicit harmonic, boundary-level, and discrepancy errors. Its separate
execution-to-score reduction is not assumed proved by this definition. -/
def GroupedLevelScoreBound : Prop := ∀ m N : ℕ, 1 ≤ N → 2*N < m →
  ∀ L : Fin m → ℕ, (∀ j, 1 ≤ L j) →
  ∀ (t : ∀ j, Fin (L j) → FanTime) (Z : ∀ j, Finset (Fin (L j))),
    (∀ j i, (t j i : ℝ) < 1) → ∀ η : ℝ, 0 ≤ η →
    (∀ j, empiricalError (t j) ≤ η) →
    groupedLevelScore N L t Z ≤ (m : ℝ)*Cblk+
      (11/96 : ℝ)*(9*m/(8*harmonicMass N)+N+4*m*η)

end SubmodularSecretary.FanBound
end
