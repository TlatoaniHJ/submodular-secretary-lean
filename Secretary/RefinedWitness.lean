import Secretary.RefinedGuarantee

/-! A pointwise profile lower bound suffices for an actual counted
witness. The same reduction applies to finite mixtures. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)



theorem profile_witness (p : Plan k) {D : Prop} (hk : 0 < k) (h100 : k < 100)
    {cap : ℕ} (hc : 0 < cap)
    (h : ∀ u a v, valid k cap u a v → 0.32337 ≤ planRate p u a v) :
    Nonempty (Budget.Witness n k D) := by
  apply Budget.fromTree (birthLaw n) (treePolicy p n) (tree_admissible p)
  · simp only [Budget.limit,h100,ite_true]
    exact tree_calls p
  · intro _ f hn hf
    obtain ⟨O,q,hO,ho,hq,hm⟩ := core k f hk hn hf
    have hv := plan_guarantee cap p hk hc f hn hf O q hO ho hq
    rw [Budget.traced_policy] at hv
    apply le_trans _ hv
    have he := weighted_lower (pad k f) O q cap hq hO hm
      (fun _ : Unit => planRate p) (fun _ => 1) 0.32337 (by simpa using h)
    simpa using he

theorem mixture_witness {ι : Type} [Fintype ι] {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)]
    {cap : ℕ} {D : Prop} (hk : 1 ≤ k)
    (P : ∀ i, Beyond.QueryPolicy (Ω i) n) (μ : ∀ i, Measure (Ω i))
    (w : ι → ℝ) (R : ι → Rate)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hp : ∀ i, IsProbabilityMeasure (μ i)) (ha : ∀ i, Admissible (μ i) (P i).toPolicy k)
    (hv : ∀ i, Guarantee k cap (μ i) (P i) (R i))
    (hb : ∀ i f u π, Beyond.queryCount (P i) k f u π ≤ Budget.limit n k)
    (h : ∀ u a v, valid k cap u a v → 0.32337 ≤ ∑ i, w i * R i u a v) :
    Nonempty (Budget.Witness n k D) := by
  obtain ⟨h₁,h₂,_,h₃,h₄⟩ := mixing hk cap _ _ P μ w R hw hs hp ha hv hb h
  exact ⟨⟨_,inferInstance,_,h₁,_,h₂,h₄,fun _ => h₃⟩⟩


end
end Secretary.RankStop
