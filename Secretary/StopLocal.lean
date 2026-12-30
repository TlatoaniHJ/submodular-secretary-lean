import Secretary.StopDeletion

/-! Computing the probability of a particular purchase list uses only
the one-item extensions of its accepted prefixes. The score comparison
is local even though the ranking key is a function on all labels. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)



variable {f g : Objective n} {S : Items n} {r u : Purchases n}

def Knows (f g : Objective n) (S : Items n) (u : Purchases n) : Prop :=
  ∀ r, r <:+ u → f r.toFinset = g r.toFinset ∧
    ∀ i ∈ S, f (insert i r.toFinset) = g (insert i r.toFinset)

theorem Knows.profit_eq (h : Knows f g S u) (hr : r <:+ u) (i : Fin n) (hi : i ∈ S) :
    profit f r.toFinset i = profit g r.toFinset i := by
  rw [profit,profit,(h r hr).1,(h r hr).2 i hi]

open scoped Classical in
theorem Knows.live_eq (h : Knows f g S u) (hr : r <:+ u) {T : Items n}
    (ht : T ⊆ S) (ℓ : ℕ) : live f r.toFinset T ℓ = live g r.toFinset T ℓ := by
  have hp (i) (hi : i ∈ T) := h.profit_eq hr i (ht hi)
  have he : livePool f r.toFinset T = livePool g r.toFinset T :=
    filter_congr fun i hi => by rw [hp i hi]
  ext i
  rw [live,live,he,winners_iff,winners_iff]
  refine and_congr_right fun hi => ?_
  have ha : ahead (profit f r.toFinset) (livePool g r.toFinset T) i =
      ahead (profit g r.toFinset) (livePool g r.toFinset T) i := by
    apply filter_congr
    intro j hj
    rw [Arrival.before,Arrival.before,hp i (mem_filter.mp hi).1,hp j (mem_filter.mp hj).1]
  rw [ha]

theorem weightAt_local (h : Knows f g S u) (P : ℝ → Items n) (l : List Stop)
    (hs : ∀ e ∈ l, P e.time ⊆ S) (r : Purchases n) :
    weightAt f P l r u = weightAt g P l r u := by
  induction l generalizing r with
  | nil => rfl
  | cons e l ih =>
    by_cases hr : r <:+ u
    · have he : options f P e r = options g P e r :=
        h.live_eq hr (hs e (by simp)) _
      have hi := ih (fun v hv => hs v (by simp [hv]))
      simp only [weightAt_cons,idleWeight,he,hi]
    · have hz (a : Objective n) : weightAt a P (e :: l) r u = 0 := by
        by_contra hh
        exact hr (weightAt_support _ _ hh).1
      rw [hz,hz]

theorem weightAt_visible (f : Objective n) {P Q : ℝ → Items n} (l : List Stop)
    (hs : ∀ e ∈ l, P e.time = Q e.time) (r u : Purchases n) :
    weightAt f P l r u = weightAt f Q l r u := by
  induction l generalizing r with
  | nil => rfl
  | cons e l ih =>
    have hi := ih (fun v hv => hs v (by simp [hv]))
    simp only [weightAt_cons,idleWeight,options,hs e (by simp),hi]

end
end Secretary.RankStop
