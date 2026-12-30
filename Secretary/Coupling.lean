import Secretary.Swap

/-! Coupling conditional on any fixed sequence of master clock times.
For a clock of rate n/t, an independent uniform label marks a clock
of rate 1/t. An inactive mark makes no change to the log. The coupling
permutes the marks, preserving their joint uniform distribution. -/
open Finset SubmodularSecretary
namespace Secretary.Coupling
open Calendar Payments
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)

def Marks (n : ℕ) : List ℝ → Type
  | [] => Unit
  | _ :: l => Fin n × Marks n l

instance finiteMarks (n : ℕ) : (l : List ℝ) → Fintype (Marks n l)
  | [] => inferInstanceAs (Fintype Unit)
  | _ :: l =>
      letI := finiteMarks n l
      inferInstanceAs (Fintype (Fin n × Marks n l))

def run (P : ℝ → Items n) : (l : List ℝ) → Items n → Marks n l → Log n
  | [], _, _ => []
  | t :: l, A, (i,u) =>
      match ring (roster M f A (P t)) i with
      | none => run P l A u
      | some j => (t,j) :: run P l (insert j A) u

variable (x : Fin n)

def sync (L D : Log n) : Prop :=
  L = D ∨ ∃ w t ys zs, L = w ++ (t,x) :: ys ∧ D = w ++ zs

theorem sync.cons {L D : Log n} (h : sync x L D) (a : ℝ × Fin n) :
    sync x (a :: L) (a :: D) := by
  rcases h with rfl | ⟨w,t,ys,zs,rfl,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨a :: w,t,ys,zs,rfl,rfl⟩

theorem sync.agree {L D : Log n} (h : sync x L D) (hx : x ∉ bought L) : L = D := by
  rcases h with he | ⟨w,t,ys,zs,rfl,rfl⟩
  · exact he
  · exact (hx (by simp [bought])).elim

def eraseAt (P : ℝ → Items n) (t : ℝ) := (P t).erase x

variable (P : ℝ → Items n)

/-- The second calendar delays x. At any particular time, the visible
sets either agree or the delayed calendar is missing just x. -/
theorem delay (Q : ℝ → Items n) (hQ : Monotone Q)
    (hd : ∀ t, Q t = P t ∨ Q t = (P t).erase x)
    (l : List ℝ) (A : Items n) (ht : l.Pairwise (· ≤ ·))
    (ha : ∀ t ∈ l, A ⊆ Q t) (hi : M.indep A = true) :
    ∃ π : Equiv.Perm (Marks n l), ∀ u, sync x (run M f P l A (π u))
      (run M f Q l A u) := by
  induction l generalizing A with
  | nil => exact ⟨Equiv.refl _,fun _ => Or.inl rfl⟩
  | cons t l ih =>
    obtain ⟨hte,htl⟩ := List.pairwise_cons.mp ht
    have ha' := ha t (List.mem_cons_self ..)
    have hm : ∃ σ : Equiv.Perm (Fin n), ∀ i, ring (roster M f A (P t)) (σ i) = some x ∨
        ring (roster M f A (P t)) (σ i) = ring (roster M f A (Q t)) i := by
      rcases hd t with he|he
      · rw [he]
        exact ⟨Equiv.refl _,fun _ => Or.inr rfl⟩
      · rw [he] at ha' ⊢
        exact match_clock x M f A (P t) ha' hi
    obtain ⟨σ,hσ⟩ := hm
    have hex (i : Fin n) : ∃ τ : Equiv.Perm (Marks n l), ∀ u : Marks n l,
        sync x (run M f P (t :: l) A (σ i, τ u))
          (run M f Q (t :: l) A (i,u)) := by
      rcases hσ i with h|h
      · refine ⟨Equiv.refl _,fun u => ?_⟩
        rw [run,h]
        exact Or.inr ⟨[],t,_,_,rfl,rfl⟩
      have ha'' := fun b (hb : b ∈ l) => ha b (List.mem_cons_of_mem _ hb)
      cases hq : ring (roster M f A (Q t)) i with
      | none =>
        obtain ⟨τ,hτ⟩ := ih A htl ha'' hi
        refine ⟨τ,fun u => ?_⟩
        rw [run,run,h.trans hq,hq]
        exact hτ u
      | some j =>
        obtain ⟨hj,hI⟩ := chosen M f A (Q t) ha' hi hq
        have hn (b : ℝ) (hb : b ∈ l) : insert j A ⊆ Q b := by
          exact insert_subset (hQ (hte b hb) (mem_sdiff.mp hj).1) (ha'' b hb)
        obtain ⟨τ,hτ⟩ := ih (insert j A) htl hn hI
        refine ⟨τ,fun u => ?_⟩
        rw [run,run,h.trans hq,hq]
        exact sync.cons x (hτ u) (t,j)
    choose τ hτ using hex
    exact ⟨Equiv.prodShear σ τ, fun u => hτ u.1 u.2⟩

theorem couple (l : List ℝ) (A : Items n) (ht : l.Pairwise (· ≤ ·))
    (hp : Monotone P) (ha : ∀ t ∈ l, A ⊆ eraseAt x P t) (hi : M.indep A = true) :
    ∃ π : Equiv.Perm (Marks n l), ∀ u, sync x (run M f P l A (π u))
      (run M f (eraseAt x P) l A u) := by
  apply delay M f x P (eraseAt x P) _ (fun _ => Or.inr rfl) l A ht ha hi
  exact fun _ _ h => erase_subset_erase x (hp h)

theorem deleted_birth (b : Fin n → ℝ) (r : ℝ) :
    eraseAt x (visible (Function.update b x r)) = eraseAt x (visible b) := by
  funext t
  ext i
  by_cases hi : i = x <;> simp [eraseAt,hi]

/-- The deleted log is a single function of the marks independent of
the replacement birth time. The full log at every replacement birth
time has exactly the original mark law, even on a one-element ground set. -/
theorem simultaneous (b : Fin n → ℝ) (l : List ℝ) (ht : l.Pairwise (· ≤ ·)) :
    ∃ full : ℝ → Marks n l → Log n,
      (∀ r u, sync x (full r u) (run M f (eraseAt x (visible b)) l ∅ u)) ∧
      ∀ r (g : Log n → ℝ), ∑ u, g (full r u) =
        ∑ u, g (run M f (visible (Function.update b x r)) l ∅ u) := by
  have h (r : ℝ) := couple M f x (visible (Function.update b x r)) l ∅ ht
    (visible_mono _) (fun _ _ => empty_subset _) M.empty
  choose π hπ using h
  refine ⟨fun r u => run M f (visible (Function.update b x r)) l ∅ (π r u),?_,?_⟩
  · intro r u
    simpa only [deleted_birth] using hπ r u
  · intro r g
    exact Equiv.sum_comp (π r) (fun u => g (run M f (visible (Function.update b x r)) l ∅ u))

end
end Secretary.Coupling
