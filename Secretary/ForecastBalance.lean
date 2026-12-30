import Secretary.AffineRegular
import Secretary.AffineSupport

/-! Forecast inequalities in the common form of Appendix D.
The variable X.v is the excess above the reference value. -/
open Set MeasureTheory
namespace Secretary.General.Enclosure.Program
open Combination Forecast
noncomputable section

def potential (X : Profile) (opt t : ℝ) := X.v t + (1 - prob t)*opt

def dot (X : Profile) (opt t : ℝ) (w : Values) :=
  w.g * X.g t + w.n * X.n t + w.v * potential X opt t +
    w.phi * X.phi t + w.j * X.j t + w.z * X.z +
    w.N * cum start X.n t + w.Q * (cum start X.g t - cum start X.n t) - w.rhs * opt

theorem dot_add (X : Profile) (opt t : ℝ) (a b : Values) :
    dot X opt t (a+b) = dot X opt t a + dot X opt t b := by
  change dot X opt t ⟨a.g+b.g,a.n+b.n,a.v+b.v,a.phi+b.phi,a.j+b.j,a.z+b.z,
    a.N+b.N,a.Q+b.Q,a.rhs+b.rhs⟩ = _
  simp only [dot]
  ring

def lambdaBar (u t : ℝ) := 1 - prob u + prob t * factor t / factor u

def theta (X : Profile) (opt u t : ℝ) :=
  factor t / factor u * (potential X opt t + (speed t - 1)*(cum start X.n t + X.j t) + X.n t) -
    X.n t

def loss (X : Profile) (t : ℝ) :=
  X.n t + X.g t + (speed t - freeze⁻¹)*(cum start X.g t - cum start X.n t)

def charge (X : Profile) (opt : ℝ) (i : Kind) (t : ℝ) : ℝ :=
  let u := day i.switch
  match i with
  | .ordered => X.n t + potential X opt t + speed t * X.phi t
  | .thinned => if u ≤ t then loss X t else X.n t / lambdaBar u t
  | .sample650 | .sample750 =>
    if u ≤ t then loss X t else
      X.n t / lambdaBar u t + theta X opt u t * invFactor t * (1-prob u)⁻¹

def instant (X : Profile) (opt : ℝ) (i : Kind) (t : ℝ) : ℝ :=
  match i with
  | .ordered => X.g t - (1 - horizon t * invFactor t)*X.phi t -
      (1 - prob t)*((growth i t)⁻¹ + prob t)*opt
  | .thinned => X.g t + prob t / growth i t * X.z - (1 - prob t) / growth i t * opt
  | .sample650 | .sample750 => X.g t -
      (1 - prob t) / growth i t * (1 - prob (day i.switch))⁻¹ * opt

def driver (X : Profile) (opt : ℝ) (i : Kind) (t : ℝ) :=
  growth i t * charge X opt i t

def forecastGap (X : Profile) (opt : ℝ) (i : Kind) (t : ℝ) :=
  instant X opt i t + cum start (driver X opt i) t / growth i t

def correction (X : Profile) (opt : ℝ) (i : Kind) :=
  transfer start 1 (integrand bands i) (driver X opt i)

variable {X : Profile} {opt t : ℝ} {i : Kind}

set_option maxHeartbeats 1200000 in
theorem forecast_dot (X : Profile) (opt : ℝ) (i : Kind) (ht : t < 1) :
    dot X opt t (forecastValues bands i t) =
      rho bands i.ends t * instant X opt i t + forecastTail bands i t * charge X opt i t := by
  have ho : ¬ day Kind.ordered.switch ≤ t := by
    norm_num [Kind.switch,day]; exact ht
  cases i <;> simp only [forecastValues,instant,charge,decide_eq_true_eq,ite_eq_right ho]
    <;> (try split_ifs) <;> simp only [dot,loss,lambdaBar,theta,invFactor,div_eq_mul_inv] <;> ring

theorem forecast_balance (X : Profile) (opt : ℝ) (i : Kind) (ht : t < 1) :
    dot X opt t (forecastValues bands i t) + correction X opt i t =
      rho bands i.ends t * forecastGap X opt i t := by
  rw [forecast_dot X opt i ht]
  unfold correction transfer forecastGap forecastTail
  simp only [integrand,driver,div_eq_mul_inv]
  ring

def Applicable (i : Kind) (t : ℝ) := i = .ordered ∨ day i.switch ≤ t

def Scalar (X : Profile) (t : ℝ) :=
  0 ≤ X.v t + (speed t - 1)*(cum start X.n t + X.j t - X.z*prob t)

def Residual (X : Profile) (t : ℝ) :=
  speed t * cum start X.n t + X.n t ≤ X.phi t

def LocalBounds (X : Profile) (opt t : ℝ) : Prop :=
  Residual X t ∧ (t < switchTime → Scalar X t) ∧
    ∀ i, Applicable i t → 0 ≤ forecastGap X opt i t

theorem supported_gap (ht : start ≤ t) (h : LocalBounds X opt t) (i : Kind) :
    0 ≤ rho bands i.ends t * forecastGap X opt i t := by
  obtain ⟨hp,_,_,_,hh,hf,hu⟩ := support ht
  by_cases hi : Applicable i t
  · exact mul_nonneg (hp i) (h.2.2 i hi)
  have hz : rho bands i.ends t = 0 := by
    unfold Applicable at hi
    obtain ⟨hne,hs⟩ := not_or.mp hi
    have hl := lt_of_not_ge hs
    cases i with
    | ordered => exact (hne rfl).elim
    | thinned => exact hh (by norm_num [day,Kind.switch,switchTime] at hl ⊢; linarith)
    | sample650 => exact hf (by norm_num [day,Kind.switch,freeze] at hl ⊢; linarith)
    | sample750 => exact hu (by norm_num [day,Kind.switch] at hl ⊢; linarith)
  rw [hz,zero_mul]

theorem basic_nonneg (ht : start ≤ t) (h : LocalBounds X opt t) :
    0 ≤ dot X opt t (basic bands t) := by
  obtain ⟨_,hr,hs,hu,_⟩ := support ht
  have h₁ := mul_nonneg hr (sub_nonneg.mpr h.1)
  have h₂ : 0 ≤ rho bands Band.scalar t *
      (X.v t + (speed t - 1)*(cum start X.n t + X.j t - X.z*prob t)) := by
    rcases lt_or_ge t switchTime with hl|hl
    · exact mul_nonneg hs (h.2.1 hl)
    · rw [hu hl,zero_mul]
  simp only [dot,basic,potential]
  linarith only [h₁,h₂]

def corrections (X : Profile) (opt t : ℝ) :=
  correction X opt .ordered t + correction X opt .thinned t +
    correction X opt .sample650 t + correction X opt .sample750 t

theorem pointwise (ht : t ∈ Ioo start 1) (h : LocalBounds X opt t) :
    dot X opt t (checkpointSum checkpoints t) ≤
    margin start opt coefficients X t + corrections X opt t := by
  have hi (i : Kind) : 0 ≤ dot X opt t (forecastValues bands i t) + correction X opt i t := by
    rw [forecast_balance X opt i ht.2]
    exact supported_gap ht.1.le h i
  change _ ≤ dot X opt t (weights bands checkpoints t) + _
  simp only [weights,dot_add,corrections]
  linarith only [basic_nonneg ht.1.le h,hi .ordered,hi .thinned,hi .sample650,hi .sample750]

end
end Secretary.General.Enclosure.Program
