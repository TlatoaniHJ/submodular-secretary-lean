import Secretary.AffinePoint

/-! Interpreting rows of the certificate. Pointwise enclosures on the
open cells provide the integrability needed by the scans. -/
open MeasureTheory Set
namespace Secretary.General.Enclosure
open Combination Forecast

theorem Cell.of_meas {l : ℝ} {f : ℝ → ℝ} {p : Aff} (hm : Measurable f)
    (h : ∀ t ∈ Ioo l (edge l), p.Holds (coord l t) (f t)) : Cell l p f := by
  refine ⟨?_,h⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (edge_le l),integrableOn_Ioc_iff_integrableOn_Ioo]
  have hb : IntegrableOn (fun _ => (|(p.a:ℝ)| + p.spread)/unit) (Ioo l (edge l)) volume :=
    integrableOn_const (by simp)
  apply Integrable.mono' hb hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs,le_div_iff₀' scale_pos]
  have hh := (h t ht).norm (coord_bound (Ioo_subset_Icc_self ht))
  rwa [abs_mul,abs_of_pos scale_pos] at hh

theorem measurable_tail {f : ℝ → ℝ} (b : ℝ) (hf : Measurable f) :
    Measurable (tail b f) := by
  have h₁ : Measurable (fun p : ℝ × ℝ => (Ioc p.1 b).indicator f p.2) := by
    simp only [indicator,Ioc,mem_ofPred_eq]
    exact Measurable.ite ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)) (hf.comp measurable_snd) measurable_const
  have h₂ : Measurable (fun p : ℝ × ℝ => (Ioc b p.1).indicator f p.2) := by
    simp only [indicator,Ioc,mem_ofPred_eq]
    exact Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)) (hf.comp measurable_snd) measurable_const
  have he := (h₁.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable.sub
    (h₂.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable
  simp only [integral_indicator measurableSet_Ioc] at he
  exact he

namespace Program
noncomputable section

inductive Column where
  | g | n | v | phi | j | z | N | Q | rhs

structure Values where
  g : ℝ
  n : ℝ
  v : ℝ
  phi : ℝ
  j : ℝ
  z : ℝ
  N : ℝ
  Q : ℝ
  rhs : ℝ

def Values.get (w : Values) : Column → ℝ
  | .g => w.g
  | .n => w.n
  | .v => w.v
  | .phi => w.phi
  | .j => w.j
  | .z => w.z
  | .N => w.N
  | .Q => w.Q
  | .rhs => w.rhs

instance : Zero Values := ⟨⟨0,0,0,0,0,0,0,0,0⟩⟩

instance : Add Values where
  add a b := ⟨a.g+b.g,a.n+b.n,a.v+b.v,a.phi+b.phi,a.j+b.j,a.z+b.z,a.N+b.N,a.Q+b.Q,a.rhs+b.rhs⟩

def Each (w : ℝ → Values) := ∀ i, Measurable (fun t => (w t).get i)

theorem Each.add {a b : ℝ → Values} (ha : Each a) (hb : Each b) :
    Each (fun t => a t + b t) := by
  intro i
  have he := (ha i).add (hb i)
  cases i <;> exact he

structure Matches (p : Row) (z : ℝ) (a : Values) : Prop where
  gain : p.g.Holds z a.g
  rate : p.n.Holds z a.n
  slack : p.v.Holds z a.v
  residual : p.phi.Holds z a.phi
  price : p.j.Holds z a.j
  star : p.z.Holds z a.z
  buyers : p.N.Holds z a.N
  gap : p.Q.Holds z a.Q
  rhs : p.rhs.Holds z a.rhs

theorem empty_matches (z : ℝ) : Matches empty z 0 := by
  constructor <;> exact Aff.zero_holds _

theorem Matches.add {z : ℝ} {p q : Row} {a b : Values}
    (u : Matches p z a) (v : Matches q z b) : Matches (plus p q) z (a+b) :=
  ⟨u.gain.add v.gain,u.rate.add v.rate,u.slack.add v.slack,u.residual.add v.residual,
    u.price.add v.price,u.star.add v.star,u.buyers.add v.buyers,u.gap.add v.gap,u.rhs.add v.rhs⟩

def direct (w : ℝ → Values) : Direct where
  g t := (w t).g
  n t := (w t).n
  v t := (w t).v
  phi t := (w t).phi
  j t := (w t).j
  z t := (w t).z
  N t := (w t).N
  Q t := (w t).Q
  rhs t := (w t).rhs
  base t := 1 - prob t

theorem prob_meas : Measurable prob := by
  unfold prob earlyProb lateProb
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop) (by fun_prop)

def adjusted (p : Point) (q : Row) : Row :=
  { q with rhs := q.rhs - (one-p.pi)*q.v }

theorem covers_of_matches {l : ℝ} {p : Point} {q : Row} {w : ℝ → Values}
    (hw : Each w) (hp : ∀ t ∈ Ioo l (edge l), p.Holds (coord l t) t)
    (h : ∀ t ∈ Ioo l (edge l), Matches q (coord l t) (w t)) :
    (adjusted p q).Covers l (direct w) := by
  refine ⟨Cell.of_meas (hw .g) (fun t ht => (h t ht).gain),
    Cell.of_meas (hw .n) (fun t ht => (h t ht).rate),
    Cell.of_meas (hw .v) (fun t ht => (h t ht).slack),
    Cell.of_meas (hw .phi) (fun t ht => (h t ht).residual),
    Cell.of_meas (hw .j) (fun t ht => (h t ht).price),
    Cell.of_meas (hw .z) (fun t ht => (h t ht).star),
    Cell.of_meas (hw .N) (fun t ht => (h t ht).buyers),
    Cell.of_meas (hw .Q) (fun t ht => (h t ht).gap),
    Cell.of_meas ((hw .rhs).sub ((measurable_const.sub prob_meas).mul (hw .v))) ?_⟩
  intro t ht
  exact (h t ht).rhs.sub (((one_holds _).sub (hp t ht).pi).mul (h t ht).slack
    (coord_bound (Ioo_subset_Icc_self ht)))

end
end Program
end Secretary.General.Enclosure
