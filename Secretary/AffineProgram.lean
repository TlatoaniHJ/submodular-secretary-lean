import Secretary.AffineGrid
import Secretary.AffineExp

/-! Integer computation for Appendix D. Dates in the data are thousandths.
Program cells are indexed in ten-thousandths. All densities and checkpoint
weights are supplied in trillionths. The state stores three integrals per
checkpoint and one integral per forecast. -/

namespace Secretary.General.Enclosure.Program

abbrev Ends := ℕ × ℕ

structure Band where
  left : ℕ
  right : ℕ
  ordered : Ends
  thinned : Ends
  sample650 : Ends
  sample750 : Ends
  scalar : Ends
  residual : Ends

def Band.contains (v : Band) (k : ℕ) : Bool :=
  decide (v.left*10 ≤ k ∧ k < v.right*10)

def Band.ok (v : Band) (k : ℕ) : Bool := decide (
  405 ≤ v.left ∧ v.left < v.right ∧ v.right ≤ 1000 ∧
  (8500 ≤ k → v.scalar = (0,0)) ∧ (k < 8500 → v.thinned = (0,0)) ∧
  (k < 6500 → v.sample650 = (0,0)) ∧ (k < 7500 → v.sample750 = (0,0)))

def zero := Aff.zero
def one := Aff.const 1
def date (d : ℕ) := Aff.const d 1000
def initial := date 405
def frozen := date 650
def rate := frozen⁻¹

def time (k : ℕ) : Aff := ⟨(2*k+1)*unit/20000,unit/20000,2⟩

def density (v : Band) (e : Ends) (s : Aff) : Aff :=
  Aff.const e.1 (10^12) + (s - date v.left) *
    Aff.const ((e.2:ℤ)-e.1) (((v.right:ℤ)-v.left)*10^9)

def expOK (x : Aff) : Bool := decide (|x.a| ≤ unit ∧ x.spread ≤ unit)

structure Point where
  s : Aff
  gamma : Aff
  pi : Aff
  m : Aff
  h : Aff
  ok : Bool

def point (s : Aff) (late : Bool) : Point :=
  if late then
    let x := (s - frozen)*rate
    let growth := x.exp
    let den := growth + growth
    ⟨s, initial⁻¹ * frozen * growth, frozen - (frozen + initial*initial/frozen)/den,
      frozen,rate,expOK x && decide (0 < den.lo)⟩
  else
    ⟨s,s/initial,(s - initial*initial/s)*Aff.const 1 2,s,s⁻¹,decide (0 < s.lo)⟩

def atDate (d : ℕ) := point (date d) (decide (650 ≤ d))

def plus (a b : Row) : Row :=
  ⟨a.g+b.g,a.n+b.n,a.v+b.v,a.phi+b.phi,a.j+b.j,a.z+b.z,a.N+b.N,a.Q+b.Q,a.rhs+b.rhs⟩

def empty : Row := ⟨zero,zero,zero,zero,zero,zero,zero,zero,zero⟩

structure Checkpoint where
  last : ℕ
  switch : ℕ
  weight : ℕ

structure Memory where
  c : Checkpoint
  gamma : Tail
  moment : Tail
  eta : Tail

def initMem (c : Checkpoint) : Memory := ⟨c,.zero,.zero,.zero⟩

def compareAt (k : ℕ) (p : Point) (a : Memory) : Output Memory :=
  let c := a.c
  let valid := decide (405 ≤ c.switch ∧ c.switch ≤ c.last ∧ c.last ≤ 750)
  if c.last * 10 ≤ k then ⟨a,empty,valid⟩ else
  let o := Aff.const c.weight (10^12)
  let inv := p.gamma⁻¹
  let moment := p.m * inv
  let price := p.h * (one - p.m) * inv
  let g := p.gamma * a.gamma.here inv
  let gm := p.gamma * a.moment.here moment
  let eta := p.h * (one - p.m - p.gamma * a.eta.here price)
  let d := atDate c.switch
  let early := decide (k < c.switch * 10)
  let lam := if early then one else d.gamma * inv
  let u := one - p.h * g
  let alpha := u + p.m * ((if early then p.h else zero) * p.h * gm - lam).minZero
  let row : Row := ⟨o, o*g, -(o*u), -(o*alpha), -(o*eta), zero,
    (if early then o*p.h else zero)*(p.h*gm - g), zero, zero⟩
  ⟨⟨c,a.gamma.next inv,a.moment.next moment,a.eta.next price⟩,row,valid && d.ok⟩

def comparisons (k : ℕ) (p : Point) : List Memory → Output (List Memory)
  | [] => ⟨[],empty,true⟩
  | a :: rest =>
    let u := compareAt k p a
    let v := comparisons k p rest
    ⟨u.state :: v.state, plus u.row v.row, u.ok && v.ok⟩

def baseRow (p : Point) (v : Band) : Row :=
  let res := density v v.residual p.s
  let sc := density v v.scalar p.s
  let cost := (p.h - one) * sc
  ⟨zero,-res,sc,res,cost,-((p.h-one)*p.pi*sc),cost-p.h*res,zero,(one-p.pi)*sc⟩

inductive Kind where
  | ordered
  | thinned
  | sample650
  | sample750
  deriving DecidableEq

def Kind.switch : Kind → ℕ
  | .ordered => 1000
  | .thinned => 850
  | .sample650 => 650
  | .sample750 => 750

def Kind.ends (v : Band) : Kind → Ends
  | .ordered => v.ordered
  | .thinned => v.thinned
  | .sample650 => v.sample650
  | .sample750 => v.sample750

def forecast (k : ℕ) (p : Point) (v : Band) (kind : Kind) (a : Tail) : Output Tail :=
  let sigma := kind.switch
  let d := atDate sigma
  let after := decide (sigma * 10 ≤ k)
  let rho := density v (kind.ends v) p.s
  let x := date sigma - p.s
  let S := if after then p.gamma * x.exp else p.gamma
  let integrand := rho / S
  let u := S * a.here integrand
  let g := if after then rho + u else rho
  let q := if after then (p.h - rate)*u else zero
  let pi := one - p.pi
  let refValue := one - d.pi
  let den := refValue + p.pi * p.gamma / d.gamma
  let inv := if after then one else den⁻¹
  let ok := d.ok && (!after || expOK x) &&
    decide (0 < S.lo ∧ 0 < d.gamma.lo ∧ 0 < refValue.lo ∧ 0 < den.lo)
  let out : Row :=
    match kind with
    | .ordered =>
      ⟨g,u,u,p.h*u - (one - p.m * p.gamma⁻¹)*rho,zero,zero,zero,q,
        pi * (S⁻¹ + p.pi) * rho⟩
    | .thinned =>
      ⟨g,inv*u,zero,zero,zero,p.pi/S*rho,zero,q,pi/S*rho⟩
    | .sample650 | .sample750 =>
      let psi := refValue⁻¹
      let w := u / p.gamma * psi
      let s := p.gamma / d.gamma
      let cost := (p.h - one)*s*w
      if after then ⟨g,inv*u,zero,zero,zero,zero,zero,q,pi/S*rho*psi⟩
      else ⟨g,inv*u+(s-one)*w,s*w,zero,cost,zero,cost,q,pi/S*rho*psi⟩
  ⟨a.next integrand,out,ok⟩

structure State where
  points : List Memory
  ordered : Tail
  thinned : Tail
  sample650 : Tail
  sample750 : Tail

def init (cs : List Checkpoint) : State :=
  ⟨cs.map initMem,.zero,.zero,.zero,.zero⟩

def stepBand (v : Band) (k : ℕ) (a : State) : Output State :=
  let p := point (time k) (decide (6500 ≤ k))
  let b := comparisons k p a.points
  let u := forecast k p v .ordered a.ordered
  let t := forecast k p v .thinned a.thinned
  let i := forecast k p v .sample650 a.sample650
  let j := forecast k p v .sample750 a.sample750
  let row := plus (plus (plus (plus (plus b.row (baseRow p v)) u.row) t.row) i.row) j.row
  let out := { row with rhs := row.rhs - (one-p.pi)*row.v }
  let valid := v.ok k && p.ok && decide (0 < p.gamma.lo) &&
    b.ok && u.ok && t.ok && i.ok && j.ok
  ⟨⟨b.state,u.state,t.state,i.state,j.state⟩,out,valid⟩

def step (bands : List Band) (k : ℕ) (a : State) : Output State :=
  match bands.find? (fun v => v.contains k) with
  | none => ⟨a,empty,false⟩
  | some v => stepBand v k a

end Secretary.General.Enclosure.Program
