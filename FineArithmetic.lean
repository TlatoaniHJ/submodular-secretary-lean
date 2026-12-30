import CalendarArithmetic

/-! Natural-number evaluation of refined calendars. Probabilities
at the opening are represented by pairs of integers. All rounding
in the column recurrence and in the Taylor series is downwards. -/
namespace Secretary.RankStop
section
variable {k : Nat}

structure Detail (k : Nat) where
  u : Nat
  a : Nat
  v : Nat
  positive : 1 ≤ u
  bound : a ≤ k

inductive Entry (k : Nat)
  | mass
  | safe (c : Row k)
  | gain (c : Row k)
  deriving DecidableEq

abbrev Address (k : Nat) := Row k × Entry k

def Entry.count : Entry k → Nat
  | .mass => 0
  | .safe c | .gain c => c.val

def Entry.previous : Entry k → Entry k
  | .mass => .mass
  | .safe c => .safe (before c)
  | .gain c => .gain (before c)

def finalGain (k : Nat) : Entry k := .gain ⟨k,Nat.lt_succ_self _⟩

def detailStart (Q : Nat) (i : Address k) : Nat :=
  if i.1.val = 0 then
    match i.2 with
    | .mass | .safe _ => Q
    | .gain _ => 0
  else 0

def fastChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, m+1 => (n+1) * fastChoose n m / (m+1)

def natSum (c : Nat) (g : Nat → Nat) := ((List.range (c+1)).map g).sum

def hypNum (k a c : Nat) (g : Nat → Nat) :=
  natSum c fun h => fastChoose a h * fastChoose (k-a) (c-h) * g h

def binNum (B D v : Nat) (g : Nat → Nat) :=
  natSum v fun b => fastChoose v b * B^b * (D-B)^(v-b) * g b

def firstFrac (d : Detail k) (L B D : Nat) : Entry k → Nat × Nat
  | .mass => (L,1)
  | .safe c =>
    (hypNum k d.a c.val (fun h =>
      if d.v = 0 ∧ L ≤ h then L*D else L*D-(B+1)), fastChoose k c.val * D)
  | .gain c =>
    (hypNum k d.a c.val (fun h => binNum B D d.v (fun b => min L (h+b))),
      fastChoose k c.val * D^d.v * d.u)

def rememberEntry {α : Type} (g : Entry k → α) : Entry k → α :=
  let m := g .mass
  let s := Vector.ofFn (fun c => g (.safe c))
  let x := Vector.ofFn (fun c => g (.gain c))
  fun z => match z with
    | .mass => m
    | .safe c => s.get c
    | .gain c => x.get c

def packDetails (x : Address k → Nat) : Address k → Nat :=
  let w := Vector.ofFn fun j => rememberEntry (fun z => x (j,z))
  fun i => w.get i.1 i.2

def nextIn (L B D : Nat) (x : Entry k → Nat) : Entry k → Nat
  | .mass => L * x .mass
  | .safe c => x .mass * (D-(B+1)) / D + (L-1) * x (.safe c)
  | .gain c =>
    let m := max c.val L
    x (.safe c) * (L*c.val) / (k*m) +
      (if c.val = 0 then L * x (.gain c) else x (.gain c) * (L*(m-1)) / m)

def detailStep (d : Detail k) (l : Row k → Nat) (B D : Nat) :
    (Address k → Nat) → Address k → Nat :=
  let frac := rememberEntry (firstFrac d (l 0) B D)
  fun x i =>
    let j := before i.1
    let L := incoming l i.1
    let c := i.2.count
    let more :=
      if L = 0 then 0
      else if j.val = 0 then x (j,.mass) * (frac i.2).1 / (frac i.2).2
      else nextIn L B D (fun z => x (j,z)) i.2
    (2*k-l i.1-c) * x i + c * x (i.1,i.2.previous) + more

def detailSeries (F : (Address k → Nat) → Address k → Nat) (x : Address k → Nat)
    (Q τ : Nat) : Nat → (Address k → Nat) × (Address k → Nat)
  | 0 => (x,x)
  | j+1 =>
    let (u,v) := detailSeries F x Q τ j
    let y := F u
    let z := packDetails (fun i => y i * τ / (Q * (j+1)))
    (z,packDetails (fun i => v i + z i))

def detailCell (d : Detail k) (l : Row k → Nat) (Q B D r : Nat) (x : Address k → Nat) :=
  let w := Vector.ofFn l
  let F := detailStep d w.get B D
  let s := (detailSeries F x Q (duration Q B (B+1)) r).2
  let m := decay Q B (B+1) (2*k)
  packDetails (fun i => s i * m / Q)

def detailRun (d : Detail k) (Q D a : Nat) (l : Nat → Row k → Nat) (r : Nat → Nat) :
    Nat → Address k → Nat
  | 0 => detailStart Q
  | n+1 => detailCell d (l (a+n)) Q (a+n) D (r (a+n)) (detailRun d Q D a l r n)

def detailOutput (d : Detail k) (Q D a : Nat) (l : Nat → Row k → Nat) (r : Nat → Nat) :=
  let x := detailRun d Q D a l r (D-a)
  ((List.finRange (k+1)).map (fun j => x (j,finalGain k))).sum

structure Values (k : Nat) (α : Type) where
  mass : α
  safe : Vector α (k+1)
  gain : Vector α (k+1)

def storeValues {α : Type} (g : Entry k → α) : Values k α :=
  ⟨g .mass, Vector.ofFn (fun c => g (.safe c)), Vector.ofFn (fun c => g (.gain c))⟩

def readValues {α : Type} (y : Values k α) : Entry k → α
  | .mass => y.mass
  | .safe c => y.safe.get c
  | .gain c => y.gain.get c

abbrev Blocks (k : Nat) := Vector (Values k Nat) (k+1)

def blocks (x : Address k → Nat) : Blocks k :=
  Vector.ofFn (fun j => storeValues (fun z => x (j,z)))

def readBlocks (y : Blocks k) (i : Address k) := readValues (y.get i.1) i.2

def detailSeriesV (F : (Address k → Nat) → Address k → Nat) (x : Blocks k)
    (Q τ : Nat) : Nat → Blocks k × Blocks k
  | 0 => (x,x)
  | j+1 =>
    let (u,v) := detailSeriesV F x Q τ j
    let y := F (readBlocks u)
    let z := blocks (fun i => y i * τ / (Q * (j+1)))
    (z,blocks (fun i => readBlocks v i + readBlocks z i))

def detailCellV (d : Detail k) (l : Row k → Nat) (Q B D r : Nat) (x : Blocks k) :=
  let w := Vector.ofFn l
  let frac := storeValues (firstFrac d (l 0) B D)
  let F := fun (x : Address k → Nat) (i : Address k) =>
    let j := before i.1
    let L := incoming w.get i.1
    let c := i.2.count
    let more :=
      if L = 0 then 0
      else if j.val = 0 then
        let rat := readValues frac i.2
        x (j,.mass) * rat.1 / rat.2
      else nextIn L B D (fun z => x (j,z)) i.2
    (2*k-w.get i.1-c) * x i + c * x (i.1,i.2.previous) + more
  let s := (detailSeriesV F x Q (duration Q B (B+1)) r).2
  let m := decay Q B (B+1) (2*k)
  blocks (fun i => readBlocks s i * m / Q)

def detailRunV (d : Detail k) (Q D a : Nat) (l : Nat → Row k → Nat) (r : Nat → Nat) :
    Nat → Blocks k
  | 0 => blocks (detailStart Q)
  | n+1 => detailCellV d (l (a+n)) Q (a+n) D (r (a+n)) (detailRunV d Q D a l r n)

def detailTotal (d : Detail k) (Q D a : Nat) (l : Nat → Row k → Nat) (r : Nat → Nat) :=
  let x := detailRunV d Q D a l r (D-a)
  ((List.finRange (k+1)).map (fun j => readBlocks x (j,finalGain k))).sum


end
end Secretary.RankStop
