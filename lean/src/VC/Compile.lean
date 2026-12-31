/-
VC.Compile: the compiler of a linking file, as Lean functions.  A port, step for step, of
* compiler/gates.py: linear forms of the codes at the mark (`Lin`), the evaluation of a table at an integer (`evaluate`), the forms
  of one place (`placeForms`), Template A, the automaton (`automatonUnits`), and the answer writer (`writerUnits`);
* linking/gates_link.py: the name veto of every unit (`mkUnit`), the end states without an answer first (`noAnswerFirst`), the units
  of one program (`buildProgram`), the placement (`installPlace`) and the whole file (`buildFile`);
* (the placement, the file and the block format are in VC.File; Template B's port is in VC.TemplateBCompile).
Every function is computable, so that the kernel can compute the units of a program and compare them with a written file.
Not ported: Template B (sums), the reading layer's own construction (the reading layer is fixed once per host and enters through its
interface `Reading` and its certificate, see VC.Statement), the variant with a constant unit added to layer 0.
Where the Python code raises `Refused`, the functions here return `Except.error`.
-/
import Cert.BlockFinal

namespace VC

/-! ## Small tools -/

/-- insert into a sorted list without repetitions -/
def insU (x : ℤ) : List ℤ → List ℤ
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x = y then y :: ys else y :: insU x ys

/-- a finite set of whole numbers, as a sorted list without repetitions -/
def setU (l : List ℤ) : List ℤ := l.foldl (fun acc x => insU x acc) []

/-- lo, lo + 1, ..., hi (empty if hi < lo) -/
def rangeZ (lo hi : ℤ) : List ℤ := (List.range (hi - lo + 1).toNat).map fun i => lo + (i : ℤ)

/-- 2^e as a rational number -/
def pow2 (e : ℤ) : ℚ := if 0 ≤ e then ((2 ^ e.toNat : ℕ) : ℚ) else 1 / ((2 ^ (-e).toNat : ℕ) : ℚ)

/-- the odd part of a natural number (fuel: the number of halvings allowed) -/
def oddPart : ℕ → ℕ → ℕ
  | 0, n => n
  | f + 1, n => if n ≠ 0 ∧ n % 2 = 0 then oddPart f (n / 2) else n

/-- number of significant bits of a whole number (gates.py `sigbits`) -/
def sigbits (n : ℤ) : ℕ :=
  if n.natAbs = 0 then 0 else Nat.log2 (oddPart (Nat.log2 n.natAbs + 1) n.natAbs) + 1

/-- parts with at most 8 significant bits each, adding up to n (gates.py `split8`; fuel: |n| + 1 steps) -/
def split8Aux : ℕ → ℤ → List ℤ
  | 0, _ => []
  | f + 1, n =>
    if n = 0 then [] else
      let s : ℤ := if n < 0 then -1 else 1
      let a := n.natAbs
      let sh := (Nat.log2 a + 1) - 8
      let top : ℕ := a / 2 ^ sh * 2 ^ sh
      (s * (top : ℤ)) :: split8Aux f (n - s * (top : ℤ))

def split8 (n : ℤ) : List ℤ := split8Aux (n.natAbs + 1) n

/-- the least k, counting from k0, with p k (fuel: the number of values tried) -/
def leastFrom (p : ℕ → Bool) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | f + 1, k => if p k then some k else leastFrom p f (k + 1)

/-- the position of x in a list (its length if x is absent) -/
def posOf {α : Type} [BEq α] (x : α) : List α → ℕ
  | [] => 0
  | y :: ys => if y == x then 0 else posOf x ys + 1

/-- the whole numbers written in a string, separated by spaces (large data literals elaborate slowly as lists) -/
def parseInts (s : String) : List ℤ := (s.splitOn " ").filterMap String.toInt?

/-- the pairs (index, element) of a list -/
def withIdx {α : Type} (l : List α) : List (ℕ × α) := (List.range l.length).zip l

/-! ## Linear forms of the codes at the mark (gates.py, class `Lin`) -/

/-- `const + Σ coef * (the whole number held in column col)`, where column col holds that number times 2^exp (terms: (col, coef,
exp)).  `vals`: the values the form can take on the inputs of the program (sorted), or none, when [lo, hi] is used. -/
structure Lin where
  const : ℤ
  terms : List (ℕ × ℤ × ℤ)
  vals : Option (List ℤ)
  lo : Option ℤ
  hi : Option ℤ
  deriving Repr, Inhabited

namespace Lin

/-- the constructor of gates.py: zero terms dropped; a form without terms and without a range is the set of its constant; with a
set of values, lo and hi are its least and largest -/
def make (const : ℤ) (terms : List (ℕ × ℤ × ℤ)) (lo hi : Option ℤ) (vals : Option (List ℤ)) : Lin :=
  let t := terms.filter fun e => e.2.1 ≠ 0
  let vals := if t.isEmpty && vals.isNone && lo.isNone then some [const] else vals
  match vals with
  | some vs => let s := setU vs; ⟨const, t, some s, s.head?, s.getLast?⟩
  | none => ⟨const, t, none, lo, hi⟩

/-- the constant form `Lin(c)` -/
def ofConst (c : ℤ) : Lin := make c [] none none none

def isZero (L : Lin) : Bool := L.const == 0 && L.terms.all fun e => e.2.1 == 0

def scaled (L : Lin) (a : ℤ) : Lin :=
  let t := L.terms.map fun e => (e.1, e.2.1 * a, e.2.2)
  match L.vals, L.lo, L.hi with
  | some vs, _, _ => make (L.const * a) t none none (some (vs.map (· * a)))
  | none, some lo, some hi =>
    if hi - lo ≤ 4096 then make (L.const * a) t none none (some ((rangeZ lo hi).map (· * a)))
    else make (L.const * a) t (some (min (lo * a) (hi * a))) (some (max (lo * a) (hi * a))) none
  | none, _, _ => make (L.const * a) t none none none

/-- the terms of a sum: those of the first form (with the coefficients of the second added), then the new columns of the second -/
def mergeTerms (t u : List (ℕ × ℤ × ℤ)) : List (ℕ × ℤ × ℤ) :=
  u.foldl (fun acc e => if acc.any (·.1 == e.1) then
      acc.map (fun f => if f.1 == e.1 then (f.1, f.2.1 + e.2.1, f.2.2) else f)
    else acc ++ [e]) t

def plus (L M : Lin) : Lin :=
  let t := (mergeTerms L.terms M.terms).filter fun e => e.2.1 ≠ 0
  let disjoint := L.terms.all fun e => !(M.terms.any (·.1 == e.1))
  let lo : Option ℤ := do let a ← L.lo; let b ← M.lo; pure (a + b)
  let hi : Option ℤ := do let a ← L.hi; let b ← M.hi; pure (a + b)
  let r : Option (List ℤ) × Option ℤ × Option ℤ :=
    if t.isEmpty then (none, none, none)
    else if L.lo.isSome && M.lo.isSome then
      match L.vals, M.vals with
      | some a, some b =>
        if decide (a.length * b.length ≤ 4096) && disjoint then (some (a.flatMap fun x => b.map (x + ·)), none, none)
        else (none, lo, hi)
      | _, _ => (none, lo, hi)
    else (none, none, none)
  make (L.const + M.const) t r.2.1 r.2.2 r.1

/-- the row entries that give `scale *` this form against the normalised row at a mark, when every anchor normalises to exactly
2^sig and a column holding z 2^e to exactly z 2^(e+sig) (sig = 5 for one anchor in width 1024: 32 and z 2^(e+5), the frozen
compiler; sig = 4 for ten anchors in width 2560), and the entry of the anchor that carries the constant -/
def weights (L : Lin) (scale : ℚ) (sig : ℕ) : List (ℕ × ℚ) × ℚ :=
  ((L.terms.filter fun e => e.2.1 ≠ 0).map fun e => (e.1, scale * (e.2.1 : ℚ) / pow2 (e.2.2 + sig)),
    scale * (L.const : ℚ) / pow2 sig)

/-- the values of the form, as gates.py enumerates them -/
def values (L : Lin) : List ℤ :=
  match L.vals, L.lo, L.hi with
  | some vs, _, _ => vs
  | none, some lo, some hi => rangeZ lo hi
  | _, _, _ => []

/-- a column holding a whole number in [lo, hi] at scale 2^exp -/
def stored (col : ℕ) (exp lo hi : ℤ) : Lin := make 0 [(col, 1, exp)] (some lo) (some hi) none

end Lin

/-! ## Units and the builder (gates.py `Builder`, gates_link.py `VetoBuilder`) -/

/-- one MLP unit: the rest of its gate row (the veto part 2^vexp v stands on the columns where the veto is not 0), its up row and its
down column (output channel ↦ entry); every entry an exact rational number -/
structure SUnit where
  gate : List (ℕ × ℚ)
  up : List (ℕ × ℚ)
  down : List (ℕ × ℚ)
  vexp : ℕ
  deriving Repr, Inhabited, DecidableEq

/-- what the build of one program reads: the width, the anchor column, the pool of free code columns, the units per layer, the veto
(which columns are 0), its margin Kv, the name column at place 1 with its scale, and the constant column -/
structure Ctx where
  d : ℕ
  sig : ℕ
  anchor : ℕ
  pool : List ℕ
  upl : ℕ
  vetoZero : ℕ → Bool
  Kv : ℚ
  nameCol : ℕ
  nameExp : ℤ
  constCol : ℕ

/-- the builder's state: the code columns taken (in order), the largest value of every code column, the units of every layer -/
structure BState where
  used : List ℕ
  codeMax : List (ℕ × ℕ)
  layers : List (ℕ × List SUnit)
  deriving Inhabited

def BState.empty : BState := ⟨[], [], []⟩

abbrev BM := StateT BState (Except String)

def liftE {α : Type} (e : Except String α) : BM α := StateT.lift e

/-- the scale of every code: a code column holds z 2^-14 at the mark -/
def CODE_EXP : ℤ := -14

def take (C : Ctx) (n : ℕ) : BM (List ℕ) := do
  let s ← get
  let free := C.pool.filter fun c => !(s.used.contains c)
  if free.length < n then throw s!"{n} code columns asked, {free.length} free"
  let got := free.take n
  set { s with used := s.used ++ got }
  return got

def setMax (col v : ℕ) : BM Unit :=
  modify fun s =>
    let cm := if s.codeMax.any (fun e => e.1 == col) then s.codeMax.map (fun e => if e.1 == col then (col, v) else e)
      else s.codeMax ++ [(col, v)]
    { s with codeMax := cm }

/-- gates.py `stored`, with the record of the largest value -/
def storedB (col : ℕ) (lo hi : ℤ) : BM Lin := do
  setMax col (max lo.natAbs hi.natAbs)
  return Lin.stored col CODE_EXP lo hi

/-- add a to the entry of column c (a new entry at the end if there is none; nothing if a = 0) -/
def addAt (l : List (ℕ × ℚ)) (c : ℕ) (a : ℚ) : List (ℕ × ℚ) :=
  if a = 0 then l
  else if l.any (·.1 == c) then l.map fun e => if e.1 == c then (c, e.2 + a) else e
  else l ++ [(c, a)]

/-- the gate row and the up row of a unit before the name veto: the forms' weights against the normalised row, the constants on
the anchor -/
def baseRows (C : Ctx) (gateL upL : Lin) : List (ℕ × ℚ) × List (ℕ × ℚ) :=
  (addAt (gateL.weights 128 C.sig).1 C.anchor (gateL.weights 128 C.sig).2, addAt (upL.weights 1 C.sig).1 C.anchor (upL.weights 1 C.sig).2)

/-- the largest size the rest of a gate row can reach at a mark: 2^sig at the anchor, 255 2^(sig-14) at a code -/
def gateG (C : Ctx) (gate : List (ℕ × ℚ)) : ℚ :=
  (gate.map fun e => |e.2| * (if e.1 = C.anchor then pow2 C.sig else 255 * pow2 ((C.sig : ℤ) - 14))).sum

/-- the gate row with the name veto 128 K (n - a), K = 2^j -/
def vetoGate (C : Ctx) (gate : List (ℕ × ℚ)) (j : ℕ) : List (ℕ × ℚ) :=
  gate ++ [(C.nameCol, 128 * ((2 ^ j : ℕ) : ℚ) / pow2 (C.nameExp + C.sig)), (C.constCol, -(128 * ((2 ^ j : ℕ) : ℚ)) / pow2 (CODE_EXP + C.sig))]

/-- one unit (gates.py `Builder.unit` and gates_link.py `VetoBuilder.unit`): gate = 128 * gateL at the mark, up = upL, the given
down column; the name veto 128 K (n - a) (n the name code at place 1, a the constant column, both read as 2^(sig-14) when 1) with the
least power of two K such that 128 K >= G (1 + 2^-7) + 256, G the largest size of the rest of the gate; and the least veto exponent
k with 200 + 2 d B <= 2^k Kv, B the sum of the sizes of the whole rest -/
def mkUnit (C : Ctx) (gateL upL : Lin) (down : List (ℕ × ℚ)) : Except String SUnit :=
  let gate := (baseRows C gateL upL).1
  let up := (baseRows C gateL upL).2
  if gate.any (fun e => e.1 != C.anchor && !(C.vetoZero e.1)) then .error "a gate reads a column where the veto is not 0"
  else if gate.any (fun e => e.1 == C.nameCol || e.1 == C.constCol) then .error "a gate reads the name column or the constant column"
  else match leastFrom (fun j => decide (gateG C gate * (1 + 1 / 128) + 256 ≤ 128 * ((2 ^ j : ℕ) : ℚ))) 1000 0 with
    | none => .error "no factor for the name veto"
    | some j =>
      let gate' := vetoGate C gate j
      match leastFrom (fun k => decide (200 + 2 * (C.d : ℚ) * (gate'.map fun e => |e.2|).sum ≤ ((2 ^ k : ℕ) : ℚ) * C.Kv)) 1000 0 with
      | none => .error "no veto exponent"
      | some k => .ok ⟨gate', up, down, k⟩

def unitsAt (s : BState) (L : ℕ) : List SUnit := (s.layers.lookup L).getD []

def addUnits (L : ℕ) (us : List SUnit) : BM Unit :=
  modify fun s =>
    let ls := if s.layers.any (fun e => e.1 == L) then s.layers.map (fun e => if e.1 == L then (L, e.2 ++ us) else e)
      else s.layers ++ [(L, us)]
    { s with layers := ls }

/-- the loop of gates.py `place_jobs` as a recursion over the jobs, with the current layer L and the last layer used: a job that
does not fit into layer L goes to layer L + 1 -/
def placeJobsRec (C : Ctx) : ℕ → ℕ → List (List SUnit) → BM ℕ
  | _, last, [] => pure last
  | L, last, units :: rest => do
    if units.length > C.upl then throw "one evaluation needs more units than a layer has"
    let s ← get
    let L' := if C.upl - (unitsAt s L).length < units.length then L + 1 else L
    addUnits L' units
    placeJobsRec C L' (max last L') rest

/-- gates.py `place_jobs`: the jobs of one level into layers from `start` on, a job that does not fit into the next layer; the last
layer used -/
def placeJobs (C : Ctx) (start : ℕ) (jobs : List (List SUnit)) : BM ℕ := placeJobsRec C start start jobs

/-- every product of an on unit, 128 a b with a in [1, nOn] and b a value of an up part, is a bf16 number (gates.py
`check_products`) -/
def checkProducts (parts : List Lin) (nOn : ℕ) : Bool :=
  parts.all fun part => (List.range nOn).all fun a => part.values.all fun b => decide (sigbits (((a : ℤ) + 1) * b) ≤ 8)

/-- the second difference of a fixed table at x, with g(-1) = g(0) -/
def d2c (g : List ℤ) (x : ℕ) : ℤ := g.getD (x + 1) 0 - 2 * g.getD x 0 + (if x ≥ 1 then g.getD (x - 1) 0 else g.getD 0 0)

/-- the units of `evaluate` for a fixed table g (whole numbers): the constant g(0) and the ramps x in xs with the second differences
in the down rows, split into parts of at most 8 significant bits, every unit with up = 1 -/
def evalConst (C : Ctx) (z : Lin) (g : List ℤ) (outCol : ℕ) (downW : ℚ) (xs : List ℕ) : Except String (List SUnit) := do
  let c0 ← (if g.getD 0 0 ≠ 0 then split8 (g.getD 0 0) else []).mapM fun (part : ℤ) =>
    mkUnit C (Lin.ofConst 1) (Lin.ofConst 1) [(outCol, downW * (part : ℚ))]
  let rs ← xs.mapM fun (x : ℕ) =>
    (if d2c g x ≠ 0 then split8 (d2c g x) else []).mapM fun (part : ℤ) =>
      mkUnit C (z.plus (Lin.ofConst (-(x : ℤ)))) (Lin.ofConst 1) [(outCol, downW * (part : ℚ))]
  return c0 ++ rs.flatten

/-- the up parts of the ramp at x of a table of forms: its second difference, or, when some product of the ramp with it could have
more than 8 significant bits, its three terms -/
def rampParts (table : List Lin) (x : ℕ) (nOn : ℕ) : Except String (List Lin) :=
  let t0 := table.getD 0 default
  let gm1 := if x ≥ 1 then table.getD (x - 1) default else t0
  let tx := table.getD x default
  let tx1 := table.getD (x + 1) default
  let d2 := (tx1.plus (tx.scaled (-2))).plus gm1
  if d2.isZero then .ok []
  else if checkProducts [d2] nOn then .ok [d2]
  else
    let ps := [tx1, gm1, tx.scaled (-2)].filter fun p => !p.isZero
    if checkProducts ps nOn then .ok ps else .error "a product of a ramp and its up value has more than 8 significant bits"

/-- the units of `evaluate` for a table of forms: the constant unit (up = g(0)) and the ramps x in xs with their up parts -/
def evalForms (C : Ctx) (z : Lin) (table : List Lin) (outCol : ℕ) (downW : ℚ) (xs : List ℕ) (zh : ℤ) :
    Except String (List SUnit) := do
  let t0 := table.getD 0 default
  let c0 ← if t0.isZero then pure [] else (fun u => [u]) <$> mkUnit C (Lin.ofConst 1) t0 [(outCol, downW)]
  let rs ← xs.mapM fun (x : ℕ) => do
    let parts ← rampParts table x (zh - x).toNat
    parts.mapM fun p => mkUnit C (z.plus (Lin.ofConst (-(x : ℤ)))) p [(outCol, downW)]
  return c0 ++ rs.flatten

/-- gates.py `evaluate`: the units that write g(z) 2^outExp into outCol, for z with values in [0, n-1] and the table
[g(0), ..., g(n-1)], by g(z) = g(0) + Σ_x max(z - x, 0) D2g(x), D2g(x) = g(x+1) - 2 g(x) + g(x-1), g(-1) = g(0).  The ramps
x = 0, 1, ... below zh, the largest value z can take (Python: x in range(n - 1), stopping at x >= zh; zh <= n - 1 is checked). -/
def evaluate (C : Ctx) (z : Lin) (table : List Lin) (outCol : ℕ) (outExp : ℤ) : Except String (List SUnit) :=
  let n := table.length
  let zl : ℤ := z.lo.getD 0
  let zh : ℤ := z.hi.getD ((n : ℤ) - 1)
  if decide (zl < 0) || decide (zh > (n : ℤ) - 1) then .error "an evaluated integer can take a value outside 0..n-1"
  else if n > 256 then .error "an evaluated integer takes more than 256 values"
  else if table.all (fun g => g.terms.isEmpty) then
    evalConst C z (table.map (·.const)) outCol (pow2 outExp / 128) (List.range zh.toNat)
  else evalForms C z table outCol (pow2 outExp / 128) (List.range zh.toNat) zh

/-! ## Class codes and Template A (gates.py `place_forms`, `automaton_units`) -/

/-- the reading's codes of one place: scale 2^exp, class name ↦ column; a class without a column is the implicit one -/
structure Codes where
  exp : ℤ
  cols : List (String × ℕ)
  deriving Repr, Inhabited

/-- the form of a quantity that depends on the class at one place: tbl(class) -/
def placeForms (cp : Codes) (classes : List String) (tbl : String → ℤ) : Except String Lin := do
  let implicit := classes.filter fun nm => (cp.cols.lookup nm).isNone
  if implicit.length > 1 then throw "a place has two classes without a code column"
  let base : ℤ := match implicit.head? with | some nm => tbl nm | none => 0
  let terms := classes.filterMap fun nm => match cp.cols.lookup nm with
    | some col => if tbl nm - base ≠ 0 then some (col, tbl nm - base, cp.exp) else none
    | none => none
  return Lin.make base terms none none (some (classes.map tbl))

/-- a program of Template A (an automaton; programs/NAME.py): its name (the class name of its name token at reading place 1; for
the files built so far "letter_" ++ LETTER), W places (place 1 is the token next to the name, place W the farthest), S states, the
start state (before place W); for every place p its class names (`classes[p-1]`) and its transition (`delta[p-1][s]`: class name ↦
next state); for every end state its answer label or none (`out[s]`).  The set of names is the reading's alphabet at place 1, a
parameter of the reading. -/
structure ProgA where
  name : String
  W : ℕ
  S : ℕ
  start : ℕ
  classes : List (List String)
  delta : List (List (List (String × ℕ)))
  out : List (Option String)
  deriving Repr, Inhabited, DecidableEq

namespace ProgA

/-- a program written compactly (large data literals elaborate slowly as lists): the classes of the places separated by "|", the
names of one place by spaces; the transitions of the places separated by "|", the rows of the states by ";", the next states (in
the order of the place's classes) by spaces; the end states' labels by spaces, "-" for none -/
def ofCompact (name : String) (W S start : ℕ) (cls dlt out : String) : ProgA :=
  let classes : List (List String) := (cls.splitOn "|").map fun pl => (pl.splitOn " ").filter (· ≠ "")
  let delta : List (List (List (String × ℕ))) := ((dlt.splitOn "|").zip classes).map fun pc =>
    (pc.1.splitOn ";").map fun srow => pc.2.zip ((srow.splitOn " ").filterMap String.toNat?)
  let outs : List (Option String) := ((out.splitOn " ").filter (· ≠ "")).map fun o => if o = "-" then none else some o
  ⟨name, W, S, start, classes, delta, outs⟩

def cls (P : ProgA) (p : ℕ) : List String := P.classes.getD (p - 1) []
def step (P : ProgA) (p s : ℕ) (nm : String) : ℕ := (((P.delta.getD (p - 1) []).getD s []).lookup nm).getD 0
def outOf (P : ProgA) (s : ℕ) : Option String := P.out.getD s none

end ProgA

/-- the objects of the tree of compositions -/
inductive Obj where
  | stateLin (z : Lin)
  | state (z : Lin)
  | lin (f : List Lin)
  | fn (f : List Lin)
  deriving Inhabited

def Obj.table : Obj → List Lin
  | .lin f => f
  | .fn f => f
  | _ => []

/-- one level of the tree, pairs from the left: (state, f) ↦ f(state), (f, g) ↦ g ∘ f (S evaluations); an object left over is kept -/
def pairLevel (C : Ctx) (S : ℕ) : List Obj → BM (List Obj × List (List SUnit))
  | [] => pure ([], [])
  | [a] => pure ([a], [])
  | a :: b :: rest => do
    let g := b.table
    match a with
    | .stateLin z | .state z =>
      let cols ← take C 1
      let col := cols.getD 0 0
      let us ← liftE (evaluate C z g col CODE_EXP)
      let st ← storedB col 0 ((S : ℤ) - 1)
      let (nw, jobs) ← pairLevel C S rest
      pure (.state st :: nw, us :: jobs)
    | .lin f | .fn f =>
      let cols ← take C S
      let uss ← (List.range S).mapM fun s => liftE (evaluate C (f.getD s default) g (cols.getD s 0) CODE_EXP)
      let sts ← (List.range S).mapM fun s => storedB (cols.getD s 0) 0 ((S : ℤ) - 1)
      let (nw, jobs) ← pairLevel C S rest
      pure (.fn sts :: nw, uss ++ jobs)

/-- the loop of gates.py `automaton_units` as a recursion (at most `fuel` levels): while more than one object is left, pair the
objects (`pairLevel`) and place the level's jobs from the current layer on; the objects left and the next free layer -/
def levelsRec (C : Ctx) (S : ℕ) : ℕ → List Obj → ℕ → BM (List Obj × ℕ)
  | 0, objs, layer => pure (objs, layer)
  | fuel + 1, objs, layer =>
    if objs.length ≤ 1 then pure (objs, layer) else do
      let (nw, jobs) ← pairLevel C S objs
      let last ← placeJobs C layer jobs
      levelsRec C S fuel nw (last + 1)

/-- gates.py `automaton_units`: the final state as a form, the labels of the end states, and the next free layer -/
def automatonUnits (C : Ctx) (P : ProgA) (codes : ℕ → Codes) (first : ℕ) : BM (Lin × List (Option String) × ℕ) := do
  let phi : ℕ → Except String (List Lin) := fun p =>
    (List.range P.S).mapM fun s => placeForms (codes p) (P.cls p) (fun nm => (P.step p s nm : ℤ))
  let fW ← liftE (phi P.W)
  if P.start ≥ P.S then throw "the start state is not a state"
  let state := fW.getD P.start default
  let funcs ← (List.range (P.W - 1)).mapM fun i => do
    let f ← liftE (phi (P.W - 1 - i))
    pure (Obj.lin f)
  let (objs, layer) ← levelsRec C P.S (P.W + 1) (Obj.stateLin state :: funcs) first
  match objs with
  | [.stateLin z] =>
    -- W = 1: the state is stored, so that the writer reads one column
    let cols ← take C 1
    let col := cols.getD 0 0
    let us ← liftE (evaluate C z ((List.range P.S).map fun (s : ℕ) => Lin.ofConst (s : ℤ)) col CODE_EXP)
    let last ← placeJobs C layer [us]
    let z' ← storedB col 0 ((P.S : ℤ) - 1)
    return (z', (List.range P.S).map P.outOf, last + 1)
  | [.state z] => return (z, (List.range P.S).map P.outOf, layer)
  | _ => throw "the tree of compositions did not end in one state"

/-! ## The answer writer (gates.py `writer_units`) -/

/-- the certified answer library: the scale 2^eZ of the written answers (40), and for every label its answer token and its answer
vector (d whole numbers) -/
structure AnsLib where
  eZ : ℤ
  ans : List (String × ℕ × List ℤ)
  deriving Repr, Inhabited

def AnsLib.vec (lib : AnsLib) (L : String) : Option (List ℤ) := (lib.ans.find? (·.1 == L)).map (·.2.2)
def AnsLib.tok (lib : AnsLib) (L : String) : Option ℕ := (lib.ans.find? (·.1 == L)).map (·.2.1)

/-- the down column w * v (entries where v is not 0) -/
def downOf (d : ℕ) (w : ℚ) (v : List ℤ) : List (ℕ × ℚ) :=
  (List.range d).filterMap fun c => if v.getD c 0 ≠ 0 then some (c, w * (v.getD c 0 : ℚ)) else none

/-- the units that write 2^eZ u(label(z)) at the mark, for z with values in [0, n-1]: the constant unit (u of state 0) and the ramps
x below zh with the second differences of the answer vectors in their down columns -/
def writerUnits (C : Ctx) (lib : AnsLib) (z : Lin) (labels : List (Option String)) : Except String (List SUnit) := do
  let vecs ← labels.mapM fun L => match L with
    | none => (pure (List.replicate C.d (0 : ℤ)) : Except String (List ℤ))
    | some L => match lib.vec L with
      | none => throw s!"answer label {L} has no certified answer vector"
      | some u =>
        if u.any (fun x => decide (sigbits x > 8) || decide (x.natAbs > 2 ^ 15)) then
          throw s!"answer label {L}: an entry of its answer vector is not a whole number of at most 8 significant bits"
        else pure u
  let n := labels.length
  let zh : ℤ := z.hi.getD ((n : ℤ) - 1)
  let w : ℚ := pow2 (lib.eZ - 7)
  let v0 := vecs.getD 0 []
  let xs := (List.range (n - 1)).filter fun (x : ℕ) => decide ((x : ℤ) < zh)
  let d2 : ℕ → List ℤ := fun x =>
    let gm1 := if x ≥ 1 then vecs.getD (x - 1) [] else v0
    (List.range C.d).map fun c => (vecs.getD (x + 1) []).getD c 0 - 2 * (vecs.getD x []).getD c 0 + gm1.getD c 0
  let c0 ← if v0.any (· ≠ 0) then (fun u => [u]) <$> mkUnit C (Lin.ofConst 1) (Lin.ofConst 1) (downOf C.d w v0) else pure []
  let rs ← (xs.filter fun (x : ℕ) => (d2 x).any (· ≠ 0)).mapM fun (x : ℕ) =>
    mkUnit C (z.plus (Lin.ofConst (-(x : ℤ)))) (Lin.ofConst 1) (downOf C.d w (d2 x))
  let total : List ℤ := (List.range C.d).map fun c => (xs.map fun (x : ℕ) => |(d2 x).getD c 0| * (zh - (x : ℤ))).sum
  let mx : ℤ := total.foldl max 0 + vecs.foldl (fun m v => v.foldl (fun m x => max m |x|) m) 0
  if mx > 2 ^ 24 then throw "answer writer: the down sums exceed 24 bits"
  return c0 ++ rs

/-- `writerUnits` with the second differences of every ramp computed once for the 24-bit check (there `writerUnits` computes them
again for every column: d^3 steps per ramp); the same function (`writerUnits_fast`), which compiled code runs instead (`csimp`) -/
def writerUnitsFast (C : Ctx) (lib : AnsLib) (z : Lin) (labels : List (Option String)) : Except String (List SUnit) := do
  let vecs ← labels.mapM fun L => match L with
    | none => (pure (List.replicate C.d (0 : ℤ)) : Except String (List ℤ))
    | some L => match lib.vec L with
      | none => throw s!"answer label {L} has no certified answer vector"
      | some u =>
        if u.any (fun x => decide (sigbits x > 8) || decide (x.natAbs > 2 ^ 15)) then
          throw s!"answer label {L}: an entry of its answer vector is not a whole number of at most 8 significant bits"
        else pure u
  let n := labels.length
  let zh : ℤ := z.hi.getD ((n : ℤ) - 1)
  let w : ℚ := pow2 (lib.eZ - 7)
  let v0 := vecs.getD 0 []
  let xs := (List.range (n - 1)).filter fun (x : ℕ) => decide ((x : ℤ) < zh)
  let d2 : ℕ → List ℤ := fun x =>
    let gm1 := if x ≥ 1 then vecs.getD (x - 1) [] else v0
    (List.range C.d).map fun c => (vecs.getD (x + 1) []).getD c 0 - 2 * (vecs.getD x []).getD c 0 + gm1.getD c 0
  let c0 ← if v0.any (· ≠ 0) then (fun u => [u]) <$> mkUnit C (Lin.ofConst 1) (Lin.ofConst 1) (downOf C.d w v0) else pure []
  let rs ← (xs.filter fun (x : ℕ) => (d2 x).any (· ≠ 0)).mapM fun (x : ℕ) =>
    mkUnit C (z.plus (Lin.ofConst (-(x : ℤ)))) (Lin.ofConst 1) (downOf C.d w (d2 x))
  let D : List (ℕ × List ℤ) := xs.map fun (x : ℕ) => (x, d2 x)
  let total : List ℤ := (List.range C.d).map fun c => (D.map fun e => |e.2.getD c 0| * (zh - (e.1 : ℤ))).sum
  let mx : ℤ := total.foldl max 0 + vecs.foldl (fun m v => v.foldl (fun m x => max m |x|) m) 0
  if mx > 2 ^ 24 then throw "answer writer: the down sums exceed 24 bits"
  return c0 ++ rs

/-- the two writers are one function; compiled code (`#eval`, `native_decide`) runs `writerUnitsFast` -/
@[csimp] theorem writerUnits_fast : @writerUnits = @writerUnitsFast := by
  funext C lib z labels
  simp only [writerUnits, writerUnitsFast, List.map_map, Function.comp_def]

/-! ## One program of a linking file (gates_link.py) -/

/-- gates_link.py `no_answer_first`: the states after place 1 renumbered, those without an answer first (each group in its order) -/
def noAnswerFirst (P : ProgA) : ProgA :=
  let order := (List.range P.S).filter (fun s => (P.outOf s).isNone) ++ (List.range P.S).filter (fun s => (P.outOf s).isSome)
  let new : ℕ → ℕ := fun old => posOf old order
  { P with
    delta := match P.delta with
      | [] => []
      | row1 :: rest => (row1.map fun r => r.map fun e => (e.1, new e.2)) :: rest
    out := order.map P.outOf }

/-- the reading layers as the compiler sees them (reading.json): the anchor column that carries the gates' constants, all anchor
columns (1.0 each in the marker row, each normalised to exactly 2^sig at a mark), sig, the first layer of the programs' units, for every
reading place i (`codes[i-1]`, `toks[i-1]`) its codes and the token of every class, every other column the reading writes (separators,
the constant column), the separator columns, and the constant column (exactly 2^-14 at every mark) -/
structure Reading where
  anchor : ℕ
  anchors : List ℕ
  sig : ℕ
  first : ℕ
  codes : List Codes
  toks : List (List (String × ℕ))
  cols : List ℕ
  sepCols : List ℕ
  constCol : ℕ
  deriving Repr, Inhabited

def Reading.code (Rd : Reading) (i : ℕ) : Codes := Rd.codes.getD (i - 1) default

/-- what the compiler reads of the host and its certificate (kit.Model): the width, which veto entries are 0, the veto margin Kv,
the units per layer -/
structure HostC where
  d : ℕ
  vetoZero : ℕ → Bool
  Kv : ℚ
  upl : ℕ

/-- field c of a packed number by a shift (`Cert.fld` divides by 2^(16 c): a long division of the packed veto for every field); the
same function (`fld_fast`), which compiled code runs instead (`csimp`) -/
def fldFast (P c : ℕ) : ℕ := (P >>> (16 * c)) % 65536

/-- the two forms of a field are one function; compiled code (`#eval`, `native_decide`) runs `fldFast` -/
@[csimp] theorem fld_fast : @Cert.fld = @fldFast := by
  funext P c
  simp only [Cert.fld, fldFast, Nat.shiftRight_eq_div_pow]

/-- what the compiler reads of the host and its certificate: the width d, the veto (packed as in the earlier paper: field c of vq),
its margin Kn / 2^Ks, and F units per layer (the MLP width) -/
def hostC (vq Kn Ks d F : ℕ) : HostC where
  d := d
  vetoZero := fun c => Cert.fld vq c % 32768 == 0
  Kv := (Kn : ℚ) / 2 ^ Ks
  upl := F

/-- gates_link.py `build_program` for a Template A program: the stages of one program (its layers from `first` on, the writer last) and the builder's state -/
def buildProgramA (M : HostC) (Rd : Reading) (lib : AnsLib) (pool : List ℕ) (P : ProgA) :
    Except String (List (List SUnit) × BState) := do
  let names := Rd.code 1
  let some nameCol := names.cols.lookup P.name | throw s!"name {P.name} has no code column at place 1"
  let C : Ctx := { d := M.d, sig := Rd.sig, anchor := Rd.anchor, pool, upl := M.upl, vetoZero := M.vetoZero, Kv := M.Kv,
                   nameCol, nameExp := names.exp, constCol := Rd.constCol }
  let codes : ℕ → Codes := fun p => Rd.code (p + 1)
  let P' := noAnswerFirst P
  let ((z, labels, layer), s) ← (automatonUnits C P' codes Rd.first).run BState.empty
  let wu ← writerUnits C lib z labels
  let stages := (List.range (layer - Rd.first)).map (fun i => unitsAt s (Rd.first + i)) ++ [wu]
  return (stages, s)

end VC
