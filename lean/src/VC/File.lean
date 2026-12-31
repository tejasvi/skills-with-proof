/-
VC.File: programs of both templates, their placement in the gate layers, the linking file, its validity and its block data (a port
of linking/gates_link.py `install`, `install_fixed`, `build_file`; split from VC.Compile so that Template B's port can dispatch).
-/
import VC.Compile
import VC.TemplateBCompile

namespace VC

/-- a program of either template: an automaton (Template A, VC.Compile) or sums with a lookup (Template B, VC.TemplateBCompile) -/
inductive Prog where
  | A (P : ProgA)
  | B (P : ProgB)
  deriving Inhabited

/-- the name of a program (its class name at reading place 1) -/
def Prog.name : Prog → String
  | .A P => P.name
  | .B P => P.name

/-- the class names of a program at its place p -/
def Prog.cls : Prog → ℕ → List String
  | .A P, p => P.cls p
  | .B P, p => P.cls p

/-- the stages of one program, by its template -/
def buildProgramP (M : HostC) (Rd : Reading) (lib : AnsLib) (pool : List ℕ) : Prog → Except String (List (List SUnit) × BState)
  | .A P => buildProgramA M Rd lib pool P
  | .B P => buildProgramB M Rd lib pool P

/-! ## Well-formedness (decidable) -/

/-- a well-formed Template A program: 1 <= W, its operand fits into the reading places 2 .. W + 1, 1 <= S <= 16, the start state is
a state; at every place: distinct class names, exactly one of them without a code column of the reading (the implicit class,
"other"), and a next state for every state and class -/
def ProgA.wfB (Rd : Reading) (P : ProgA) : Bool :=
  decide (1 ≤ P.W) && decide (P.W + 1 ≤ Rd.codes.length) && decide (1 ≤ P.S) && decide (P.S ≤ 16) && decide (P.start < P.S) &&
  P.classes.length == P.W && P.delta.length == P.W && P.out.length == P.S &&
  (List.range P.W).all fun i =>
    decide (P.cls (i + 1)).Nodup &&
    ((P.cls (i + 1)).filter fun nm => ((Rd.code (i + 2)).cols.lookup nm).isNone).length == 1 &&
    (P.delta.getD i []).length == P.S &&
    (List.range P.S).all fun s => (P.cls (i + 1)).all fun nm =>
      (((P.delta.getD i []).getD s []).lookup nm).isSome && decide (P.step (i + 1) s nm < P.S)

/-- all code columns of the reading -/
def Reading.allCodeCols (Rd : Reading) : List ℕ := Rd.codes.flatMap fun cp => cp.cols.map (·.2)

/-- a well-formed reading interface for width d: codes at scale 2^-14; at every place the classes of the codes and of the tokens
agree, with distinct names and distinct tokens; the anchors (the constant one among them), the constant column, the code columns and
the separator columns are distinct columns below d with veto entry 0; the constant column and the separator columns are among the
reading's own columns; and the reading row alone (one code per place and the constant column) meets uniform bound 1 -/
def Reading.wfB (Rd : Reading) (vq d : ℕ) : Bool :=
  decide (1 ≤ Rd.first) && Rd.codes.length == Rd.toks.length && Rd.anchors.contains Rd.anchor &&
  Rd.codes.all (fun cp => cp.exp == -14 && decide (cp.cols.map (·.1)).Nodup) &&
  (List.range Rd.codes.length).all (fun i =>
    (Rd.toks.getD i []).map (·.1) == (Rd.code (i + 1)).cols.map (·.1) && decide ((Rd.toks.getD i []).map (·.2)).Nodup) &&
  decide (Rd.anchors ++ Rd.constCol :: (Rd.allCodeCols ++ Rd.sepCols)).Nodup &&
  (Rd.anchors ++ Rd.constCol :: (Rd.allCodeCols ++ Rd.sepCols)).all (fun c => decide (c < d) && Cert.fld vq c % 32768 == 0) &&
  Rd.cols.contains Rd.constCol && Rd.sepCols.all Rd.cols.contains && decide (Rd.codes.length + 1 ≤ 2 ^ 19)

/-- a well-formed program of either template -/
def Prog.wfB (Rd : Reading) : Prog → Bool
  | .A P => P.wfB Rd
  | .B P => P.wfB Rd

/-! ## Placement and the whole file (gates_link.py `install`, `build_file`) -/

/-- the latest layer L <= limit, L >= lo, with room for s more units (fuel: limit + 1 steps) -/
def lateFit (upl lo s : ℕ) (load : ℕ → ℕ) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | f + 1, L => if L < lo then none else if load L + s ≤ upl then some L else if L = 0 then none else lateFit upl lo s load f (L - 1)

/-- the layers of stages j-1, ..., 0 of a program, each as late as it fits and below the next -/
def placeDown (upl first : ℕ) (load : ℕ → ℕ) (sizes : List ℕ) : ℕ → ℕ → Option (List ℕ)
  | 0, _ => some []
  | j + 1, limit => do
    let L ← lateFit upl (first + j) (sizes.getD j 0) load (limit + 1) limit
    let below ← placeDown upl first load sizes j (L - 1)
    pure (below ++ [L])

/-- gates_link.py `install`: the programs one after another, each writer in layer Ltot, the earlier stages as late as they fit; the
layer of every stage of every program, or none -/
def installPlace (upl first Ltot : ℕ) : List (List ℕ) → (ℕ → ℕ) → Option (List (List ℕ))
  | [], _ => some []
  | sizes :: rest, load => do
    let n := sizes.length
    if n = 0 then failure
    if load Ltot + sizes.getLastD 0 > upl then failure
    let below ← placeDown upl first load sizes (n - 1) (Ltot - 1)
    let pl := below ++ [Ltot]
    let load' : ℕ → ℕ := fun L => load L + ((List.range n).filter fun j => pl.getD j 0 = L).foldl (fun a j => a + sizes.getD j 0) 0
    let r ← installPlace upl first Ltot rest load'
    pure (pl :: r)

/-- the least number of layers, from `start` on (fuel: the number of tries), at which every program fits -/
def findPlace (upl first : ℕ) (sizes : List (List ℕ)) : ℕ → ℕ → Option (ℕ × List (List ℕ))
  | 0, _ => none
  | f + 1, L => match installPlace upl first L sizes (fun _ => 0) with
    | some pl => some (L, pl)
    | none => findPlace upl first sizes f (L + 1)


/-- a linking file: its programs (in the order of installation), the first and the last gate layer, the stages of every program
(the writer last), and where every stage stands: (layer, first slot); stage j of a program fills the slots first slot, first slot + 1,
... of its layer with its units in their order -/
structure File where
  progs : List Prog
  first : ℕ
  depth : ℕ
  stages : List (List (List SUnit))
  place : List (List (ℕ × ℕ))
  deriving Inhabited

/-- the units of gate layer L with their slots: the stages placed in L, program after program -/
def File.slotsAt (F : File) (L : ℕ) : List (ℕ × SUnit) :=
  (F.stages.zip F.place).flatMap fun sp => (sp.1.zip sp.2).flatMap fun e =>
    if e.2.1 == L then (withIdx e.1).map fun ju => (e.2.2 + ju.1, ju.2) else []

/-- the units of the gate layers first, ..., depth, with their slots -/
def File.layerSlots (F : File) : List (List (ℕ × SUnit)) :=
  (List.range (F.depth + 1 - F.first)).map fun i => F.slotsAt (F.first + i)

/-- zeroing the slots of program i: the file without program i, every other unit in its slot -/
def File.zero (F : File) (i : ℕ) : File :=
  { F with progs := F.progs.eraseIdx i, stages := F.stages.eraseIdx i, place := F.place.eraseIdx i }

/-- an exact value is a bf16 number: 0, or z / 2^e with z of at most 8 significant bits and the exponent in the normal range -/
def qOk (x : ℚ) : Bool := x == 0 || (x.den == 2 ^ Nat.log2 x.den && Cert.encOk x.num (-(Nat.log2 x.den : ℤ)))

/-- every entry of a unit is a bf16 number -/
def SUnit.ok (u : SUnit) : Bool := u.gate.all (qOk ·.2) && u.up.all (qOk ·.2) && u.down.all (qOk ·.2)

/-- the pool of code columns of the programs (gates_link.py): veto entry 0, not the anchor, no column of the reading -/
def poolOf (M : HostC) (Rd : Reading) : List ℕ :=
  let rcols := Rd.cols ++ Rd.codes.flatMap fun cp => cp.cols.map (·.2)
  (List.range M.d).filter fun c => M.vetoZero c && c != Rd.anchor && !(Rd.anchors.contains c) && !(rcols.contains c)

/-- the 24-bit budget of a gate row at a mark, an ADDED check of the Lean compiler (the Python compiler does not make it; on the files
built so far it holds with a factor of about 200 to spare): every product of the gate row with the normalised row at a mark is a
whole multiple of 2^7 (anchor 32, a code 2^-9 z with |z| <= 255, the name and the constant column at most 2^-9), and the sum of the
largest sizes of the products is at most 2^31 = 2^(24 + 7), so that the contract's lin_exact24 gives the exact sum -/
def SUnit.gateBudgetOK (sig anchor nameCol constCol : ℕ) (u : SUnit) : Bool :=
  decide ((u.gate.map fun e => |e.2| * (if e.1 = anchor then pow2 sig else if e.1 = nameCol ∨ e.1 = constCol then
    pow2 ((sig : ℤ) - 14) else 255 * pow2 ((sig : ℤ) - 14))).sum ≤ 2 ^ 31)

/-- the 24-bit budget of an up row at a mark, an ADDED check of the Lean compiler like the gate budget: every product of the up row
with the normalised row at a mark is a whole number (anchor 2^sig, a code 2^(sig-14) z with |z| <= 255), and the sum of the largest
sizes of the products is at most 2^24, so that the contract's lin_exact24 gives the exact up sum -/
def SUnit.upBudgetOK (sig anchor : ℕ) (u : SUnit) : Bool :=
  decide ((u.up.map fun e => |e.2| * (if e.1 = anchor then pow2 sig else 255 * pow2 ((sig : ℤ) - 14))).sum ≤ 2 ^ 24)

/-- the columns a unit may read at a mark: the anchor that carries the constants, the constant column, the reading's code columns
(the name columns among them) and the pool -/
def readCols (M : HostC) (Rd : Reading) (c : ℕ) : Bool :=
  c == Rd.anchor || c == Rd.constCol || Rd.allCodeCols.contains c || (poolOf M Rd).contains c

/-- `readCols` with the code columns and the pool computed once for all columns (`readCols M Rd` computes the pool again for every
column it is asked about: d steps with a division of the packed veto each); the same function (`readCols_fast`), which compiled
code runs instead (`csimp`) -/
def readColsFast (M : HostC) (Rd : Reading) : ℕ → Bool :=
  let codes := Rd.allCodeCols
  let pool := poolOf M Rd
  fun c => c == Rd.anchor || c == Rd.constCol || codes.contains c || pool.contains c

/-- the two forms of the readable columns are one function; compiled code (`#eval`, `native_decide`) runs `readColsFast` -/
@[csimp] theorem readCols_fast : @readCols = @readColsFast := rfl

/-- the columns a unit reads, an ADDED check of the Lean compiler: its gate and up rows read only columns that `readCols` allows (the
anchor, the constant column, the reading's codes, the pool; never another anchor or a separator column) -/
def SUnit.readsOK (allowed : ℕ → Bool) (u : SUnit) : Bool := u.gate.all (fun e => allowed e.1) && u.up.all (fun e => allowed e.1)

/-- distinct columns in the gate row and in the up row of a unit, an ADDED check of the Lean compiler (every unit that `mkUnit` makes
has them: the forms' columns are distinct, the anchor, the name and the constant column come once each) -/
def SUnit.keysOK (u : SUnit) : Bool := decide (u.gate.map (·.1)).Nodup && decide (u.up.map (·.1)).Nodup

/-- the bounds of the earlier paper's block check for one unit (lemma S1), an ADDED check of the Lean compiler: the veto inequality
with the unit's own exponent (every unit that `mkUnit` makes has it), the veto exponent at most 40, every listed gate and up entry at
most 2^40 in size, at most d entries in each row -/
def SUnit.blockOK (d : ℕ) (Kv : ℚ) (u : SUnit) : Bool :=
  decide (200 + 2 * (d : ℚ) * (u.gate.map fun g => |g.2|).sum ≤ ((2 ^ u.vexp : ℕ) : ℚ) * Kv) && decide (u.vexp ≤ 40) &&
  u.gate.all (fun g => decide (|g.2| ≤ 2 ^ 40)) && u.up.all (fun g => decide (|g.2| ≤ 2 ^ 40)) &&
  decide (u.gate.length ≤ d) && decide (u.up.length ≤ d)

/-- the stages the compiler makes of one program, with the checks that build_file makes for it: uniform bound 1 (one code for every
reading place, the constant column and the program's own codes: sum of the squares of the largest values at most 2^19) and every
entry a bf16 number; and the added checks of the gate and the up budgets -/
def progStages (M : HostC) (Rd : Reading) (lib : AnsLib) (P : Prog) : Except String (List (List SUnit)) := do
  let (stages, s) ← buildProgramP M Rd lib (poolOf M Rd) P
  let sqOK : Bool := decide (Rd.codes.length + 1 + (s.codeMax.map fun e => e.2 ^ 2).sum ≤ 2 ^ 19)
  -- the same bound by the program's columns (an ADDED check; for Template A it is the bound above: every column the program takes
  -- holds a state, at most S - 1)
  let sqA : Bool := match P with
    | .A Pa => decide (Rd.codes.length + 1 + s.used.length * (Pa.S - 1) ^ 2 ≤ 2 ^ 19)
    | .B _ => true
  let nameCol := ((Rd.code 1).cols.lookup P.name).getD 0
  -- one chain of checks, in the order of build_file and then the added checks (written as one if-else chain, so that a proof
  -- can follow it case by case)
  if !sqOK then throw s!"program {P.name}: codes at the mark above the bound"
  else if !sqA then throw s!"program {P.name}: the states at the mark above the bound (added check)"
  else if !(stages.all fun st => st.all SUnit.ok) then throw s!"program {P.name}: a value that is not a bf16 number"
  else if !(stages.all fun st => st.all (SUnit.gateBudgetOK Rd.sig Rd.anchor nameCol Rd.constCol)) then
    throw s!"program {P.name}: a gate row above the 24-bit budget (added check)"
  else if !(stages.all fun st => st.all (SUnit.upBudgetOK Rd.sig Rd.anchor)) then
    throw s!"program {P.name}: an up row above the 24-bit budget (added check)"
  else if !(stages.all fun st => st.all (SUnit.readsOK (readCols M Rd))) then
    throw s!"program {P.name}: a unit reads a column outside the anchor, the reading's codes and the pool (added check)"
  else if !(stages.all fun st => st.all SUnit.keysOK) then
    throw s!"program {P.name}: a row of a unit has two entries in one column (added check)"
  else if !(stages.all fun st => st.all (SUnit.blockOK M.d M.Kv)) then
    throw s!"program {P.name}: a unit outside the bounds of the block check (added check)"
  else return stages

/-- `progStages` with the pool and the reading's code columns computed once for the check of the columns that the units read
(compiled code passes `readCols M Rd` on as `fun c => readCols M Rd c`, which computes the pool again for every column it is asked
about); the same function (`progStages_fast`), which compiled code runs instead (`csimp`) -/
def progStagesFast (M : HostC) (Rd : Reading) (lib : AnsLib) (P : Prog) : Except String (List (List SUnit)) := do
  let pool := poolOf M Rd
  let codes := Rd.allCodeCols
  let allowed : ℕ → Bool := fun c => c == Rd.anchor || c == Rd.constCol || codes.contains c || pool.contains c
  let (stages, s) ← buildProgramP M Rd lib pool P
  let sqOK : Bool := decide (Rd.codes.length + 1 + (s.codeMax.map fun e => e.2 ^ 2).sum ≤ 2 ^ 19)
  let sqA : Bool := match P with
    | .A Pa => decide (Rd.codes.length + 1 + s.used.length * (Pa.S - 1) ^ 2 ≤ 2 ^ 19)
    | .B _ => true
  let nameCol := ((Rd.code 1).cols.lookup P.name).getD 0
  if !sqOK then throw s!"program {P.name}: codes at the mark above the bound"
  else if !sqA then throw s!"program {P.name}: the states at the mark above the bound (added check)"
  else if !(stages.all fun st => st.all SUnit.ok) then throw s!"program {P.name}: a value that is not a bf16 number"
  else if !(stages.all fun st => st.all (SUnit.gateBudgetOK Rd.sig Rd.anchor nameCol Rd.constCol)) then
    throw s!"program {P.name}: a gate row above the 24-bit budget (added check)"
  else if !(stages.all fun st => st.all (SUnit.upBudgetOK Rd.sig Rd.anchor)) then
    throw s!"program {P.name}: an up row above the 24-bit budget (added check)"
  else if !(stages.all fun st => st.all (SUnit.readsOK allowed)) then
    throw s!"program {P.name}: a unit reads a column outside the anchor, the reading's codes and the pool (added check)"
  else if !(stages.all fun st => st.all SUnit.keysOK) then
    throw s!"program {P.name}: a row of a unit has two entries in one column (added check)"
  else if !(stages.all fun st => st.all (SUnit.blockOK M.d M.Kv)) then
    throw s!"program {P.name}: a unit outside the bounds of the block check (added check)"
  else return stages

/-- the two forms of a program's stages are one function; compiled code (`#eval`, `native_decide`) runs `progStagesFast` -/
@[csimp] theorem progStages_fast : @progStages = @progStagesFast := rfl

/-- the first slots of the stages, program after program: each stage takes the next free slots of its layer -/
def assignSlots : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → List (List (ℕ × ℕ))
  | pl :: pls, sz :: szs, cnt =>
    ((pl.zip sz).map fun e => (e.1, cnt e.1)) ::
      assignSlots pls szs (fun L => cnt L + ((pl.zip sz).filter fun e => e.1 == L).foldl (fun a e => a + e.2) 0)
  | _, _, _ => []

/-- what the compiler makes of a list of programs: the file of the programs it installs, and the programs it refuses, by name,
with the reason (gates_link.py: a program the templates refuse, or, at fixed depth, one that does not fit, is refused and the
others are installed) -/
structure Built where
  file : File
  refused : List (String × String)
  deriving Inhabited

/-- gates_link.py `install_fixed`: the programs one after another into the slots still free in the gate layers first .. W (writer
in W, each earlier stage as late as it fits below the next); a program that does not fit is refused with the reason, nothing
installed before is moved.  The layers of the stages of every installed program, and the refused programs -/
def installFixed (upl first W : ℕ) : List (String × List ℕ) → (ℕ → ℕ) → List (String × List ℕ) × List (String × String)
  | [], _ => ([], [])
  | (nm, sizes) :: rest, load =>
    let n := sizes.length
    if first + n - 1 > W then
      let r := installFixed upl first W rest load
      (r.1, (nm, s!"placement: needs {n} gate layers, the file has {W + 1 - first}") :: r.2)
    else if load W + sizes.getLastD 0 > upl then
      let r := installFixed upl first W rest load
      (r.1, (nm, s!"placement: writer layer {W} full") :: r.2)
    else match placeDown upl first load sizes (n - 1) (W - 1) with
      | none =>
        let r := installFixed upl first W rest load
        (r.1, (nm, "placement: a stage finds no layer with room") :: r.2)
      | some below =>
        let pl := below ++ [W]
        let load' : ℕ → ℕ := fun L =>
          load L + ((List.range n).filter fun j => pl.getD j 0 = L).foldl (fun a j => a + sizes.getD j 0) 0
        let r := installFixed upl first W rest load'
        ((nm, pl) :: r.1, r.2)

/-- gates_link.py `build_file` (current version, which equals the frozen one on lists that it accepts entirely): every program
built by the templates; a program they refuse (or that breaks uniform bound 1) is refused with the reason and the others go on; no
program built: refused.  Then the placement: without a writer layer, the least depth at which every built program fits (writer
layer first + longest - 1, ..., first + 39; `install`); with the writer layer W fixed in advance, `install_fixed` (a program that
does not fit is refused).  Every installed program's units go into the next free slots of its layers, in the order of the list. -/
def buildWith (W : Option ℕ) (M : HostC) (Rd : Reading) (lib : AnsLib) (progs : List Prog) : Except String Built := do
  if !decide (progs.map (·.name)).Nodup then throw "two programs of the file have the same name"
  let results := progs.map fun P => (P, progStages M Rd lib P)
  let built : List (Prog × List (List SUnit)) := results.filterMap fun r => match r.2 with
    | .ok st => some (r.1, st)
    | .error _ => none
  let refusedT : List (String × String) := results.filterMap fun r => match r.2 with
    | .error e => some (r.1.name, "templates: " ++ e)
    | .ok _ => none
  if built.isEmpty then throw "no program of the file could be built"
  match W with
  | none =>
    let longest := built.foldl (fun m b => max m b.2.length) 0
    let sizes := built.map fun b => b.2.map List.length
    let start := Rd.first + longest - 1
    let some (Ltot, place) := findPlace M.upl Rd.first sizes (Rd.first + 40 - start) start
      | throw "the programs do not fit into 40 layers"
    return ⟨⟨built.map (·.1), Rd.first, Ltot, built.map (·.2), assignSlots place sizes (fun _ => 0)⟩, refusedT⟩
  | some Wl =>
    if Wl < Rd.first then throw "the writer layer lies before the first gate layer"
    let (placed, refusedP) := installFixed M.upl Rd.first Wl (built.map fun b => (b.1.name, b.2.map List.length)) (fun _ => 0)
    let kept := built.filter fun b => placed.any (·.1 == b.1.name)
    let place := kept.map fun b => ((placed.lookup b.1.name).getD [])
    let sizes := kept.map fun b => b.2.map List.length
    return ⟨⟨kept.map (·.1), Rd.first, Wl, kept.map (·.2), assignSlots place sizes (fun _ => 0)⟩, refusedT ++ refusedP⟩

/-- the least-depth mode (the files built so far: L1, L1+T, L1o, L1o+T) -/
def buildFile (M : HostC) (Rd : Reading) (lib : AnsLib) (progs : List Prog) : Except String Built :=
  buildWith none M Rd lib progs

/-- the fixed-depth mode: the writer layer W (= the number of added layers - 1) is fixed for the file in advance, so that every
later installation only fills free slots -/
def buildFileAt (W : ℕ) (M : HostC) (Rd : Reading) (lib : AnsLib) (progs : List Prog) : Except String Built :=
  buildWith (some W) M Rd lib progs

/-- strictly increasing -/
def incr : List ℕ → Bool
  | a :: b :: rest => decide (a < b) && incr (b :: rest)
  | _ => true

/-- the slot ranges (layer, first slot, end) of all stages of a file -/
def File.ranges (F : File) : List (ℕ × ℕ × ℕ) :=
  (F.stages.zip F.place).flatMap fun sp => (sp.1.zip sp.2).map fun e => (e.2.1, e.2.2, e.2.2 + e.1.length)

/-- no two stages share a slot -/
def disjointRanges : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | r :: rs => rs.all (fun q => q.1 != r.1 || decide (r.2.2 ≤ q.2.1) || decide (q.2.2 ≤ r.2.1)) && disjointRanges rs

/-- **a valid file** (decidable): distinct names; every program's stages are exactly what the compiler makes of it; every program's
stages stand in strictly increasing layers from the first gate layer on, its writer in the last one; every stage fits into the
3,072 slots of its layer; no two stages share a slot.  Every file that `buildFile` returns is valid, and zeroing the slots of a
program keeps a file valid. -/
def File.validB (M : HostC) (Rd : Reading) (lib : AnsLib) (F : File) : Bool :=
  F.first == Rd.first && decide (1 ≤ F.first) && F.stages.length == F.progs.length && F.place.length == F.progs.length &&
  decide (F.progs.map (·.name)).Nodup &&
  (F.progs.zip F.stages).all (fun ps => match progStages M Rd lib ps.1 with
    | .ok st => st == ps.2
    | .error _ => false) &&
  (F.stages.zip F.place).all (fun sp => sp.1.length == sp.2.length && (sp.2.getLast?.map (·.1)) == some F.depth &&
    incr (sp.2.map (·.1)) && sp.2.all (fun e => decide (F.first ≤ e.1)) &&
    (sp.1.zip sp.2).all (fun e => decide (e.2.2 + e.1.length ≤ M.upl))) &&
  disjointRanges F.ranges

/-- installing one more program into a file: its stages, placed at (layer, first slot) -/
def File.add (F : File) (P : Prog) (st : List (List SUnit)) (pl : List (ℕ × ℕ)) : File :=
  { F with progs := F.progs ++ [P], stages := F.stages ++ [st], place := F.place ++ [pl] }

/-- **the check of one installation** (decidable; it compiles the new program only and compares its slots with the slot ranges of
the file): the stages are exactly what the compiler makes of P, P's name is new, the stages stand in strictly increasing layers from
the first gate layer on with the writer in the last one, every stage fits into its layer, and no slot of it is taken already -/
def File.addOK (M : HostC) (Rd : Reading) (lib : AnsLib) (F : File) (P : Prog) (st : List (List SUnit)) (pl : List (ℕ × ℕ)) :
    Bool :=
  let rs := (st.zip pl).map fun e => (e.2.1, e.2.2, e.2.2 + e.1.length)
  (match progStages M Rd lib P with
    | .ok s => s == st
    | .error _ => false) &&
  !(F.progs.any fun Q => Q.name == P.name) && st.length == pl.length && (pl.getLast?.map (·.1)) == some F.depth &&
  incr (pl.map (·.1)) && pl.all (fun e => decide (F.first ≤ e.1)) &&
  (st.zip pl).all (fun e => decide (e.2.2 + e.1.length ≤ M.upl)) &&
  disjointRanges rs && rs.all (fun r => F.ranges.all fun q => q.1 != r.1 || decide (r.2.2 ≤ q.2.1) || decide (q.2.2 ≤ r.2.1))

/-! ## The block format (the units of one gate layer as the earlier paper's block data) -/

/-- the bits of an exact value (meaningful when `qOk`) -/
def qBits (x : ℚ) : ℕ := if x = 0 then 0 else Cert.encode x.num (-(Nat.log2 x.den : ℤ))

/-- insert into a list sorted by column -/
def insCol (e : ℕ × ℚ) : List (ℕ × ℚ) → List (ℕ × ℚ)
  | [] => [e]
  | f :: fs => if e.1 < f.1 then e :: f :: fs else f :: insCol e fs

/-- a sparse row as written: sorted by column, zero entries left out, values as bits -/
def rowOf (l : List (ℕ × ℚ)) : List (ℕ × ℕ) :=
  ((l.filter fun e => e.2 ≠ 0).foldl (fun acc e => insCol e acc) []).map fun e => (e.1, qBits e.2)

/-- the output channels written by the units of a layer, sorted, each once -/
def downCols (us : List (ℕ × SUnit)) : List ℕ :=
  (setU (us.flatMap fun ju => (ju.2.down.filter fun e => e.2 ≠ 0).map fun e => (e.1 : ℤ))).map Int.toNat

/-- the block data of one gate layer from its units with their slots: no attention rows; the gate row of the unit in slot j (veto
exponent and rest), its up row and its down entries; norm weights 1, beta 1 -/
def toBlock (us : List (ℕ × SUnit)) : Cert.BlockData where
  q := []
  k := []
  v := []
  o := []
  g := us.map fun ju => ⟨ju.1, some (ju.2.vexp : ℤ), rowOf ju.2.gate⟩
  u := us.map fun ju => ⟨ju.1, none, rowOf ju.2.up⟩
  dn := (downCols us).map fun c => ⟨c, none, us.filterMap fun ju =>
    match ju.2.down.lookup c with
    | some x => if x ≠ 0 then some (ju.1, qBits x) else none
    | none => none⟩
  qn := []
  kn := []
  bN := 1
  bD := 1

end VC
