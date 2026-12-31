/-
VC.TemplateBCompile: Template B of the compiler (the sums, then staged lookups), as Lean functions.  A port, step for step, of
* compiler/lookup_plan.py: the static range of a sum (`static_range`), the reachable tuples of the sums (`reachable`), the classes of
  the values of a sum or of a joint index (`_classes`, here `classMap`), the plan of the staged lookups (`plan`) and the period of the
  lookup of one wide sum (`period_of`);
* compiler/gates.py: the sums as linear forms of the codes and the three cases of `sums_units` (one sum read by the writer; one wide
  sum with the period rule: groups of places reduced modulo the period, then rounds of pairwise reductions; several sums:
  `plan_units`, each sum reduced to its classes, then the stages of joint indices), `period` and `fill`.
Every function is computable (structural recursion, with fuel where needed), so that the kernel can compute the units of a program.
Where the Python code raises `Refused` or `PlanRefused`, the functions here return `Except.error`.

Deviations from the frozen Python code (on every program that both accept and whose lookup gives an answer at every reachable tuple,
the units are the same):
* lookup_plan's final assertion (every reachable tuple of one last class has one answer; Python raises AssertionError) is a refusal;
* the no-answer writer for sums (`fillR`, the rule `fill_reached` of compiler_4b): where the lookup gives no answer at a reachable
  tuple, the writer's label stays none, so that nothing is written there; the frozen `fill` writes the label of a neighbouring joint
  index there (an answer where the program gives none, as for request 34's months 0 and 13-19).  On every program whose lookup
  answers at every reachable tuple, `fillR` equals `fill`.  The period path needs neither: its labels f(rep(x mod M)) carry none
  exactly where the lookup gives none (`period_label`);
* the period rule does not compute the reachable sums (Python's period_plan does, only for its counts, and refuses above 2,000,000 of
  them; the units do not depend on them);
* a program without places or without sums is refused (Python stops with an IndexError or KeyError).
Signatures of values are compared as sets of (key, label) pairs; Python compares dictionaries key -> label.  The two agree whenever no
key has two labels within one value, which the class reduction guarantees (VC.TemplateB).
-/
import VC.Compile

namespace VC

/-! ## The program -/

/-- a program of Template B (sums, then staged lookups; programs/NAME.py with TEMPLATE = "sums"): its name (the class name of its
name token at reading place 1), W places (place 1 is the token next to the name, place W the farthest), m sums; for every place p its
class names (`classes[p-1]`) and the m whole numbers that each class adds to the sums (`values[p-1]`: class name ↦ [v_0, ...,
v_(m-1)]); the lookup: the answer label of a tuple of sums, or none.  The lookup is a function, so a program may give it by a formula
or by a table; only its values at the tuples that the classes can give matter (for the period rule: at the integers of the range). -/
structure ProgB where
  name : String
  W : ℕ
  m : ℕ
  classes : List (List String)
  values : List (List (String × List ℤ))
  lookup : List ℤ → Option String
  deriving Inhabited

namespace ProgB

/-- the class names at place p -/
def cls (P : ProgB) (p : ℕ) : List String := P.classes.getD (p - 1) []

/-- the m whole numbers of class nm at place p -/
def val (P : ProgB) (p : ℕ) (nm : String) : List ℤ := ((P.values.getD (p - 1) []).lookup nm).getD []

/-- the tuple of the m sums when place q holds the class c q (q = 1, ..., W) -/
def sums (P : ProgB) (c : ℕ → String) : List ℤ :=
  (List.range P.m).map fun i => ((List.range P.W).map fun q => (P.val (q + 1) (c (q + 1))).getD i 0).sum

/-- a well-formed Template B program: 1 <= W, its operand fits into the reading places 2 .. W + 1, 1 <= m; at every place: distinct
class names, exactly one of them without a code column of the reading (the implicit class, "other"), and for every class a list of
exactly m whole numbers -/
def wfB (Rd : Reading) (P : ProgB) : Bool :=
  decide (1 ≤ P.W) && decide (P.W + 1 ≤ Rd.codes.length) && decide (1 ≤ P.m) &&
  P.classes.length == P.W && P.values.length == P.W &&
  (List.range P.W).all fun i =>
    decide (P.cls (i + 1)).Nodup &&
    ((P.cls (i + 1)).filter fun nm => ((Rd.code (i + 2)).cols.lookup nm).isNone).length == 1 &&
    (P.cls (i + 1)).all fun nm => (((P.values.getD i []).lookup nm).map List.length) == some P.m

end ProgB

/-! ## Small tools -/

/-- lexicographic order of tuples of whole numbers -/
def lexLe : List ℤ → List ℤ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys => decide (a < b) || (decide (a = b) && lexLe xs ys)

/-- merge two lists by `le` (fuel: the number of elements) -/
def mergeF {α : Type} (le : α → α → Bool) : ℕ → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, x :: xs, [] => x :: xs
  | f + 1, x :: xs, y :: ys => if le x y then x :: mergeF le f xs (y :: ys) else y :: mergeF le f (x :: xs) ys

/-- merge sort by `le` (fuel: the depth of halvings allowed) -/
def msortF {α : Type} (le : α → α → Bool) : ℕ → List α → List α
  | 0, xs => xs
  | f + 1, xs =>
    if xs.length ≤ 1 then xs
    else mergeF le xs.length (msortF le f (xs.take (xs.length / 2))) (msortF le f (xs.drop (xs.length / 2)))

def msort {α : Type} (le : α → α → Bool) (xs : List α) : List α := msortF le (xs.length + 1) xs

/-- the list without repetitions of neighbours -/
def dedupAdj {α : Type} [DecidableEq α] (l : List α) : List α :=
  l.foldr (fun a acc => match acc with
    | b :: _ => if a = b then acc else a :: acc
    | [] => [a]) []

/-- the position of x in a list (its length if x is absent), by decidable equality -/
def idxOf {α : Type} [DecidableEq α] (x : α) : List α → ℕ
  | [] => 0
  | y :: ys => if x = y then 0 else idxOf x ys + 1

/-- the distinct elements of a list in the order of their first occurrence -/
def distinctFirst {α : Type} [DecidableEq α] (l : List α) : List α :=
  l.foldl (fun acc s => if s ∈ acc then acc else acc ++ [s]) []

def minL : List ℤ → ℤ
  | [] => 0
  | x :: xs => xs.foldl min x

def maxL : List ℤ → ℤ
  | [] => 0
  | x :: xs => xs.foldl max x

/-- the sum of two tuples (as Python's zip: as long as the shorter one) -/
def addV (a b : List ℤ) : List ℤ := List.zipWith (· + ·) a b

/-- an order of labels (for the canonical form of a signature) -/
def optLe : Option String → Option String → Bool
  | none, _ => true
  | some _, none => false
  | some a, some b => decide (a < b) || decide (a = b)

/-- an order of (key, label) pairs -/
def pairLe (x y : List ℤ × Option String) : Bool := if x.1 = y.1 then optLe x.2 y.2 else lexLe x.1 y.1

/-! ## lookup_plan.py -/

def MAX_TUPLES : ℕ := 2000000

namespace ProgB

/-- lookup_plan.py `static_range`: the sum over the places of the least, and of the largest, i-th value of a class -/
def staticRange (P : ProgB) (i : ℕ) : ℤ × ℤ :=
  (((List.range P.W).map fun q => minL ((P.cls (q + 1)).map fun nm => (P.val (q + 1) nm).getD i 0)).sum,
   ((List.range P.W).map fun q => maxL ((P.cls (q + 1)).map fun nm => (P.val (q + 1) nm).getD i 0)).sum)

/-- one place of lookup_plan.py `reachable`: every reachable tuple plus the values of every class of place p (sorted, without
repetitions) -/
def reachStep (P : ProgB) (reach : List (List ℤ)) (p : ℕ) : List (List ℤ) :=
  dedupAdj (msort lexLe (reach.flatMap fun s => (P.cls p).map fun nm => addV s (P.val p nm)))

/-- lookup_plan.py `reachable`: the tuples of sums that the classes can give, place by place from the zero tuple -/
def reachable (P : ProgB) : Except String (List (List ℤ)) :=
  (List.range P.W).foldlM (fun reach q => do
    let r := P.reachStep reach (q + 1)
    if r.length > MAX_TUPLES then throw "more than 2000000 reachable tuples of sums"
    pure r) [List.replicate P.m 0]

end ProgB

/-- lookup_plan.py `_classes`, over rows (value, key, label), one for every reachable tuple: two values are one class when they have
the same signature, the set of the (key, label) pairs of their rows (kept as a sorted list without repetitions); classes are numbered
in the order of their smallest value.  The map value ↦ class (the values that occur, increasing) and the number of classes. -/
def classMap (rows : List (ℤ × List ℤ × Option String)) : List (ℤ × ℕ) × ℕ :=
  let vals := dedupAdj (msort (fun a b => decide (a ≤ b)) (rows.map (·.1)))
  let sig : ℤ → List (List ℤ × Option String) := fun v =>
    dedupAdj (msort pairLe ((rows.filter fun r => decide (r.1 = v)).map (·.2)))
  let sigs := vals.map sig
  let distinct := distinctFirst sigs
  ((vals.zip sigs).map fun e => (e.1, idxOf e.2 distinct), distinct.length)

/-- lookup_plan.py `period_of`: the smallest M in 1 .. hi - lo + 1 with f(s) = f(s - M) for every s in lo + M .. hi -/
def periodOf (f : ℤ → Option String) (lo hi : ℤ) : Option ℕ :=
  leastFrom (fun M => (rangeZ (lo + M) hi).all fun s => decide (f s = f (s - (M : ℤ)))) (hi - lo + 1).toNat 1

/-- what a template needs of the plan: the period (period rule), or, for every sum, value ↦ class and the number of classes; for
every stage, joint index ↦ class and (n_a, n_b, classes after); for the last classes, class ↦ answer label -/
structure PlanB where
  period : Option ℕ
  sumMaps : List (List (ℤ × ℕ))
  sizes : List ℕ
  stageMaps : List (List (ℤ × ℕ))
  stages : List (ℕ × ℕ × ℕ)
  final : List (ℕ × Option String)
  deriving Inhabited

/-- the stages of lookup_plan.py `plan` from stage i on, over the reachable tuples (one entry of `labs`, `rowRed` and `acc` for each):
labs the labels, rowRed the class of every sum, acc the class of the combination of the sums before i (nAcc classes).  Each stage
joins acc with the classes of sum i (joint index acc * n_i + class, at most 256 values) and reduces the joint values to classes again,
with respect to the classes of the sums still to come.  Returns the stage maps, the counts (n_a, n_b, classes after), the last classes
and their number. -/
def planStages (labs : List (Option String)) (rowRed : List (List ℕ)) (sizes : List ℕ) (m : ℕ) :
    ℕ → ℕ → List ℕ → ℕ → Except String (List (List (ℤ × ℕ)) × List (ℕ × ℕ × ℕ) × List ℕ × ℕ)
  | 0, _, acc, nAcc => pure ([], [], acc, nAcc)
  | fuel + 1, i, acc, nAcc =>
    if m ≤ i then pure ([], [], acc, nAcc) else do
      let nI := sizes.getD i 0
      if nAcc * nI > 256 then
        throw s!"lookup stage {i} joins {nAcc} x {nI} classes (joint index {nAcc * nI} values, at most 256)"
      let comb : List ℤ := (acc.zip rowRed).map fun e => ((e.1 * nI + e.2.getD i 0 : ℕ) : ℤ)
      let keys : List (List ℤ) := rowRed.map fun rr => (rr.drop (i + 1)).map fun c => (c : ℤ)
      let cm := classMap (comb.zip (keys.zip labs))
      let acc' := comb.map fun j => (cm.1.lookup j).getD 0
      let r ← planStages labs rowRed sizes m fuel (i + 1) acc' cm.2
      pure (cm.1 :: r.1, (nAcc, nI, cm.2) :: r.2.1, r.2.2.1, r.2.2.2)

/-- the class ↦ label map of the last classes: the label of the first reachable tuple of every class -/
def firstLabels (acc : List ℕ) (labs : List (Option String)) : List (ℕ × Option String) :=
  (acc.zip labs).foldl (fun fm e => if (fm.lookup e.1).isSome then fm else fm ++ [e]) []

/-- lookup_plan.py `plan` (with the two refusals added in place of the assertion, see the header) -/
def lookupPlan (P : ProgB) : Except String PlanB := do
  if P.W = 0 then throw "sums: no place"
  if P.m = 0 then throw "sums: no sum"
  let ranges := (List.range P.m).map P.staticRange
  let wide := (List.range P.m).filter fun i => decide ((ranges.getD i (0, 0)).2 - (ranges.getD i (0, 0)).1 + 1 > 256)
  match wide with
  | i :: _ =>
    if P.m = 1 then
      let lo := (ranges.getD 0 (0, 0)).1
      let hi := (ranges.getD 0 (0, 0)).2
      match periodOf (fun s => P.lookup [s]) lo hi with
      | some M =>
        if M > 128 then throw s!"one sum of range {lo}..{hi} (more than 256 values) and its lookup has no period of at most 128"
        else return { period := some M, sumMaps := [], sizes := [], stageMaps := [], stages := [], final := [] }
      | none => throw s!"one sum of range {lo}..{hi} (more than 256 values) and its lookup has no period of at most 128"
    else
      let r := ranges.getD i (0, 0)
      throw s!"sum {i} takes {r.2 - r.1 + 1} values (at most 256; the period rule is for a single sum only)"
  | [] =>
    let reach ← P.reachable
    let labs := reach.map P.lookup
    let sumRes := (List.range P.m).map fun i =>
      classMap ((reach.zip labs).map fun e => (e.1.getD i 0, e.1.eraseIdx i, e.2))
    let sumMaps := sumRes.map (·.1)
    let sizes := sumRes.map (·.2)
    let rowRed : List (List ℕ) := reach.map fun r =>
      (List.range P.m).map fun i => ((sumMaps.getD i []).lookup (r.getD i 0)).getD 0
    let st ← planStages labs rowRed sizes P.m P.m 1 (rowRed.map fun rr => rr.getD 0 0) (sizes.getD 0 0)
    let final := firstLabels st.2.2.1 labs
    if !((st.2.2.1.zip labs).all fun e => decide (final.lookup e.1 = some e.2)) then
      throw "a class with two answers: the rule is wrong"
    if st.2.2.2 > 256 then throw s!"the last combination has {st.2.2.2} classes (at most 256)"
    return { period := none, sumMaps, sizes, stageMaps := st.1, stages := st.2.1, final }

/-! ## gates.py: the sums template -/

/-- gates.py `plus` with a given range lo .. hi (a constant when no term is left) -/
def Lin.plusR (L M : Lin) (lo hi : ℤ) : Lin :=
  let t := (Lin.mergeTerms L.terms M.terms).filter fun e => e.2.1 ≠ 0
  if t.isEmpty then Lin.make (L.const + M.const) [] none none none
  else Lin.make (L.const + M.const) t (some lo) (some hi) none

/-- gates.py `z = s.plus(Lin(-lo, lo=-lo, hi=-lo)); z.lo, z.hi, z.vals = 0, hi - lo, None` -/
def Lin.shiftTo0 (s : Lin) (lo hi : ℤ) : Lin :=
  { s.plus (Lin.make (-lo) [] (some (-lo)) (some (-lo)) none) with lo := some 0, hi := some (hi - lo), vals := none }

/-- `Lin(0, lo=0, hi=0)`, the start of every sum of forms -/
def Lin.zero0 : Lin := Lin.make 0 [] (some 0) (some 0) none

/-- gates.py `fill`: labels of values that no input reaches (none) copy their left neighbour, leading ones the first label -/
def fill (labels : List (Option String)) : List (Option String) :=
  let out := (labels.foldl (fun (acc : List (Option String) × Option String) x =>
      let last := if x.isSome then x else acc.2
      (acc.1 ++ [last], last)) ([], none)).1
  let first := (out.find? Option.isSome).join
  out.map fun x => if x.isSome then x else first

/-- the labels of the writer's table with "no answer" kept at reachable entries (the no-answer writer for sums): an entry `some lab`
(a value that an input reaches, its label lab possibly none) keeps lab, so that the writer writes nothing there when lab is none; an
entry `none` (no input reaches it) takes the label of the nearest reachable entry to its left whose label is not none, else the first
such label, else none.  Equal to `fill` (of the labels, unreachable entries as none) when no reachable label is none. -/
def fillR (entries : List (Option (Option String))) : List (Option String) :=
  let pass := (entries.foldl (fun (acc : List (Bool × Option String) × Option String) e =>
      match e with
      | some lab => (acc.1 ++ [(true, lab)], if lab.isSome then lab else acc.2)
      | none => (acc.1 ++ [(false, acc.2)], acc.2)) ([], none)).1
  let first : Option String := entries.findSome? fun e => e.join
  pass.map fun x => if x.1 then x.2 else if x.2.isSome then x.2 else first

/-- the table of a class map over the values vs: the class of every value, a value without a class takes the class of the value
before it (0 at the start) -/
def fillTable (cmap : List (ℤ × ℕ)) (vs : List ℤ) : List ℤ :=
  (vs.foldl (fun (acc : List ℤ × ℕ) v =>
      let last := (cmap.lookup v).getD acc.2
      (acc.1 ++ [(last : ℤ)], last)) ([], 0)).1

/-- the sums as linear forms of the codes: sum i is the sum over the places of the form of the class's i-th value -/
def sumForms (P : ProgB) (codes : ℕ → Codes) : Except String (List Lin) :=
  (List.range P.m).mapM fun i =>
    (List.range P.W).foldlM (fun tot q => do
      let f ← placeForms (codes (q + 1)) (P.cls (q + 1)) (fun nm => (P.val (q + 1) nm).getD i 0)
      pure (tot.plus f)) Lin.zero0

/-- the period rule's groups: the places in order, a group closed when its partial sum would take more than 256 values (each place
adding the range of its form) -/
def groupPlacesFrom : List Lin → List Lin → ℤ → List (List Lin)
  | [], cur, _ => [cur]
  | fp :: rest, cur, cr =>
    if !cur.isEmpty && decide (cr + (fp.hi.getD 0 - fp.lo.getD 0) + 1 > 256) then
      cur :: groupPlacesFrom rest [fp] (fp.hi.getD 0 - fp.lo.getD 0)
    else groupPlacesFrom rest (cur ++ [fp]) (cr + (fp.hi.getD 0 - fp.lo.getD 0))

def groupPlaces (fps : List Lin) : List (List Lin) := groupPlacesFrom fps [] 0

/-- the residue of every group: its partial sum, shifted to 0 .. n - 1, evaluated in the table x ↦ (x + least) mod M into a new
column; the stored residues and the jobs -/
def groupResidues (C : Ctx) (M : ℤ) : List (List Lin) → BM (List Lin × List (List SUnit))
  | [] => pure ([], [])
  | g :: gs => do
    let tot := g.foldl Lin.plus Lin.zero0
    let glo := tot.lo.getD 0
    let z := tot.plus (Lin.make (-glo) [] (some (-glo)) (some (-glo)) none)
    let n := (tot.hi.getD 0 - glo + 1).toNat
    let cols ← take C 1
    let col := cols.getD 0 0
    let us ← liftE (evaluate C z ((List.range n).map fun (x : ℕ) => Lin.ofConst (((x : ℤ) + glo) % M)) col CODE_EXP)
    let st ← storedB col 0 (M - 1)
    let r ← groupResidues C M gs
    pure (st :: r.1, us :: r.2)

/-- one round of reductions: pairs of residues from the left, each sum (0 .. 2M - 2) evaluated in the table x ↦ x mod M into a new
column; a residue left over is kept -/
def reduceRound (C : Ctx) (M : ℤ) : List Lin → BM (List Lin × List (List SUnit))
  | [] => pure ([], [])
  | [a] => pure ([a], [])
  | a :: b :: rest => do
    let z := a.plusR b 0 (2 * M - 2)
    let cols ← take C 1
    let col := cols.getD 0 0
    let us ← liftE (evaluate C z ((List.range (2 * M - 1).toNat).map fun (x : ℕ) => Lin.ofConst ((x : ℤ) % M)) col CODE_EXP)
    let st ← storedB col 0 (M - 1)
    let r ← reduceRound C M rest
    pure (st :: r.1, us :: r.2)

/-- the rounds, while more than two residues remain, each round in the layers after the previous one; the residues left and the next
free layer -/
def reduceRounds (C : Ctx) (M : ℤ) : List Lin → ℕ → ℕ → BM (List Lin × ℕ)
  | res, layer, 0 => pure (res, layer)
  | res, layer, fuel + 1 =>
    if res.length ≤ 2 then pure (res, layer) else do
      let r ← reduceRound C M res
      let last ← placeJobs C layer r.2
      reduceRounds C M r.1 (last + 1) fuel

/-- the least integer of lo .. hi with residue t modulo M (gates.py `rep`, the first such s in range(lo, hi + 1)) -/
def repOf (lo hi M t : ℤ) : Option ℤ := if lo + (t - lo) % M ≤ hi then some (lo + (t - lo) % M) else none

/-- gates.py `sums_units`, the period rule (one sum of range lo .. hi, more than 256 values, the lookup periodic with period M): every
place gives its value modulo M, groups of places are reduced modulo M, then rounds of pairwise reductions until at most two residues
remain; the writer reads their sum (or the one residue), and its label at x is the lookup at the least integer of the range with the
residue x mod M -/
def periodUnits (C : Ctx) (P : ProgB) (codes : ℕ → Codes) (first : ℕ) (lo hi : ℤ) (M : ℕ) :
    BM (Lin × List (Option String) × ℕ) := do
  let Mz : ℤ := M
  let fps ← liftE ((List.range P.W).mapM fun q =>
    placeForms (codes (q + 1)) (P.cls (q + 1)) (fun nm => (P.val (q + 1) nm).getD 0 0 % Mz))
  let gr ← groupResidues C Mz (groupPlaces fps)
  let last ← placeJobs C first gr.2
  let rr ← reduceRounds C Mz gr.1 (last + 1) (gr.1.length + 1)
  let zn : Lin × ℕ := if rr.1.length = 2 then ((rr.1.getD 0 default).plusR (rr.1.getD 1 default) 0 (2 * Mz - 2), 2 * M - 1)
    else (rr.1.getD 0 default, M)
  let labels := (List.range zn.2).map fun (x : ℕ) => (repOf lo hi Mz ((x : ℤ) % Mz)).bind fun s => P.lookup [s]
  return (zn.1, labels, rr.2)

/-- the stages of gates.py `plan_units` from stage i on: acc the code of the combination so far (nAcc classes, ready from layer
readyAcc); the last stage gives the writer its form and labels -/
def planStageUnits (C : Ctx) (pl : PlanB) (cls : List (Lin × ℕ × ℕ)) (m : ℕ) :
    ℕ → Lin → ℕ → ℕ → ℕ → BM (Lin × List (Option String) × ℕ)
  | 0, _, _, _, _ => throw "sums: no stage"
  | fuel + 1, acc, nAcc, readyAcc, i => do
    if m ≤ i then throw "sums: no stage"
    let b := cls.getD i default
    let prod := nAcc * b.2.1
    if prod > 256 then throw s!"sums: stage {i} joins {nAcc} x {b.2.1} classes (at most 256 values)"
    let z := (acc.scaled (b.2.1 : ℤ)).plusR b.1 0 ((prod : ℤ) - 1)
    let smap := pl.stageMaps.getD (i - 1) []
    let ready := max readyAcc b.2.2
    if i = m - 1 then
      let labels := fillR ((List.range prod).map fun (j : ℕ) => match smap.lookup (j : ℤ) with
        | some c => some (pl.final.lookup c).join
        | none => none)
      return (z, labels, ready)
    let nAfter := (pl.stages.getD (i - 1) default).2.2
    let table := fillTable smap ((List.range prod).map fun (j : ℕ) => (j : ℤ))
    let cols ← take C 1
    let col := cols.getD 0 0
    let us ← liftE (evaluate C z (table.map Lin.ofConst) col CODE_EXP)
    let layer ← placeJobs C ready [us]
    let st ← storedB col 0 ((nAfter : ℤ) - 1)
    planStageUnits C pl cls m fuel st nAfter (layer + 1) (i + 1)

/-- the class codes of the sums (gates.py `plan_units`, first part): the shifted sum itself when its classes are its values in order,
otherwise the evaluation of its class table into a new column; each with its number of classes and the layer from which it is ready -/
def classCodes (C : Ctx) (pl : PlanB) (first : ℕ) : List (ℕ × Lin) → BM (List (Lin × ℕ × ℕ))
  | [] => pure []
  | (i, s) :: rest => do
    let cmap := pl.sumMaps.getD i []
    let n := pl.sizes.getD i 0
    let lo := s.lo.getD 0
    let hi := s.hi.getD 0
    let z := s.shiftTo0 lo hi
    let ident : Bool := decide ((n : ℤ) = hi - lo + 1) &&
      (rangeZ lo hi).all (fun v => decide ((cmap.lookup v).map (fun c => (c : ℤ)) = some (v - lo)))
    if ident then
      let r ← classCodes C pl first rest
      pure ((z, n, first) :: r)
    else
      if hi - lo + 1 > 256 then
        throw s!"sums: sum {i} takes {hi - lo + 1} values; its classes cannot be read in one evaluation (at most 256)"
      let table := fillTable cmap (rangeZ lo hi)
      let cols ← take C 1
      let col := cols.getD 0 0
      let us ← liftE (evaluate C z (table.map Lin.ofConst) col CODE_EXP)
      let layer ← placeJobs C first [us]
      let st ← storedB col 0 ((n : ℤ) - 1)
      let r ← classCodes C pl first rest
      pure ((st, n, layer + 1) :: r)

/-- gates.py `plan_units`: each sum reduced to its classes, then the classes combined in mixed radix in the order of the sums, stage
by stage; the writer reads the joint index of the last stage -/
def planUnits (C : Ctx) (sums : List Lin) (pl : PlanB) (first : ℕ) : BM (Lin × List (Option String) × ℕ) := do
  let cc ← classCodes C pl first (withIdx sums)
  let a := cc.getD 0 default
  planStageUnits C pl cc sums.length sums.length a.1 a.2.1 a.2.2 1

/-- gates.py `sums_units`: the final form that the writer reads, its labels, and the writer's layer -/
def sumsUnits (C : Ctx) (P : ProgB) (codes : ℕ → Codes) (first : ℕ) : BM (Lin × List (Option String) × ℕ) := do
  let sums ← liftE (sumForms P codes)
  let pl ← liftE (lookupPlan P)
  if P.m > 1 then planUnits C sums pl first
  else
    let s0 := sums.getD 0 default
    let lo := s0.lo.getD 0
    let hi := s0.hi.getD 0
    if hi - lo + 1 ≤ 256 then
      -- one sum: the writer evaluates the labels at the shifted sum itself
      let cmap := pl.sumMaps.getD 0 []
      let labels := fillR ((rangeZ lo hi).map fun v => match cmap.lookup v with
        | some c => some (pl.final.lookup c).join
        | none => none)
      return (s0.shiftTo0 lo hi, labels, first)
    else
      match periodOf (fun s => P.lookup [s]) lo hi with
      | some M =>
        if 2 * ((M : ℤ) - 1) + 1 > 256 then
          throw s!"sums: range {lo}..{hi} (more than 256 values) and the lookup has no period of at most 128"
        else periodUnits C P codes first lo hi M
      | none => throw s!"sums: range {lo}..{hi} (more than 256 values) and the lookup has no period of at most 128"

/-- gates_link.py `build_program` for a Template B program: the stages of one program (its layers from `first` on, the writer last)
and the builder's state (the counterpart of `buildProgram` of VC.Compile; to be merged into it with the program type of both
templates) -/
def buildProgramB (M : HostC) (Rd : Reading) (lib : AnsLib) (pool : List ℕ) (P : ProgB) :
    Except String (List (List SUnit) × BState) := do
  let names := Rd.code 1
  let some nameCol := names.cols.lookup P.name | throw s!"name {P.name} has no code column at place 1"
  let C : Ctx := { d := M.d, sig := Rd.sig, anchor := Rd.anchor, pool, upl := M.upl, vetoZero := M.vetoZero, Kv := M.Kv,
                   nameCol, nameExp := names.exp, constCol := Rd.constCol }
  let codes : ℕ → Codes := fun p => Rd.code (p + 1)
  let ((z, labels, layer), s) ← (sumsUnits C P codes Rd.first).run BState.empty
  let wu ← writerUnits C lib z labels
  let stages := (List.range (layer - Rd.first)).map (fun i => unitsAt s (Rd.first + i)) ++ [wu]
  return (stages, s)

end VC
